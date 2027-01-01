From Candidate Require Import ProofBatch0058 ProofBatch0097 ProofBatch0086 ProofBatch0092 ProofBatch0083 ProofBatch0006 ProofBatch0067 ProofBatch0081 ProofBatch0014 ProofBatch0002 ProofBatch0023 ProofBatch0054 ProofBatch0000 ProofBatch0066 ProofBatch0004 ProofBatch0077 ProofBatch0057 ProofBatch0120 ProofBatch0091 ProofBatch0022 ProofBatch0011 ProofBatch0003 ProofBatch0040 ProofBatch0090 ProofBatch0101 ProofBatch0007 ProofBatch0095 ProofBatch0084 ProofBatch0082 ProofBatch0035 ProofBatch0078 ProofBatch0080 ProofBatch0074 ProofBatch0019 ProofBatch0072 ProofBatch0076 ProofBatch0062 ProofBatch0063 ProofBatch0043 ProofBatch0047 ProofBatch0071 ProofBatch0051 ProofBatch0055 ProofBatch0012 ProofBatch0039 ProofBatch0025 ProofBatch0044 ProofBatch0013 ProofBatch0059 ProofBatch0065 ProofBatch0010 ProofBatch0037 ProofBatch0029 ProofBatch0056 ProofBatch0032 ProofBatch0024 ProofBatch0021 ProofBatch0052 ProofBatch0041 ProofBatch0046 ProofBatch0070 ProofBatch0089 ProofBatch0085 ProofBatch0093 ProofBatch0073 ProofBatch0020 ProofBatch0034 ProofBatch0001 ProofBatch0061 ProofBatch0100 ProofBatch0069 ProofBatch0096 ProofBatch0094 ProofBatch0060 ProofBatch0038 ProofBatch0053 ProofBatch0098 ProofBatch0005 ProofBatch0026 ProofBatch0102 ProofBatch0075 ProofBatch0045 ProofBatch0036 ProofBatch0018 ProofBatch0108 ProofBatch0106 ProofBatch0088 ProofBatch0087 ProofBatch0099 ProofBatch0009 ProofBatch0049 ProofBatch0028 ProofBatch0117 ProofBatch0103 ProofBatch0116 ProofBatch0112 ProofBatch0113 ProofBatch0119 ProofBatch0104 ProofBatch0105 ProofBatch0107 ProofBatch0042 ProofBatch0068 ProofBatch0064 ProofBatch0118.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require Relations ZArith List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module QcKu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qoa QbbH QM7 QbSr QbSI QbbI QbbJ QbDe QVS QZ Qgp Qhh QmM QeY QdM QaF Qaa QfB QbJ QaG QQ Qbu Qbc QwM Qb4 QbDR Qct QtD Qmi QN Q8y Qf4 Qa2 Qih Qae Qs7 Qad QBh QV8 Qfp Qmj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation F:=HostMemory.HostMemory.
  Definition YPU {T}(x:state 64 T)(Q:word 64->N->Prop):=forall ev rec tail,YaC x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcF x p b len ->Q b len.
Definition Yi2C(msg b:word 64) (_:N):=w2n msg+176<=w2n b.
Lemma Yi2D(s t:S)ev rec tail root stack PropertyOfSegment:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YzI s tail ->YPU s PropertyOfSegment ->Ya9 t ev rec ->Yeu s t ev rec -> (forall b len,YcF t ev b len ->PropertyOfSegment b len) ->YPU t PropertyOfSegment.
Proof.
intros Current N Full Old(Et&Ct&_)Obs Advance e top rest(E&R&Chain).
pose proof(proj2(proj2 Current))as C.
destruct(YaK _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(YqU s t ev rec _ _ C(proj1(Yra _ _ _ _ _ N))Obs)as Sp.
assert(High:Yp3 s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(YmQ t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
intros p r[Pair|I].
- injection Pair as<- <-;exact Advance.
- destruct(Ymh _ _ _ _ _ N p r I)as(Above&Fr).
intros b len Alloc;exact(Old ev rec tail Current p r(or_intror I)b len(Y54 s t ev p r High Fr Above(Full p r I)b len Alloc)).
Qed.
Import Qm4.
Definition Yi2E(s:S)Q:=YPU s Q/\Yu7 s.
Lemma Yi2F(s t:S)ev rec tail root stack Q:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YzI s tail ->Yi2E s Q ->Ya9 t ev rec ->Yeu s t ev rec -> (Yi25 s ev ->Yi25 t ev) -> (forall b len,YcF t ev b len ->YcF s ev b len) ->Yi2E t Q.
Proof.
intros C N Tl(Old&Order)St Obs Cap Back.
split.
- refine(Yi2D s t ev rec tail root stack Q C N Tl Old St Obs _).
intros b len A;exact(Old ev rec tail C ev rec(or_introl eq_refl)b len(Back b len A)).
- exact(Yi2A s t ev rec tail root stack C N Tl Order St Obs Cap(fun b len A=>or_introl(Back b len A))).
Qed.
Lemma Yi2G(s t:S)ev rec tail root stack l(op:word 8)hp PropertyOfSegment:Yn s hp ->w2n hp<=w2n Yy ->YrB(w2n op)=true ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->YaC s ev rec tail ->Yi2E s PropertyOfSegment ->xinv ev rec tail l t/\Yeu s t ev rec/\Yi2E t PropertyOfSegment.
Proof.
intros H Max Check Fetch M N X Run Chain Old.
pose proof(proj1 X)as Exec.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Exec)as Low.
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max(conj X(logFields_refl s ev))Run)as(_&_&_&Logs).
destruct(xinv_extended_bank_byteQ(YeY s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max(conj X(fun b len R=>R))Run)as(Xt&Del).
destruct(Ye2F s t ev rec hp(w2n op)Check Fetch M Fr Low Gap H Max Exec Run)as(End&Obs).
split;[exact Xt|split;[exact Obs|]].
refine(Yi2F s t ev rec tail root stack PropertyOfSegment Chain N(proj1(proj2(proj1(proj2 X))))Old(proj1 End)Obs _ _).
- intros Big h d P D Cap;destruct(Logs h d 1 P D Cap)as(A&B&K);exact(Big h d A B K).
- intros b len Item.
destruct Item as[S|(header&cap&Slot&Data&Size&Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P&R&C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
Qed.
Lemma Yi2H(en out:S)root stack ev rec tail l(op:word 8)hp PropertyOfSegment:Yn en hp ->w2n hp<=w2n Yy -> (Ytg en op \/Ys1 en op) ->eval en Yar=Some(ValWord(w2w op)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->evaluate(Yz,en)=(None,out) ->YaC en ev rec tail ->Yi2E en PropertyOfSegment ->xinv ev rec tail l out/\Yeu en out ev rec/\Yi2E out PropertyOfSegment.
Proof.
intros Hp Hi Short Fetch M N Live Call Chain Old.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof Ps as(Act&Tl&_).
pose proof(YcS en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
change(w2n hp<=scratchStart)in Hi.
destruct(Yfev en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J&Cells).
assert(Foot:(forall k,List.In k Yjt ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\ forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(YerY en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(YerR en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys&W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->Yl out ev i=Yl en ev i).
{ intros i I;destruct(YgBP ev rec i Fe Gap I);now apply Cells. }
assert(Bank:YdX en out ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfet en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YF in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg2l en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo&Obs).
assert(Own:forall a,YeP en ev a ->memory out a=memory en a).
{ intros a A;destruct(YAd en ev rec hp a(YfC en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(YfM9 ev rec a Fe Low Gap X)as(_&Hd&_).
destruct X as[(_&Lt&_)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite Yq in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
split.
{ split;[exact Wo|split].
2:{ split;[intros b c B C;apply Pl;[rewrite<- (Fields 8)by auto;exact B|rewrite<- (Fields 232)by auto;exact C]|rewrite Fields by auto;exact L88]. }
apply(YV8 en out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- exact Own.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite Yq in A by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia].
- intros p r b len I Rs x Cw.
destruct(YJt en p r b len x(YfC en p r(Tl p r I))Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-;apply W;lia. }
split;[exact Obs|].
exact(Yi2F en out ev rec tail root stack PropertyOfSegment Chain N Tl Old(proj1 Wo)Obs(Yi2B en out ev rec Ev(proj1(proj1 Wo))Fe Act(fun a A _=>Own a A)) (YgVb en out ev rec Act Own)).
Qed.
Import QOs Qbii QVL QJ QG Qfx Qfa.
Local Opaque Yyl YcN.
Lemma Yi2I(s t:S)ev rec tail root stack l PropertyOfSegment:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yi2E s PropertyOfSegment ->YdX s t ev rec -> (forall a,YeP s ev a ->memory t a=memory s a) ->Yi2E t PropertyOfSegment.
Proof.
intros C N(_& (Act&Tl&_) &_)Old(Exec&Obs)Keep.
destruct(YaK _ _ _ N)as((Fr&_) &_).
exact(Yi2F s t ev rec tail root stack PropertyOfSegment C N Tl Old(proj1 Exec)Obs(Yi2B s t ev rec(proj1 C) (proj1(proj1 Exec))Fr Act(fun a A _=>Keep a A)) (YgVb s t ev rec Act Keep)).
Qed.
Theorem Yi2J input ctxt s0 k(s t:S)root stack ev rec tail(op:word 8)hp l PropertyOfSegment:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Ye6 s op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->w2n hp<=w2n Yy ->YaC s ev rec tail ->evaluate(Yz,s)=(None,t) ->Yi2E s PropertyOfSegment ->xinv ev rec tail l t/\Yeu s t ev rec/\Yi2E t PropertyOfSegment.
Proof.
intros D start Site Price Fetch M N X Hp Hi C Call Old.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(B:YrB(w2n op)=true ->xinv ev rec tail l t/\Yeu s t ev rec/\Yi2E t PropertyOfSegment)by(intro Test;exact(Yi2G s t ev rec tail root stack l op hp PropertyOfSegment Hp Hi Test Fetch M N X Call C Old)).
destruct Price as[[Check|[Push|[Swap|[LoadOp|[[cond Jump]|[ex E]]]]]]|Short].
- apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;right;exact Check.
- apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Push.
- apply B;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Swap.
- change(eval s Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite LoadOp in Fetch.
split;[exact(YfLl input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call)|].
split;[exact(proj2(YfLC input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call))|].
exact(Yi2I s t ev rec tail root stack l PropertyOfSegment C N X Old(YfLC input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call) (Ygow input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call)).
- change(eval s Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Jump in Fetch.
split;[exact(YfLO cond s t root stack ev rec tail l Fetch M N X Call)|].
split;[exact(proj2(YfKC cond s t ev rec Fetch M Fr Gap(proj1 X)Call))|].
exact(Yi2I s t ev rec tail root stack l PropertyOfSegment C N X Old(YfKC cond s t ev rec Fetch M Fr Gap(proj1 X)Call) (Ygov cond s t root stack ev rec tail l Fetch M N X Call)).
- apply B;rewrite E;destruct ex;reflexivity.
- exact(Yi2H s t root stack ev rec tail l op hp PropertyOfSegment Hp Hi Short Fetch M N X Call C Old).
Qed.
End QcKu.
Module Qk4.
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
Import Qlu QI8 Q8h Qmj QbJ Qb7 QCW QcKu QIa Q6B Qb0 QaR.
Open Scope N_scope.
Import ListNotations.
  Definition Ytn {F}(x:state 64 F)bs tx msg fence first:=exists owns,Y7 x bs tx msg fence first owns/\ YPU x owns.
Lemma Yi2K {F}(head:state 64 F)bs tx msg fence first owns:Yoy(Ydf head) ->YJF head ->Y7(Ydf head)bs tx msg fence first owns ->Ytn(Ydf head)bs tx msg fence first.
Proof.
intros Root Fields Rt;exists owns;split;[exact Rt|].
intros ev rec tail Chain p r I b len Item.
  pose proof(Yi24 head b Root Fields ev rec tail Chain p r I b len Item);lia.
Qed.
Lemma Yi2L {F}(x y:state 64 F)bs tx msg fence first:Ytn x bs tx msg fence first ->Yfz x y bs tx msg fence first -> (forall Q:word 64->N->Prop,YPU x Q ->YPU y Q) ->Ytn y bs tx msg fence first.
Proof.
intros(owns&Rt&Old)Move Keep.
destruct(Move owns Rt)as(more&R&Sub).
exists more;split;[exact R|].
intros ev rec tail Chain p r I b len Item.
exact(Sub b len(Keep owns Old ev rec tail Chain p r I b len Item)).
Qed.
Theorem Ygt {F}(start x:state 64 F)bs tx msg fence first:Yv2 start x ->YtB x msg ->Ytn x bs tx msg fence first ->Yw9 start x bs tx msg fence first/\ forall ev rec tail,YaC x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->Ykl x bs tx msg fence first p.
Proof.
intros Full Floor(owns&R&All).
split.
- split;[exact Full|];intros ev rec tail C;exists owns;split;[exact R|].
intros p r I b len D.
exact(conj(All ev rec tail C p r I b len(or_introl D)) (Floor ev rec tail C p r I b len(or_introl D))).
- intros ev rec tail C p r I l data cap Slot Data Size Small Low.
assert(Item:YcF x p data(8*cap)).
{ right;exists l,cap;exact(conj Slot(conj Data(conj Size(conj Small(conj Low eq_refl))))). }
split;[exact(Floor ev rec tail C p r I data _ Item)|].
exists owns;exact(conj R(All ev rec tail C p r I data _ Item)).
Qed.
End Qk4.
Module QcKv.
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
Import QaD Qb55 Qb9S Qas Qdv QBm Qb51 QaE QnT QQ QcF QjJ QaR QN QaT Qae Qcp.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma Yi2M {F}(x:state 64 F)tx log b len:YesC x log b len ->YGC x tx log b len.
Proof.
intros(h&items&count&_&_&_&N&Gr&_&Cover&_)cnt i hp r E Lt Slot H Ready _.
rewrite N in E;injection E as<-.
pose proof(Cover i _ Lt Slot)as Inside;apply in_map_iff in Inside as(q&A&I).
destruct(proj1 Gr q I)as(Rq&Aq).
assert(q=r)by(exact(Yba x h hp q r Rq Ready A));subst q.
intros c k S;exact(Aq b len c k(or_introl(conj eq_refl eq_refl))S).
Qed.
Lemma Yi2N {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:let builder:=BuilderKeyBuffer buf in mapped en ->Yav en ->YbW bs tx log bo arr floor ->Ysf en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->witer journal_guard journal_body en last ->Ysf last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first.
Proof.
intros builder M Links(Before&After&Bo&Arr&_) (rn&prior&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv)W.
pose proof Rt as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
pose proof(Yes5 en last tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv W)as(cnt&items&Next).
exists cnt,prior,items;exact Next.
Qed.
Lemma Yi2O {F}(x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first owns b len:Ysf x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first ->Y7 x bs tx msg fence first owns ->owns b len ->YGC x tx log b len ->YLa x y log ->YGC y tx log b len.
Proof.
intros(rn&prior&items&Live)Rt O Sep Group.
pose proof(Yf2b x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(fun _=>False) (ex_intro _ rn(ex_intro _ items Live))Rt O Sep(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct Rt as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len O)as(Low&Size&End).
apply Yi2M;refine(proj1(Group b len(fun _=>False)Low Size _ G)).
intros hp H;unfold Yn in Ptr,H;rewrite Ptr in H;now injection H as<-.
Qed.
End QcKv.
Module Q2W.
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
Import QfL Qb55 Qb9S Qup Qas Qdz Qdv QUD QBm Qaa Qap QfB QbJ QnT QQ Qab Qb9T Qk4 QcKv Qey Qmi QjJ QN Qae Qcp Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Definition YNh {F}(x:state 64 F) (frames:list(word 64*word 64))bs pl rows n bo arr tx log buf msg fence first:Prop:= (exists address,Ysf x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ (forall p r,List.In(p,r)frames ->forall b len,YeY x p b len ->YGC x tx log b len).
Lemma Yi2P {F}(x mid ep en:state 64 F)child rec frames bs pl rows n bo arr tx log buf msg fence first floor:mapped x ->YaC x child rec frames ->Ytn x bs tx msg fence first -> (forall p q,List.In(p,q)frames ->YH p) ->YzI x frames ->Yav x ->YbW bs tx log bo arr floor ->Yj mid=Yj x ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->Yj en=Yj ep ->YNh x frames bs pl rows n bo arr tx log buf msg fence first ->YNh en frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M C(owns&Rt&Seg)Frames Pack Links Bounds Mid Call End((address&Live) &Sep).
assert(Mm:mapped mid)by(change(mapped(Yj mid));now rewrite Mid).
assert(Path:exists e last,Yj e=Yj x/\witer journal_guard journal_body e last/\Yj en=Yj last).
{ destruct(Y9Y mid ep(proj1 Mm)Call)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
- exists mid,mid;exact(conj Mid(conj(wi0 _ _ mid)(eq_trans End Eq))).
- exists e,last;split;[now rewrite Fe,Mid|split;[exact W|now rewrite End,Fl]]. }
destruct Path as(e&last&Xe&W&Ye).
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Xe).
pose proof(Ycc x e Xe Links)as Le.
pose proof(Y8G x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Re.
destruct(YNj e last bs pl rows n bo arr tx log buf address msg fence first floor Me Le Bounds Re W)as(_&_&H&_&Groups).
split.
- exists address;exact(Y8G last en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ye(Yi2N e last bs pl rows n bo arr tx log buf address msg fence first floor Me Le Bounds Re W)).
- pose proof(proj1(YpL x e en(Ynq x e Xe)(YpL e last en H(Ynq last en Ye))))as High.
intros p q I b len L.
destruct(Frames p q I)as(P&Roof&_).
destruct(Pack p q I)as(tab&k&nodes&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_).
change scratchEnd with 2965299200 in Roof;change(w2n Yy)with scratchStart in High.
assert(Back:YeY x p b len).
{ refine(YDb x en p tab b len Pub _ _ L).
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i[<-|[<-|[<-|[<-|[]]]]];apply High;rewrite Yq by(pose proof(w2n_lt p);lia);lia. }
refine(Yi2O x en bs pl rows n bo arr tx log buf address msg fence first owns b len Live Rt(Seg child rec _ C p q(or_intror I)b len(or_introl Back)) (Sep p q I b len Back)_).
apply(YesH x last en log Ye).
intros base size extra Low Size Fit Gr.
assert(Bound:forall h,Yn e h ->w2n base+size<=w2n h).
{ intros h Ptr;apply Fit;unfold Yn in Ptr;now rewrite(f_equal globals Xe:globals e=globals x)in Ptr. }
destruct(Groups base size extra Low Size Bound(Qb55.YesE x e _ _ _ _ Xe Gr))as(G&Keep).
split;[exact G|intros a Cell;rewrite(Keep a Cell);now rewrite(f_equal memory Xe:memory e=memory x)].
Qed.
End Q2W.
Module QhV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaD QZ Qul QeU QbO Qec Qbv QaJ QN Qaz QaT QbE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
  Lemma Yi2Q {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yak s bs pl rows n bo arr tx log builder msg fence first ->forall spec,List.In spec message_access_rows ->w2n bs<=w2n(load_table(memory s)msg(record_offset spec)).
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)spec In.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold YbE;right;right;right;right;right;auto).
destruct(Ybv s msg message_access_rows warm spec Warm In)as(pr&actual&po&Eq&Slot&_).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
destruct Slot as(_&Cell);unfold Yl in Cell;unfold load_table;rewrite Cell;cbn[theWord].
destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia.
Qed.
Definition YkS {F}(s:state 64 F):=exists bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\ Ygz s tx(YE bs) /\Yb0 s bs tx.
Lemma Ygw {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yak s bs pl rows n bo arr tx log builder msg fence first ->YkS s ->Yff s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R(bs' &tx' &B&T&Rest).
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
split;[exact(conj R Rest)|split].
- exact(Yi2Q s bs pl rows n bo arr tx log builder msg fence first R(Build_record_table 152 20 24 4)(or_introl eq_refl)).
- exact(Yi2Q s bs pl rows n bo arr tx log builder msg fence first R(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End QhV.
Module QcKw.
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
Import Qa9 Qat QaJ QaL Qad QT QU QQ QN Qha Qab QaT QJ Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import Qpl.
Import QJR QEC QaA QCK.
Theorem Yi2R {F}(s t:state 64 F)(block:bool)bs tx hp target addr b len x:Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yan s(if block then bs else tx)(if block then 72 else 8)(Yo target) ->Ybl s hp target ->Yau(fun c k=>c=b/\k=len)target ->mapped s ->Ya s(strlit "addr")addr ->evaluate(YeEI block,s)=(None,t) ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->YD b len x ->memory t x=memory s x.
Proof.
intros Hp Fit Ts Bs Slot Ready Sep M Addr Run Low Len End Cell.
set(kind:=if block then BlockRead else TransactionRead).
assert(Dest:eval s(YGo kind)=Some(ValWord(Yo target))).
{ destruct block;[exact(YEi s "bs" bs 72 _ Bs Slot)|exact(YEi s "ts" tx 8 _ Ts Slot)]. }
change(evaluate(YGm kind(Var Local(strlit "addr"))(panLang.Const(n2w 1)),s)=(None,t))in Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YGo kind;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Entry:Yj en=Yj s)by reflexivity.
assert(Tab:Ya en(strlit "t")(Yo target))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
assert(Able:Ybl en hp target).
{ destruct Ready as(L&W&Wide&Rep);refine(conj L(conj W(conj Wide _))).
apply(Ymt s en hp hp _ _ _(table_lanes target)_ Rep(N.le_refl _)W eq_refl);[reflexivity|reflexivity|intros;reflexivity]. }
change(memory last x=memory en x);apply(YJv en last hp target addr(n2w 1)v x Able Hp Fit M Tab K V Eval).
exists b,len;exact(conj Low(conj Len(conj End(conj(proj1(YfV _ _)Sep b len(conj eq_refl eq_refl))Cell)))).
Qed.
End QcKw.
Module QcKx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QcKw QaD QD4 Qju QbOg Qhe QyT Qbm QaXC QT QU QwW QQ QaXA Qab QaJ QN Qau QbE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import SourceSemantics.
Lemma Yi2S {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return v),t) ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds)Addr Run a Low High.
destruct(Ybv _ _ _ _ YaL Bl ltac:(apply in_or_app;right;now left))as(xs&q&ys&Eq&Slot&_&Str).
assert(Q:List.In q((old++fresh)++warm)).
{ apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt. }
destruct(Items q Q)as(Ready&Clear).
assert(Own:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;do 5 right;auto. }
destruct(Bounds _ _ Own)as(A&B&C).
cbn[Yh guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Mark&End).
rewrite(proj1(YeXJ _ _ _ _ End)).
refine(Yi2R s mid true bs tx hp q addr(n2w 88)(w2n bs+80-88)a H Lim Ts Bs Slot Ready _ M Addr Mark A B C _).
- intros b len d size(-> & ->)Seg;exact(Clear _ _ _ _ Own Seg).
- unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem Yi2T {F}(s mark marked before:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first addr v:YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm s ws bs ->mapped mark ->Yj mark=Yj s ->Ya mark(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,mark)=(Some(panSem.Return v),marked) ->Yj before=Yj marked ->YbV before ws item kb bs pl rows n bo arr tx log builder msg fence first ->exists lo hi,88<=lo/\hi<=w2n ws/\Y6d before ws lo hi.
Proof.
intros C Placed M Entry A Run Next Cb.
assert(R:Yak mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YcV s mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry C)as(_&_&_&hp&o&f&w&Lay&_);exists hp,o,f,w;exact Lay. }
pose proof(Yi2S mark marked bs pl rows n bo arr tx log builder msg fence first addr v M R A Run)as Keep.
pose proof(proj1 C)as(_&_&_&_&Base&_);unfold sourceBase in Base.
assert(P:Ycm before ws bs).
{ apply(Yhg s before ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a L U;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal(@memory 64 _)Entry:memory mark=memory s). }
destruct P as(lo&hi&Min&tab&bound&kinds&live&child&_&_&_&Graph).
destruct Cb as((top&_&_&_&_&Ready) &_&_&hp&o&f&w& (H&_&Limit&BT&TF&FM&MF&FH&Bs&_) &_).
assert(Block:YsU before ws bs lo hi).
{ refine(Yfyk before before ws bs lo hi bound kinds live child Graph Bs _(proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
exists lo,hi;exact(conj Min(conj(proj2(proj2(proj2 Block)))(YcoR before ws bs lo hi Block))).
Qed.
End QcKx.
Module QcKy.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbU5 QbU0 QgG Qb9 QO1 Qaw QaF QaW Qah Qlh Qbd QQ Qahh QbU4 Qai Qcc QaXA Q6S QJ QbR QY QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yi2U:=outside_names(map strlit["process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).
Example dispatch_after_output_checked:forallb(cut_entry YiI YeWq Yi2U)(functions guestAst)=true/\ YfA YiI YeWq Yi2U QG.entry_call=true/\ YfA YiI YeWq Yi2U Yz=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yi2V input ctxt s0 k sys s lower ws lo hi:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->lower<=clock s ->88<=lo ->hi<=w2n ws ->Y6d s ws lo hi ->YgH8 s ws.
Proof.
intros D start main Sys At U P Work Time Lo High Forest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct dispatch_after_output_checked as(Closed&Allowed&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Sys)as(q&out&Mark&Init&Before).
pose proof(Yc7 YiI _ _ _ _(proj1 M)Init Mark)as Member.
destruct block_output_dominates_messages as(_&_&_&Unique&_).
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Before At)as Path.
split.
- refine(Yld YgHG start s Ycy lower(proj1 ProofBatch0093.QbU5.YgBb)(proj2 ProofBatch0093.QbU5.YgBb)eq_refl eq_refl _ _ _ M Base U P _(reached_trans _ _ _ _ _ _ Sys At)Time).
+vm_compute;reflexivity.
+destruct tag;reflexivity.
+intros tag tail;destruct tag;reflexivity.
+vm_compute;reflexivity.
- split;[exact(YdXn start out s Yaq Ycy M Base eq_refl Init Path)|].
destruct(YgHE start out Yaq Ycy s M Base eq_refl Init Path)as(root&hash&nib&T&H&K&Low&End).
destruct Work as(_&_&_&n&Kn&Fit).
pose proof(eq_trans(eq_sym K)(eq_trans(Y22 input ctxt s0 k sys Ycy s D Sys At)Kn))as E;injection E as<-.
exists lo,hi,root,hash;split;[exact Forest|].
split;[exact T|split;[exact H|]].
unfold sourceBase in Low;lia.
Qed.
End QcKy.
Module QcKz.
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
Import QaD QcD Qju Q8D Qbhk QbZ QT QU QbFc QQ Qab Qaj QcF QcKY QcKN QkM QgR QaR Qat Qae.
Open Scope N_scope.
Lemma Yi2W {F}(s t:state 64 F)msg:Yj t=Yj s ->forall watch,Yi0j s msg watch ->Yi0j t msg watch.
Proof.
intros E watch(bs&tx&f&i&X&b&n&Low&Rt&O&High&Cell&Clear).
exists bs,tx,f,i,X,b,n;refine(conj Low(conj(Ya0 s t bs tx msg f i E X Rt) (conj O(conj High(conj Cell _))))).
intros hp ws item W;apply(Clear hp ws item).
exact(cache_transfer t s hp ws item(eq_sym(f_equal(@Yx _)E)) (eq_sym(f_equal(@memaddrs 64 _)E))(eq_sym(f_equal(@be 64 _)E))W).
Qed.
  Lemma Yi2X {F}(s t:state 64 F)bs tx msg fence first ws item next: (exists Y,Y7 s bs tx msg fence first Y) ->Yay s ws item ->Yay t ws next ->Ycb s t bs tx msg fence first -> (forall hp,Yn s hp ->forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->Yau(Yi05 b len)item ->Yau(Yi05 b len)next) ->forall watch,Yi0j s msg watch ->Yi0j t msg watch.
Proof.
intros(Y&hp&_&_&_&H&_&_&_&TF&FM&MF&FH&B&T&_) (old&Ptr&_&_&_&C) (top&_&_&_&_&K& (_&Sl) &_&_&V&Size&Str&Ready)Move Next watch(bs0&tx0&f&i&X&b&n&Low&Rt&O&High&Cell&Clear).
destruct Rt as(h&os&fs&ws0&P&A&Max&BL&_&_&_&_&Bs&Ts&Rest).
rewrite B in Bs;injection Bs as<-;rewrite T in Ts;injection Ts as<-.
unfold Yn in H,P;rewrite H in P;injection P as<-.
assert(R:Y7 s bs tx msg fence first X).
{ exists hp,os,fs,ws0;do 10(split;[assumption|]);exact Rest. }
exists bs,tx,fence,first,X,b,n;refine(conj Low(conj(Move X R)(conj O(conj High(conj Cell _))))).
intros stop w q(K' & (_&Sl') &_&_&V' &Size' &Str' &Ready').
rewrite K in K';injection K' as<-.
assert(E:q=next).
{ refine(Yba t stop top q next(conj V'(conj Size'(conj Str'(YL9 _ _ _ _ _ _ Ready')))) (conj V(conj Size(conj Str(YL9 _ _ _ _ _ _ Ready))))_).
congruence. }
subst q.
destruct Rest as(_&_&_&_&_&Fit).
destruct(Fit b n O)as(L&Len&End).
exact(Next hp H b n L Len End(Clear old ws item C)).
Qed.
Lemma Yi2Y {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item kb addr rv:mapped s ->Yhw s bs addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first ->forall watch,Yi0j s msg watch ->Yi0j t msg watch.
Proof.
intros M Ready K Run(Live&_&_&h&o&f&w&Lay&_)Post.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(RM:Y7 s bs tx msg fence first base)by(exists h,o,f,w;exact Lay).
refine(Yi2X s t bs tx msg fence first ws item item(ex_intro _ base RM)Live(proj1 Post)_(fun _ _ _ _ _ _ _ A=>A)).
intros X Rx.
set(O:=fun b len=>base b len \/X b len).
pose proof(Yi6 s bs tx msg fence first base X RM Rx)as Tables.
apply(Yen t bs tx msg fence first O X(fun b len P=>or_intror P)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(Ygmk s t bs tx msg fence first addr rv O M Ready K Run Tables BsR TxR MsgR)).
Qed.
End QcKz.
Module QcL0.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbV QbNX QbTw QbU0 QbTf QbTz QbTv QbTy Qag QO1 Qaw Qan QaF Qah QcB QQ Qac Qai Qcc QaXA Q6S QJ QbR Qab Qann Qcw QY QN Qau Qat QG QarI Qaya QbIZ Qae Qar Qad Qcr QcKM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yi2Z input ctxt s0 k sys s t lower hp ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in reached QG.entry_call start main sys ->reached main sys YX9 s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s hp ->w2n hp<=w2n Yy ->YbY s hp ws item ->evaluate(YX9,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists h,Yn t h/\YbY t h ws item.
Proof.
intros D start main Sys At U P Work H Limit C Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
destruct(Yie YX9 s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&Ptr&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists top;split;[exact Ptr|].
refine(YeMn s t hp top ws item C Grow Dom Byte(Yao _ _(proj1 ProofBatch0093.QbTz.ws_frame)(YX9,s)Code(proj2 ProofBatch0093.QbTz.ws_frame)_ _ Run)_).
intros b n a Region Cell.
destruct Work as(Floor&_&_&nib&K&Low).
pose proof(Y22 input ctxt s0 k sys YX9 s D Sys At)as Eq.
destruct C as(_&_&_&End&Ready).
assert(Range:w2n ws<=w2n a/\w2n a+8<=w2n hp).
{ unfold YD in Cell;destruct Region as[(-> & ->)|Seg].
- pose proof(proj2(Ydw s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia.
- destruct(Ydw s hp item b n Ready Seg);lia. }
exact(YgH5 start s t ret nib hp a lower M(Yaa _ _ _ D)Root U P H Limit(eq_trans Eq K)ltac:(lia)ltac:(lia) (proj2 Range)Run Time).
Qed.
Theorem Yi2a input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item(owns:word 64->N->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in reached QG.entry_call start main sys ->reached main sys YuV s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->YbY s hp ws item ->YaH s hp fp sp ->YbD hp fp sp ->Yb5 s YcZ YcY YG ->Y6d s ws lo hi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(YuV,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\Yau owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgFS s t ret(proj1 Ms)Run)as(x&z&v&Read&Frame&Get&Cases).
assert(H:Yn x hp)by(change(Yn(Yj x)hp);rewrite Frame;exact(proj1 A)).
destruct(Yhz1 input ctxt s0 k sys x z lower hp hp ws item v D Sys(reached_trans _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(Yyt s x hp ws item Frame WC)Get(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Read Run Get)))as(h&Hz&Bz&Cz&_).
destruct Cases as[Done|(e&y&u&last&out&Into&Entry&Call&Site&Next&Body&Exit)].
- exists h,item;split;[change(Yn(Yj t)h);rewrite Done;exact Hz|exact(conj(Yyt z t h ws item Done Cz)Sep)].
- assert(Ae:YZ e).
{ refine(Yld Yffu start e Ywa lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M(Yaa _ _ _ D)U P _(reached_trans _ _ _ _ _ _ Root Into)_).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(YgH0 _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_&_&_&Weak&Ready).
pose proof(proj2(Ydw s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia. }
assert(He:Yn e h)by(change(Yn(Yj e)h);rewrite Entry;exact Hz).
destruct(YgGz s e y hp fp sp lo hi ws nib empty code_hash item owns out Ms A O Layout Forest(proj1 Work)Nib Room Default Hash Lo Hi W EL EH Into Ae(ex_intro _ h(conj He(conj(proj1 Bz)(Yyt z e h ws item Entry Cz))))Sep Bounds Call)as(top&next&Hy&Grow&Cy&Away&_).
assert(Hu:Yn u top)by(change(Yn(Yj u)top);rewrite Next;exact Hy).
destruct(Yi2Z input ctxt s0 k sys u last lower top ws next ret D Sys(reached_trans _ _ _ _ _ _ At Site)U P Work Hu(proj2 Grow)(Yyt y u top ws next Next Cy)Body(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Site Run Body)))as(fin&Hf&Cf).
exists fin,next;split;[change(Yn(Yj t)fin);rewrite Exit;exact Hf|exact(conj(Yyt last t fin ws next Exit Cf)Away)].
Qed.
Theorem Yi2b input ctxt s0 k sys s t lower hp ws item(owns:word 64->N->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s hp ->YbY s hp ws item ->YgH8 s ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\Yau owns next/\ (forall base len a,owns base len ->YD base len a ->w2n YG<=w2n a -> (forall nib,FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n a) ->memory t a=memory s a).
Proof.
intros D start main Sys At U P Work H WC((h&fp&sp&A&O) &Layout&lo&hi&empty&code_hash&Forest&Default&Hash&Lo&Hi&EL&EH)Sep Bounds Run Time.
unfold Yn in H.
assert(Same:h=hp)by(unfold YaH in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_&_&_&nib&K&Room).
pose proof(Y22 input ctxt s0 k sys Ycy s D Sys At)as Eq.
destruct(YdrM _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail&Exit).
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YuV,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in*.
assert(Path:reached Ycy s YuV e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y6d e ws lo hi).
{ apply(YcoO s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(Yi2a input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item owns v D Sys(reached_trans _ _ _ _ _ _ At Path)U P Work(Yyt s e hp ws item eq_refl WC)A O Layout Fe(eq_trans Eq K)Room Default Hash Lo Hi EL EH Sep Bounds Get Cut)as(top&next&Ptr&Ready&Away).
assert(Frame:Yj t=Yj z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;reflexivity. }
exists top,next;split;[change(Yn(Yj t)top);rewrite Frame;exact Ptr|split;[exact(Yyt z t top ws next Frame Ready)|split;[exact Away|]]].
intros base len a Own Cell Floor Low.
rewrite(f_equal(@memory 64 _)Frame:memory t=memory z).
assert(End:lower<=clock(snd(evaluate(Ycy,s))))by(rewrite Run;exact Time).
refine(Yi01 input ctxt s0 k sys s e z v nib hp a lower owns D Sys At U P H(proj1(proj2 O)) (eq_trans Eq K)Floor(Low nib(eq_trans Eq K))_(Yi02 input ctxt s0 k sys s hp ws item lower owns D Sys At U P H(proj1(proj2 O))Work WC Sep End)Path Get End).
exists base,len;exact(conj Own(conj Cell(Bounds base len Own))).
Qed.
End QcL0.
Module QcL1.
Import QcKz QcKY QcKN QbZ QaD.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Q1K QcD Qb9z Qb9l QbU0 Qci Qag QO1 Qaw Qb9a QaF Qah QhB QeR QQ Qba Qac Qai Q6S Qaq QJ QbR QcKW QcL0 Qcw QY Qbh QN Qau Qat QG Qaz Qae Qd3 Qju QnY Qhe QbV Qp9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition read_segments bs tx msg(tables:list table_instance) (b:word 64)(len:N):= (b=bs/\len=80) \/ (b=tx/\len=72) \/ (b=msg/\len=176) \/exists r,List.In r tables/\YV r b len.
Definition Yi2c bs tx msg kb tables b len:=read_segments bs tx msg tables b len \/ (b=YE bs/\len=64) \/ (b=kb/\len=32).
Theorem Yi2d input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in let tables:=(old++fresh)++warm in let X:=Yi2c bs tx msg kb tables in reached QG.entry_call start Yz sys ->reached Yz sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n msg ->Yaj bs tx ->Yay s ws item ->YfZO ws item bs -> (forall b len,YoH ws item b len ->YU b len kb 32) ->Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm -> (forall r,List.In r tables ->Yau(YoH ws item)r) ->YgH8 s ws ->YuW bs tx msg item ->w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (forall watch,Yi0j s msg watch ->Yi0j t msg watch) /\ exists next,YuW bs tx msg next/\ (Ycm s ws bs ->Ycm t ws bs) /\ YbV t ws next kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start tables X Sys At U P Work Low Order(h&Ptr&_&_&Min&WC)Key Kb Lay Sep Reader Loc WS K88 KB Run Time.
pose proof Lay as(H&Align&Limit&BT&TF&FM&MF&FH&_&_&_&_&_&Group&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Sponge&_&_&nib&K&Space).
pose proof(Y22 input ctxt s0 fuel sys Ycy s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(ReadFit:forall b len,read_segments bs tx msg tables b len ->w2n bs<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]];try solve[lia].
pose proof(Yf32 s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base&_&Stride&Ready) &_).
pose proof(YcE s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Fit:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct Order;intros b len[I|[(-> & ->)|(-> & ->)]];[specialize(ReadFit b len I)| |];lia. }
assert(Clear:Yau X item).
{ intros b len c k[I|[(-> & ->)|(-> & ->)]]Seg.
- destruct I as[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&In&Part)]]].
+destruct(proj1(Loc c k Seg));destruct Order;unfold YU;lia.
+exact(proj1(proj2(Loc c k Seg))).
+exact(proj2(proj2(Loc c k Seg))).
+destruct(Sep r In c k b len(or_intror Seg)Part);[right|left];assumption.
- destruct(Key c k(or_intror Seg));[right|left];assumption.
- destruct(Kb c k(or_intror Seg));[right|left];assumption. }
pose proof WC as(_& (_&Slot) &_&Span0&Ready0).
pose proof(proj2(Ydw s hp item(Yo item)88 Ready0(or_introl(conj eq_refl eq_refl))))as Space0.
assert(Lo:88<=w2n ws)by(change(2701132496<=w2n ws)in Sponge;lia).
set(hold:=fun b len=>X b len \/ (b=ws/\len=w2n(Yo item)-w2n ws) \/ (b=bs/\len=w2n(YE bs)+64-w2n bs)).
assert(Hold:Yau hold item).
{ intros b len c width[Own|[(-> & ->)|(-> & ->)]]Seg.
- exact(Clear b len c width Own Seg).
- left;pose proof(YuG s hp item Ready0 c width Seg);lia.
- destruct(proj1(Loc c width Seg));destruct Order;unfold YU;lia. }
assert(Range0:forall b len,hold b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Own|[(-> & ->)|(-> & ->)]];[exact(Fit b len Own)|lia|destruct Order;lia]. }
set(protected:=fun b len=>88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\Yau(Yi05 b len)item).
assert(Extend:forall b len,hold b len ->protected b len).
{ intros b len I;destruct(Range0 b len I)as(L&W&E);refine(conj L(conj W(conj E _))).
intros u m c k(-> & ->)Seg;exact(Hold b len c k I Seg). }
destruct(Yi2b input ctxt s0 fuel sys s t lower hp ws item protected ret D Sys At U P Work H WC Reader(fun b len c k I=>proj2(proj2(proj2 I))b len c k(conj eq_refl eq_refl)) (fun b len I=>conj(proj1 I)(conj(proj1(proj2 I))(proj1(proj2(proj2 I)))))Run Time)as(stop&next&Top&Ready&AllSep&AllKeep).
pose proof(fun b len c k I=>AllSep b len c k(Extend b len I))as Protected.
pose proof(fun b len a I=>AllKeep b len a(Extend b len I))as Keep.
assert(Away:Yau X next)by(intros b len c k I;exact(Protected b len c k(or_introl I))).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:YgZ s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Ycy,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al).
unfold Yn in Top;rewrite Top in Ptr;injection Ptr as<-.
assert(Names:forall k,List.In k Yf3y ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qb9z.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(Ycy,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names(strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(Yie Ycy s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&Q&Span).
unfold Yn in Q;rewrite Top in Q;injection Q as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(LayoutKeep:forall a,Yi1 bs tx msg tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,read_segments bs tx msg tables b len ->YD b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(ReadFit b len I).
refine(Keep b len a(or_introl(or_introl I))Cell _ _);unfold YD in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
intros a[C|[C|[C|(r&b&len&I&Sg&C)]]].
- apply(Frame bs 80 a);[left;auto|exact C].
- apply(Frame tx 72 a);[right;left;auto|exact C].
- apply(Frame msg 176 a);[right;right;left;auto|exact C].
- apply(Frame b len a);[do 3 right;exists r;auto|exact C].
}
split.
{ refine(Yi2X s t bs tx msg fence first ws item next _(ex_intro _ hp(conj H(conj Align(conj Limit(conj Min WC))))) (ex_intro _ stop(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))) (Y3x s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Top Al Span Bs Ts Dom Byte LayoutKeep)_).
- exists(YS bs pl rows n bo arr tx log builder fence first),hp,old,fresh,warm;exact Lay.
- intros h0 P0 b len L Width End Disj c k d size(-> & ->)Seg.
unfold Yn in P0;rewrite H in P0;injection P0 as<-.
exact(AllSep b len d size(conj L(conj Width(conj End Disj)))Seg). }
exists next;split.
- intros c k Sg;split.
+pose proof(Protected bs(w2n(YE bs)+64-w2n bs)c k(or_intror(or_intror(conj eq_refl eq_refl)))Sg)as Zone.
unfold YU in Zone;destruct Order;lia.
+split.
*apply(Away tx 72 c k);[left;right;left;auto|exact Sg].
*apply(Away msg 176 c k);[left;right;right;left;auto|exact Sg].
- split.
1:{ intros(lo&hi&Minimum&Placed).
exists lo,hi;split;[exact Minimum|].
apply(Yr7 s t ws bs lo hi _ Placed Slot Span0).
intros a L U0.
refine(Keep ws(w2n(Yo item)-w2n ws)a(or_intror(or_introl(conj eq_refl eq_refl)))_ _ _).
- unfold YD;lia.
- lia.
- intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
split;[exists stop;exact(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))|].
split.
+intros b len[Ws|Sg];[apply Key;now left|].
destruct(Away _ _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))Sg);[right|left];assumption.
+split.
*intros b len[Ws|Sg];[apply Kb;now left|].
destruct(Away _ _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))Sg);[right|left];assumption.
*exists stop,old,fresh,warm;split.
-- apply(Ysg s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Top Al Span Bs Ts Dom Byte).
exact LayoutKeep.
-- intros r I c k b len[Ws|Sg]Rw;[apply(Sep r I c k b len);[now left|exact Rw]|].
assert(Z:X b len)by(left;do 3 right;exists r;auto).
destruct(Away b len c k Z Sg);[right|left];assumption.
Qed.
Theorem Yi2e input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in let tables:=(old++fresh)++warm in let X:=Yi2c bs tx msg kb tables in reached QG.entry_call start Yz sys ->reached Yz sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n msg ->Yaj bs tx ->Yay s ws item ->YfZO ws item bs -> (forall b len,YoH ws item b len ->YU b len kb 32) ->Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm -> (forall r,List.In r tables ->Yau(YoH ws item)r) ->YgH8 s ws ->YuW bs tx msg item ->w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yi0e start t msg false.
Proof.
intros D start tables X Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time.
destruct(Yi2d input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret D Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time)as(_&next&Gaps&_&Cache).
exists ws,next,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
refine(conj Work(conj Low(conj _(conj Cache Order)))).
intros b len c k(-> & ->)Seg;exact(proj2(proj2(Gaps c k Seg))).
Qed.
End QcL1.
Module QcL2.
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
Import QD4 Qju QbaA QbTc QbUw QbV3 Qh0 QZ QT QU QaF Qap Qj7 QdJ QQ Qba Qac Qaf Qaq QJ QbR Qab QcKV QcKW QcKN QN Qat SiteTracker Qaz Qbz Qad.
Import QcKx QcKD Qhe QyT QY QcKy QcL1 QaU Qai QG Q8D Qbhf Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yi2f {F}(h x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args p ls rt:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhw h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ycm h ws bs ->w2n kb+128<=w2n ws ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->p=Yh guestFn_get_storage_original/\ let c:=set_locals ls(dec_clock x)in Ycm c ws bs/\YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ Yhw c bs target/\Ya c(strlit "addr")target.
Proof.
intros M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW At Here En.
destruct(Yhzf h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 KB Order All Cache x site args At Here)as(Slab&Cx&Keys&Shape&_).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YZy h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YPc x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
split;[reflexivity|].
split.
{ refine(Yhg h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed _).
intros ptr L H;exact(Slab ptr ltac:(lia)H). }
split;[exact(YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)|].
exact(conj(Yiy x c bs target eq_refl(Keys target Key))Addr).
Qed.
Definition Yi2g {F}(start h:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first ev kb a b ws cache cm target,w2n ws<=w2n bs/\Ya1 start ws/\ YuW bs tx msg cache/\ Ycm h ws bs/\w2n kb+128<=w2n ws/\ Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b/\ FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\YH ev/\ FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) /\88<=w2n kb/\ Yaj bs tx/\ (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) /\ Yst ev cm kb/\ Yl h ev 112=Word cm/\Yl h cm 32=Word target/\Yhw h bs target/\ YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Lemma Yi2h {F}(start s t:state 64 F)msg:Yj t=Yj s ->Yi0e start s msg false ->Yi0e start t msg false.
Proof.
intros E(ws&item&kb&bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&W&L&A&C&O).
exists ws,item,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj W(conj L(conj A(conj(YcV s t ws item kb bs pl rows n bo arr tx log builder msg fence first E C)O)))).
Qed.
Theorem Yi2i input ctxt s0 k lower sys h msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->mapped h ->Yi2g start h msg ->forall site x args p ls rt f,lreach(Yh guestFn_op_sstore)h site x ->YJ site f args ->QJ.entry_call x f args p ls rt -> (f=strlit "get_storage_original" ->Yi0e start(set_locals ls(dec_clock x))msg true) /\ (f=strlit "get_storage" ->Yi0e start(set_locals ls(dec_clock x))msg false).
Proof.
intros D start Sys VisitH U P Cut M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ev&kb&a&b&ws&cache&cm&target&WS&Work&Loc&Placed&PW&Links&Ev&Fr&Kb&K88&Order&All&Safe&Ptr&Cell&Key&Cache)site x args p ls rt f At Here En.
assert(Lo:w2n bs+80<=w2n msg).
{ pose proof(proj1 Links)as(_&_&_&_&_&_&_&BT&TF&FM&_);lia. }
assert(Low:w2n ws<=w2n msg)by lia.
assert(Sep:Yau(Yi03 msg)cache).
{ intros c len d size(-> & ->)Seg;exact(proj2(proj2(Loc d size Seg))). }
assert(Old:forall u site0 args0 body ol ort,lreach(Yh guestFn_op_sstore)h site0 u ->YJ site0(strlit "get_storage_original")args0 ->QJ.entry_call u(strlit "get_storage_original")args0 body ol ort ->body=Yh guestFn_get_storage_original/\ let c:=set_locals ol(dec_clock u)in Ycm c ws bs/\YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ Yhw c bs target/\Ya c(strlit "addr")target).
{ intros u site0 args0 body ol ort;exact(Yi2f h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site0 args0 body ol ort M Links Ev Fr Kb K88 ltac:(lia)Order All Safe Ptr Cell Key Cache Placed PW). }
split;intro Eq;subst f.
- destruct(Old _ _ _ _ _ _ At Here En)as(_&_&C&K&Addr).
exists ws,cache,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
refine(conj Work(conj Low(conj Sep(conj C _)))).
exists target;exact(conj K Addr).
- destruct(YOl h x site args At Here)as(_&u&op&ol&ort&value&z&Visit&Called&Enter&Read&E).
refine(Yi2h start z(set_locals ls(dec_clock x))msg ltac:(rewrite E;reflexivity)_).
destruct(Old _ _ _ _ _ _ Visit Called Enter)as(-> &Pc&C&K&Addr).
set(c:=set_locals ol(dec_clock u))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Visit)Called Enter)as Hit.
destruct(Y3O _ h c z target value Hit(YN _ _(proj1 M)_ _ Hit)Addr Read)as[Frame|(mark&marked&before&done_&val&AtMark&Entry&A&Write&Next&B&AtWitness&Run&Exit)].
+exists ws,cache,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj Work(conj Low(conj Sep(conj(YcV c z ws cache kb bs pl rows n bo arr tx log builder msg fence first Frame C)Order)))).
+refine(Yi2h start done_ z msg Exit _).
pose proof(Y6l mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb target val(YcV c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry C) (Yiy c mark bs target Entry K) (path_mapped _ _ _ _ M AtMark)A Write)as Ck.
destruct(YcV marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as(Live&Gap&KB&hp&o&f&w&Lay&Apart).
pose proof(reached_trans _ _ _ _ _ _ VisitH AtWitness)as Path.
pose proof(YaP _ _ _ _ Path)as Time;rewrite Run in Time.
destruct(Yi2T c mark marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first target val C Pc(path_mapped _ _ _ _ M AtMark)Entry A Write Next(YcV marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck))as(lo&hi&Minimum&Bound&Forest).
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _(N.le_trans _ _ _ Cut Time)(evaluate_clock _ _ _ _ Run)).
pose proof(Yi2V input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
exact(Yi2e input ctxt s0 k sys before done_ lower ws cache kb bs pl rows n bo arr tx log builder msg fence first hp o f w value D Sys Path U P Work Low Order Live Gap KB Lay Apart Ready Loc WS K88 ltac:(lia)Run(N.le_trans _ _ _ Cut Time)).
Qed.
Definition Yi2j {F}(start:state 64 F)lower(s:state 64 F)ev rec msg:=forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->Yi2g start h msg/\ forall site args x body ls rt v z,lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->qbb s ev rec x ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yi0c(set_locals ls(dec_clock x))msg.
Theorem Yi2k input ctxt s0 k lower s ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,s))) ->mapped s ->Yi2j start lower s ev rec msg ->Yi0f start lower s ev rec msg.
Proof.
intros D start Sys U P Cut M Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame)as(Seed&Write).
destruct(Yi2i input ctxt s0 k lower s h msg D Sys At U P Cut(path_mapped _ _ _ _ M At)Seed site x args body ls rt f Lex Here En)as(Old&Current).
refine(conj Old(conj Current _)).
intro E;subst f;exact(Write site args x body ls rt v z Lex Here Q En Run Time).
Qed.
End QcL2.
Module Qqn.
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
Import alignment.
Import SourceSemantics.
Import alignment.
Import QfK QeA Qag Qaw QaF QaW Qah QdD Qeq Qlh QaE Qcd Qbd QbCf QcK7 QQ Qdf Qaf QJ QaJ QN QG Qaz Qbz QbCe Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yi2l input ctxt s0 k s bs tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->w2n bs<=w2n Yy ->exists log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ w2n(YE bs)+64<=w2n log/\w2n bs+80<=w2n log/\w2n log+YP<=w2n tx.
Proof.
intros D start Site Bs Ts Fit Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block&B&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From))in Bs;rewrite B in Bs;injection Bs as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Visit)as(buf&log&stop& (Buf&J&Cap&Pt) &Pre&Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as<-.
assert(Floor:YkB(YlB(w2n log+YP))st).
{ exists stop;split;[exact Pt|unfold YlB;lia]. }
destruct(YfIQ st _ Cs Floor(YfIU input ctxt s0 k st D Visit)_ _ From)as(w&W&Bound).
rewrite Ts in W;injection W as<-.
assert(Keep:forall key,Y90 key ->FLOOKUP(globals s)key=FLOOKUP(globals st)key).
{ intros key[Stable All];exact(proj2(Yaf _ _ All _ _ _ _ Cs Stable From)). }
destruct journal_globals_fixed as[J0 Cap0].
exists log;rewrite(Keep _ J0),(Keep _ Cap0).
refine(conj J(conj Cap(conj Pre(conj _ _)))).
- pose proof(Yk3 _ Limit);lia.
- destruct Bound as[->|Ok];[change(w2n block+80<=0)in Fit;lia|exact Ok].
Qed.
Definition Yi2m(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,Yak s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Theorem Yi2n input ctxt s0 k s ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Yi2m s ev rec ->YhzE s ev rec.
Proof.
intros D start Site(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&J).
pose proof R as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yi2l input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(l&H&Cap&_&Before&After).
rewrite J in H;injection H as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
Qed.
End Qqn.
Module QcL3.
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
Import QbZ QFa QT QaE Qaq QJ Qec SiteTracker QG.
Import Qas Qba Qbe Qaz QbVj QbUv QbVJ QbUy QbUz Qcu Qap Qzp QQ QcKr QN Qbz Qab.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Definition YyG {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin:=Yi1v x bs pl rows n bo arr tx log builder msg fence first kb(snd origin) /\ Yi1x x bs tx msg fence first origin.
Theorem Yi2o {F}(h t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first kb origin lower r site0 x0 args0:let I:=fun x=>YyG x bs pl rows n bo arr tx log builder msg fence first kb origin in mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=scratchStart ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx -> (forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) -> (forall site f args x body ls rt v z, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->lreach opcode h site x ->YJ site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->lreach opcode h site0 x0 ->YJ site0(strlit "set_storage")args0 ->I x0.
Proof.
intros I M Ev Fr Kb Low Fit Room Order Gap After All Writers Init Run Time At Here.
refine(YgJp h t ev I r lower site0 x0 args0 M Ev Fr _ _ _ Init Run Time At Here).
- intros x y E((Ix&prior&address&lo&items&OK&Rows) &Q).
split.
+split;[exact(Yek x y bs tx E Ix)|].
exists prior,address,lo,items;split;[exact OK|].
exact(Yc2 x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ltac:(destruct Order;lia)After E Rows).
+exact(Yi1y x y bs tx msg fence first origin(Ya0 x y bs tx msg fence first E)Q).
- intros x y _(G&D&B&W) (Rows&Q).
exact(Yi1z bs pl rows n bo arr tx log builder msg fence first kb origin x y Low Fit Order Gap After G D B(or_introl W)Rows Q).
- intros site f args x body ls rt v z[Prefix|Other]Lex Call Pre En Body End.
2:{ exact(Writers site f args x body ls rt v z Other Lex Call Pre En Body End). }
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YBu Lex))Ev)as Ex.
destruct(YHi h x z ev kb bs site f args body ls rt v M Kb Room ltac:(pose proof(w2n_lt log);lia)Lex Call Prefix En Body Ex(All site x Lex))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(Yi1z bs pl rows n bo arr tx log builder msg fence first kb origin x z Low Fit Order Gap After Gl D B _(proj1 Pre)(proj2 Pre)).
destruct Eff as[S|W];[left|now right].
intros a EndA;apply S;intro Bad;pose proof(Yul ev a Fr Bad);lia.
Qed.
End QcL3.
Module QcL4.
Import QcKr Qvo QbZ Qj7 QcKV QcKI.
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
Import QgA QD4 QyT Q8D Qdl QZ QT QhH QBS QaF QaG Qyf Qf8 Qj7 QdE QhV Qaf Qaq QJ Qab QcL2 QcKV QY QN SiteTracker QG.
Import Qd3 QcKp QfZ QbaA Qan QaE QQ Qap Qad Qac QmG Qai QcKq QbaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yi2p {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yj1 s bs pl rows n bo arr tx log builder msg fence first.
Theorem Yi2q input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->YF s ev ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->YkS s ->YcA bs tx msg fence first s ev ->Yi2p s bs pl rows n bo arr tx log builder msg fence first ->Yi2g start h msg/\ exists kb cm target,YH ev/\FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) /\w2n kb+32<=scratchStart/\ Yst ev cm kb/\Yl h ev 112=Word cm/\Yl h cm 32=Word target/\ Ycp bs tx msg fence first h target.
Proof.
intros D start Site At E Ev(child&rec&a&b&Fr&Lo&Gap&Stack&L) (bs0&tx0&B&T&Code&Reads)Target Head.
pose proof(proj1 Stack)as Ch;unfold YF in Ev,Ch;rewrite Ev in Ch;injection Ch as<-.
pose proof(proj1 L)as(hp&o&f&w&H&Al&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
assert(Ix:Yd5 s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Reads)).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Low&_&BL&Kb&Fit).
rewrite Bs in BL;injection BL as<-.
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Kb)as(Order&ws&cache&WS&Work&PW&Loc&Placed&Cache&_).
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&target&Ptr&Cell&Safe&Key).
pose proof(YgQ s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St&Lh).
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Mem:memory h=memory s)by exact(f_equal(@memory _ _)E).
split.
2:{ exists kb,cm,target.
refine(conj Fr(conj(proj1 St)_)).
split;[rewrite G;exact Kb|].
split;[change(w2n Yy)with scratchStart in Max;lia|].
split;[exact Safe|].
destruct(Yfh bs tx msg fence first s h ev E Target)as(p&value&P&C&KeyAt&_).
unfold Yl in P,C;rewrite Mem in P,C;unfold Yl in Ptr,Cell.
rewrite Ptr in P;injection P as<-;rewrite Cell in C;injection C as<-.
unfold Yl;rewrite Mem;exact(conj Ptr(conj Cell KeyAt)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ev,kb,a,b,ws,cache,cm,target.
refine(conj WS(conj Work(conj Loc(conj(Ypg s h ws bs E Placed)(conj PW(conj Lh(conj(proj1 St)(conj Fr _)))))))).
split;[rewrite G;exact Kb|].
change(2701131776<=w2n kb)in Low.
assert(K88:88<=w2n kb)by lia.
refine(conj K88(conj Order _)).
split.
- intros q u Lex.
pose proof(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ Lex))as Visit.
destruct(Ykt input ctxt s0 k s q u D Site Visit)as(other&Bo&Sk).
assert(C:code s=Yi)by exact(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Site).
rewrite(Yvm s u _ C Visit),Bs in Bo;injection Bo as<-;exact Sk.
- split;[exact Safe|].
split;[unfold Yl;rewrite Mem;exact Ptr|].
split;[unfold Yl;rewrite Mem;exact Cell|].
exact(conj(Yiy s h bs target E Key)(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)).
Qed.
Definition Yi2r {F}(start:state 64 F)lower(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=Yi2p s bs pl rows n bo arr tx log builder msg fence first/\ forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->forall site args x body ls rt v z,lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->qbb s ev rec x ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target -> (Yci h bs tx msg fence first target ->Yci x bs tx msg fence first target) /\ Yi1v x bs pl rows n bo arr tx log builder msg fence first kb Gd/\ Ycb h x bs tx msg fence first.
Definition Yi2s {F}(start:state 64 F)lower(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->Yi2g start h msg/\ forall site args x body ls rt v z,lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->qbb s ev rec x ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yi0c(set_locals ls(dec_clock x))msg/\ (forall watch,(forall kb,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->Ycb s(set_locals ls(dec_clock x))bs tx msg fence first ->forall prior address lo items,Gd address items ->YbN x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->Yi1p(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb watch) ->Yhzl(set_locals ls(dec_clock x))msg watch).
Lemma Yi2t {F}(start:state 64 F)lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):Yi2s start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd ->Yi2j start lower s ev rec msg.
Proof.
intros Both h At E;destruct(Both h At E)as(Read&Write).
split;[exact Read|].
intros site args x body ls rt v z Lex Here Q En Run Time.
exact(proj1(Write site args x body ls rt v z Lex Here Q En Run Time)).
Qed.
Theorem Yi2u input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YF s ev ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->YkS s ->YcA bs tx msg fence first s ev ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->mapped s ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yi2r start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd ->Yi2s start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core Target U P M Low B L(Seed&Write)h At Frame.
destruct(Yi2q input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first D Site At Frame Ev Warm Core Target Seed)as(Read&kb&cm&target&Fr&Name&Kb&Fit&Safe&Ptr&Cell&Query).
split;[exact Read|].
intros site args x body ls rt v z Lex Here Q En Run Time.
destruct(Write h At Frame site args x body ls rt v z Lex Here Q En Run Time kb cm target Kb Ptr Cell)as(Carry& (Indexes&prior&address&lo&items&OK&Data) &Pass).
assert(Rows:Yi1t x bs pl rows n bo arr tx log builder msg fence first kb).
{ split;[exact Indexes|exists prior,address,lo,items;exact Data]. }
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(proj1(YRS h x ev cm target kb site args body ls rt Mh Fr Name Kb Fit Safe Ptr Cell Lex Here En))as Body.
assert(Qx:Ycv bs target \/Yci x bs tx msg fence first target).
{ destruct Query as[Old|New];[now left|right;exact(Carry New)]. }
destruct(Yi1u input ctxt s0 k lower h site x args body ls rt bs pl rows n bo arr tx log builder msg fence first target kb D(QY.reached_trans _ _ _ _ _ _ Site At)U P Low B L Lex Here En Body Qx Rows)as(Mode&Ready).
destruct(Yi1r h x ev cm target kb site args body ls rt v z lower bs pl rows n bo arr tx log builder msg fence first Mh Fr Name Kb Fit Safe Ptr Cell Lex Here En Low B L Mode Run Time Ready)as(Ordinary&Packet).
split;[exact Ordinary|intros watch R;apply Packet;refine(R kb Kb _ prior address lo items OK Data)].
refine(Yfr s h _ bs tx msg fence first(Ya0 s h _ _ _ _ _ Frame)_).
exact(Yfr h x _ bs tx msg fence first Pass(Ya0 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl)).
Qed.
End QcL4.
Module QcL5.
Import QcKr.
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
Import QblV QbTI QbZ Qbm Qvo QaE QnT Qakx QeR QcL3 QN QaT Qae Qad QI5 Qaa QcF QZ QbE Qa0 Qau Qat.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yi2v {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb(origin:Yi1w F)stop prior address lo items hp old fresh warm:w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->Yn t stop ->aligned 3 stop ->w2n stop<=w2n Yy -> (forall hp,Yn s hp ->w2n hp<=w2n stop) ->snd origin address items ->YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm -> (forall a,YgDc bs tx msg log(items++(old++fresh)++warm)a ->memory t a=memory s a) -> (YyG s bs pl rows n bo arr tx log builder msg fence first kb origin ->YyG t bs pl rows n bo arr tx log builder msg fence first kb origin) /\ Ygc s t tx msg/\ YbN t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Proof.
intros After D B Names Bs Ts P Al Limit Grow OK Rows Lay Frame.
pose proof(proj1 Lay)as H.
specialize(Grow hp H).
pose proof(Ygtj s t stop bs pl rows n bo arr tx prior log kb address builder msg fence first lo hp old fresh warm items Rows Lay After D B Names Bs Ts Frame P Al(conj Grow Limit))as Post.
assert(Keep:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a A;apply Frame;left.
destruct A as[X|[X|[X|(r&b&len&I&Sg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|exact(conj Sg Cell)]. }
split.
2:{ split;[|exact Post].
pose proof Post as(_& (_&_&_&_&_&Rt&_) &_).
pose proof Lay as(_&_&Max&_&TF&FM&Top&Fit&_&_&_&Tx&_&Group&_).
refine(YgNN s t bs pl rows n bo arr tx log builder msg fence first Rt D B _ _ _).
- unfold Yl;apply Keep;right;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yl;apply Keep;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybv _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Yba s hp hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst q.
apply Keep;do 3 right;exists r,b,len;auto. }
intros((Ix&_) &Q).
split.
- split.
+destruct Ix as((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb).
unfold Yn in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(Bin:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Yder s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false(Build_record_table 8 20 24 32)a Lay(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow D B Keep)as(As&Ar).
destruct(Yder s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b Lay Bin ltac:(change(72+8<=80);lia)Sb Rb Grow D B Keep)as(Bs' &Br).
split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs'(conj Br Wb)))].
+exists prior,address,lo,items;split;[exact OK|].
exact Post.
- exact(Yi1y s t bs tx msg fence first origin(Y3x s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay P Al(conj Grow Limit)Bs Ts D B Keep)Q).
Qed.
End QcL5.
Module QcL6.
Import QcKr.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Q1K QcD Qb9z Qb9l QbU0 Qci Qag QO1 Qaw Qb9a QaF Qah QhB QeR QQ Qac Qai Q6S Qaq QJ QbR QcL0 Qcw QY Qbh QN Qau Qat QG Qae Qe5 Qan QbTI Qvo QaE QnT QcL1 QcL5 QcL3 QI5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Definition Y6C {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb item(Gd:row_guard) := (forall b len,YV item b len ->YU log YP b len) /\ exists prior address lo inner,Gd address inner/\ YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner/\ forall r,List.In r inner ->Yau(YV item)r.
Definition Yi2w bs tx msg log tables b len:=read_segments bs tx msg tables b len \/ (b=log/\len=YP).
Theorem Yi2x input ctxt s0 fuel sys s t lower ws item kb(target:Yi1w HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yay s ws item ->YgH8 s ws -> (exists prior address lo inner hp old fresh warm,snd target address inner/\ YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner/\ Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ Yau(Yi2w bs tx msg log(inner++(old++fresh)++warm))item) ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (YyG s bs pl rows n bo arr tx log builder msg fence first kb target ->YyG t bs pl rows n bo arr tx log builder msg fence first kb target) /\ Ygc s t tx msg/\ (forall next,Yay t ws next ->Y6C t bs pl rows n bo arr tx log builder msg fence first kb next(snd target)).
Proof.
intros D start Sys At U P Work WS Before After(h&Ptr&_&_&Min&WC)Reader(prior&address&lo&inner&hp&old&fresh&warm&OK&Rows&Lay&Clear)Run Time.
set(tables:=inner++(old++fresh)++warm)in*.
set(X:=Yi2w bs tx msg log tables)in*.
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(proj1(Ext hp old fresh warm Lay))as Group.
pose proof Lay as(H&Align&Limit&BT&TF&FM&MF&FH&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Sponge&_&_&nib&K&Space).
pose proof(Y22 input ctxt s0 fuel sys Ycy s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]]|(-> & ->)];try solve[lia].
2:{ change(YP)with 16777216;change(YP)with 16777216 in After;lia. }
pose proof(Yf32 s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base&_&Stride&Ready) &_).
pose proof(YcE s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n YG)with 2701132496 in Sponge;lia. }
destruct(Yi2b input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)as(stop&next&Top&Ready&Away&Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:YgZ s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Ycy,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al).
unfold Yn in Top;rewrite Top in Ptr;injection Ptr as<-.
assert(Names:forall k,List.In k Yf3y ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qb9z.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(Ycy,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names(strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(Yie Ycy s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&Q&Span).
unfold Yn in Q;rewrite Top in Q;injection Q as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Counters:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name I;apply Names;destruct I as[<-|[<-|[<-|[]]]];unfold Yf3y;cbn[List.In];tauto. }
assert(Cells:forall a,YgDc bs tx msg log tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,X b len ->YD b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold YD in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
intros a[[C|[C|[C|(r&b&len&I&Sg&C)]]]|C].
+apply(Frame bs 80 a);[left;left;auto|exact C].
+apply(Frame tx 72 a);[left;right;left;auto|exact C].
+apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+apply(Frame b len a);[left;do 3 right;exists r;auto|exact C].
+apply(Frame log YP a);[right;auto|exact C].
}
destruct(Yi2v s t bs pl rows n bo arr tx log builder msg fence first kb target stop prior address lo inner hp old fresh warm After Dom Byte Counters Bs Ts Top Al(proj2 Span)ltac:(intros h0 P0;unfold Yn in P0;rewrite H in P0;injection P0 as<-;exact(proj1 Span))OK Rows Lay Cells)as(Post&Records&RowsT).
split;[exact Post|split;[exact Records|]].
intros q Live.
assert(LiveNext:Yay t ws next)by(exists stop;exact(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))).
pose proof(proj2(live_cache_unique t ws next ws q LiveNext Live))as ->.
split.
- intros b len Seg;exact(Away log YP b len(or_intror(conj eq_refl eq_refl))Seg).
- exists prior,address,lo,inner;split;[exact OK|split;[exact RowsT|]].
intros r I c k b len Seg Part.
assert(Own:X b len).
{ left;do 3 right;exists r;split;[apply in_or_app;now left|exact Part]. }
destruct(Away b len c k Own Seg);[right|left];assumption.
Qed.
End QcL6.
Module QcL7.
Import QcKr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QD4 Qju QbO9 QMm Qbhh QbUv QbaM QbUy QbUz QFa QbO5 QbOE QT Qa4 Qx5 QwW Qvo Qap QgJ QaE QdG QdJ QQ Qba Qac Qaq Qab QcL6 QcKD QN SiteTracker Qaz Qbz Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem Yi2y {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache(Gd:row_guard):mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Y6C h bs pl rows n bo arr tx log builder msg fence first kb cache Gd ->forall x site args ls,lreach opcode h site x ->YJ site(strlit "get_storage_original")args ->Y6C(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb cache Gd.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Before Gap After(Log&prior&address&lo&items&OK&Rows&Sep)x site args ls Lex Here.
split;[exact Log|exists prior,address,lo,items;split;[exact OK|split;[|exact Sep]]].
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\ YbN u bs pl rows n bo arr tx prior log kb address builder msg fence first lo items).
assert(Move:forall u z,Yj z=Yj u ->P u ->P z).
{ intros u z E(Name&R);split.
- rewrite(f_equal(@globals 64 _)E:globals z=globals u);exact Name.
- exact(Yc2 u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E R). }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(Whole:YlE opcode h P YXv).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yj u)u eq_refl Pre)as(E&Ru).
apply(Move z(Yj z)eq_refl).
unfold YXv in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(YHi h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Prefix En Run E(All q u Visit))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[now rewrite G|].
destruct Eff as[S|[Early|Key]].
+refine(YzW u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After(conj G(conj D(conj B _)))Ru).
intros ptr H;apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);change scratchStart with(w2n Yy)in H;lia.
+exact(Y5j u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items kb Low ltac:(lia)Before After G D B Early Ru).
+exact(YD2 u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items(proj1 Order)Gap After G D B Key Ru).
- apply bool_decide_spec in Warm;subst f.
destruct(proj1(Yhze h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb Low Fit Order All Cache)u q argv Visit Call)as(_&Cu&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Visit))as Mu.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yxg)as ->.
set(en:=set_locals ls0(dec_clock u))in*.
split;[exact(eq_trans(YbU(strlit "ev")_(YbM _ 8)_ ProofBatch0097.QbaM.warm_ev en z _(proj1 Mu)Run)E)|].
destruct(proj1(YgmV en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb Mu Fr E(All q u Visit) (Yi5 u en fl ev c d eq_refl Car)L Order(YcV u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Run))as(e&t&top&rv&G&D&B&W&Me&Slot&Tr&H&Q&T&K&V&Body&Exit).
pose proof(YD2 u e bs pl rows n bo arr tx prior log kb address builder msg fence first lo items(proj1 Order)Gap After G D B W Ru)as Re.
exact(Yc2 t z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After Exit(YfxB e t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items d top(YE bs) (n2w 1)rv Me After Re(or_intror Slot)Tr H(or_intror Q)T K V Body)). }
destruct(YgIi h x P site args(proj1 M)(Move h(Yj h)eq_refl(conj Ev Rows))Whole Lex Here)as(End&_).
exact(proj2(Move(Yj x) (set_locals ls(dec_clock x))eq_refl End)).
Qed.
End QcL7.
Module QcL8.
Import QcKr.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QcD Qju QbU0 QaF QaE Qba Qai Q6S QJ QbR QcL6 Qd3 QcL3 QN Qau Qat QG QI5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yi2z input ctxt s0 fuel sys s t lower ws item kb(target:Yi1w HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YuW bs tx msg item ->YgH8 s ws ->Yaj bs tx ->Y6C s bs pl rows n bo arr tx log builder msg fence first kb item(snd target) ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (YyG s bs pl rows n bo arr tx log builder msg fence first kb target ->YyG t bs pl rows n bo arr tx log builder msg fence first kb target) /\ Ygc s t tx msg/\ (forall next,Yay t ws next ->Y6C t bs pl rows n bo arr tx log builder msg fence first kb next(snd target)).
Proof.
intros D start Sys At U P Work WS Before After(Live&_&_&hp&old&fresh&warm&Lay&Sep)Loc Reader Order(Log&prior&address&lo&inner&OK&Rows&Inner)Run Time.
refine(Yi2x input ctxt s0 fuel sys s t lower ws item kb target bs pl rows n bo arr tx log builder msg fence first ret D Sys At U P Work WS Before After Live Reader _ Run Time).
exists prior,address,lo,inner,hp,old,fresh,warm;split;[exact OK|]. refine(conj Rows(conj Lay _)).
intros b len c k[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]]|(-> & ->)]Seg.
- destruct(proj1(Loc c k Seg));destruct Order;unfold YU;lia.
- exact(proj1(proj2(Loc c k Seg))).
- exact(proj2(proj2(Loc c k Seg))).
- apply in_app_or in I;destruct I as[In|In].
+exact(YCx item r(Inner r In)b len c k Sg Seg).
+destruct(Sep r In c k b len(or_intror Seg)Sg);[right|left];assumption.
- exact(Log c k Seg).
Qed.
End QcL8.
Module QcL9.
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
Import QbZ QT QaE QJ SiteTracker.
Import Qas Qbe Qap QQ QcKr QN Qab QU QaD QbV0 Qat QaT Qhl QkM QcL3 Qbhk Qbhv Q8D QajU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem setter_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin addr rv:mapped s ->w2n log+YP<=w2n tx ->Yhw s bs addr ->YyG s bs pl rows n bo arr tx log builder msg fence first kb origin ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->YyG t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After Ready((Ix&prior&address&lo&inner&OK&Rows) &Q)Arg Run.
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
split.
- split.
+exact(conj(Ydbz s t bs pl rows n bo arr tx log builder msg fence first rv Tables(proj1 Ix)M Run) (YgnL s t bs pl rows n bo arr tx log builder msg fence first addr rv Tables Ready M Arg Run)).
+exists prior,address,lo,inner;split;[exact OK|].
exact(proj2(Ygml s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo inner addr rv M After Ready Rows Arg Run)).
- refine(Yi1y s t bs tx msg fence first origin _ Q).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 s bs tx msg fence first base X Tables RX)as Joined.
apply(Yen t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(Ygmk s t bs tx msg fence first addr rv O M Ready Arg Run Joined BsR TxR MsgR)).
Qed.
End QcL9.
Module QcLA.
Import QcKr QcKz QcKY.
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
Import QD4 Qju QbTc QT QU QaF Qap QQ Qba Qac Q6S Qaf QJ QbR Qab QcKV QN Qat SiteTracker.
Import QcKx Qhe QyT QcKy QcL1 QaU Qah Qai QG Q8D Qbhf Qd3 QcL9 QcL8 Qbhk QcL3 QFa QbZ QfZ Qec QaE QI5 QbYk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbOS QbFk.
Import QcL6 QaJ.
Definition Yi30 {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb ws(Gd:row_guard):=Ycm x ws bs/\exists next,YbV x ws next kb bs pl rows n bo arr tx log builder msg fence first/\ YuW bs tx msg next/\ Y6C x bs pl rows n bo arr tx log builder msg fence first kb next Gd.
Lemma Yi31 {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb ws(Gd:row_guard):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj y=Yj x ->Yi30 x bs pl rows n bo arr tx log builder msg fence first kb ws Gd ->Yi30 y bs pl rows n bo arr tx log builder msg fence first kb ws Gd.
Proof.
intros B L E(Placed&next&C&Loc&Log&prior&address&low&inner&OK&Rows&Sep).
split;[exact(Ypg x y ws bs E Placed)|].
exists next;refine(conj(YcV x y ws next kb bs pl rows n bo arr tx log builder msg fence first E C)(conj Loc(conj Log _))).
exists prior,address,low,inner;split;[exact OK|split;[|exact Sep]].
exact(Yc2 x y bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L E Rows).
Qed.
Theorem Yi32 input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let I:=fun x=>YyG x bs pl rows n bo arr tx log builder msg fence first kb origin in reached QG.entry_call start Yz sys ->reached Yz sys body c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm c ws bs ->YuW bs tx msg item ->Yaj bs tx ->Yhw c bs addr ->Ya c(strlit "addr")addr ->Y6C c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) -> (body=Yh guestFn_get_storage_original \/body=YDz) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) -> (I c ->I t) /\Ygc c t tx msg/\ (88<=w2n kb ->w2n kb+32<=w2n bs -> (forall watch,Yi0j c msg watch ->Yi0j t msg watch) /\ Yi30 t bs pl rows n bo arr tx log builder msg fence first kb ws(snd origin)).
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Clear Choice Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(Frame:forall x y,Yj y=Yj x ->I x ->I y).
{ intros x y E((Ix&prior&address&lo&inner&OK&Rows) &Q).
split.
- split;[exact(Yek x y bs tx E Ix)|].
exists prior,address,lo,inner;split;[exact OK|].
exact(Yc2 x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner B L E Rows).
- exact(Yi1y x y bs tx msg fence first origin(Ya0 x y bs tx msg fence first E)Q). }
assert(PathCases:Yj t=Yj c \/exists en fin before last rv,reached Yz sys(Yh guestFn_record_pre_state_read)en/\Yj en=Yj c/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yj before=Yj fin/\Ya before(strlit "addr")addr/\ reached Yz sys Ycy before/\evaluate(Ycy,before)=(Some(panSem.Return v),last) /\Yj t=Yj last).
{ destruct Choice as[->| ->].
- exact(Y3O _ sys c t addr v At(YN _ _(proj1 Ms)_ _ At)Addr Run).
- exact(YfyQ _ sys c t addr v At(YN _ _(proj1 Ms)_ _ At)Addr Run). }
destruct PathCases as[E|(mark&marked&before&done_&val&AtMark&Entry&A&Write&Next&_&Path&Read&Exit)].
- split;[exact(Frame c t E)|split;[exact(YgX c t tx msg E)|]].
intros _ _;split;[exact(Yi2W c t msg E)|]. apply(Yi31 c t bs pl rows n bo arr tx log builder msg fence first kb ws(snd origin)B L E).
split;[exact Placed|exists item;exact(conj Cache(conj Loc Clear))].
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(Yiy c mark bs addr Entry Key)as Rk.
pose proof(Y6l mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val(YcV c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Rk Mm A Write)as Ck.
pose proof(YcV marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(Yi2T c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val Cache Placed Mm Entry A Write Next Cb)as(lo&hi&Minimum&Bound&Forest).
assert(Time:lower<=clock done_).
{ pose proof(YaP _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(Yi2V input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
assert(ClearB:Y6C before bs pl rows n bo arr tx log builder msg fence first kb item(snd origin)).
{
destruct Clear as(Log&prior&address&low&inner&OK&Rows&Sep).
split;[exact Log|exists prior,address,low,inner;split;[exact OK|split;[|exact Sep]]].
apply(Yc2 marked before bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L Next).
exact(proj2(Ygml mark marked bs pl rows n bo arr tx log builder msg fence first prior kb address low inner addr val Mm L Rk(Yc2 c mark bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L Entry Rows)A Write)).
}
destruct(Yi2z input ctxt s0 k sys before done_ lower ws item kb origin bs pl rows n bo arr tx log builder msg fence first v D Sys Path U P Work WS B L Cb Loc Ready Order ClearB Read Time)as(Advance&Records&Sep).
split.
+intro Init;apply(Frame done_ t Exit);apply Advance;apply(Frame marked before Next).
exact(setter_mark mark marked bs pl rows n bo arr tx log builder msg fence first kb origin addr val Mm L Rk(Frame c mark Entry Init)A Write).
+split.
1:{ refine(YhC c mark t tx msg(YgX c mark tx msg Entry)_).
refine(YhC mark marked t tx msg(YgQa mark marked bs pl rows n bo arr tx log builder msg fence first val _ _ Mm Write)_).
- destruct(YcV c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(_&_&_&h0&o0&f0&w0&Lay0&_);exists h0,o0,f0,w0;exact Lay0.
- destruct Ck as(_&_&_&h0&o0&f0&w0&Lay0&_);exists h0,o0,f0,w0;exact Lay0.
- exact(YhC marked before t tx msg(YgX marked before tx msg Next) (YhC before done_ t tx msg Records(YgX done_ t tx msg Exit))). }
intros K88 KB.
destruct Cb as(Live&Gap&KB0&hp&o&f&w&Lay&Apart).
pose proof Lay as(_&_&_&BT&TF&FM&MF&_).
destruct(Yi2d input ctxt s0 k sys before done_ lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp o f w v D Sys Path U P Work ltac:(lia)Order Live Gap KB0 Lay Apart Ready Loc WS K88 KB Read Time)as(Through&next&Gaps&Place&Prefix).
split.
{ intros watch W.
refine(Yi2W done_ t msg Exit watch(Through watch(Yi2W marked before msg Next watch _))).
exact(Yi2Y mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val Mm Rk A Write(YcV c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Ck watch(Yi2W c mark msg Entry watch W)). }
apply(Yi31 done_ t bs pl rows n bo arr tx log builder msg fence first kb ws(snd origin)B L Exit).
split;[apply Place|exists next;exact(conj Prefix(conj Gaps(Sep next(proj1 Prefix))))].
apply(Yhg c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(R:Yak mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YcV c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(_&_&_&h0&o0&f0&w0&Lay0&_);exists h0,o0,f0,w0;exact Lay0. }
pose proof(Yi2S mark marked bs pl rows n bo arr tx log builder msg fence first addr val Mm R A Write)as Keep.
pose proof Work as(Sponge&_);change(2701132496<=w2n ws)in Sponge.
intros a La Ua;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal(@memory 64 _)Entry:memory mark=memory c).
Qed.
Theorem Yi33 input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let I:=fun x=>YyG x bs pl rows n bo arr tx log builder msg fence first kb origin in reached QG.entry_call start Yz sys ->reached Yz sys body c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm c ws bs ->YuW bs tx msg item ->Yaj bs tx ->Yhw c bs addr ->Ya c(strlit "addr")addr ->I c ->Y6C c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) -> (body=Yh guestFn_get_storage_original \/body=YDz) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear Choice Run Cut.
exact(proj1(Yi32 input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v D Sys At U P Work WS B L Cache Placed Loc Order Key Addr Clear Choice Run Cut)Init).
Qed.
Theorem Yi34 input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let I:=fun x=>YyG x bs pl rows n bo arr tx log builder msg fence first kb origin in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_get_storage_original)c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm c ws bs ->YuW bs tx msg item ->Yaj bs tx ->Yhw c bs addr ->Ya c(strlit "addr")addr ->I c ->Y6C c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) ->evaluate(Yh guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear.
exact(Yi33 input ctxt s0 k lower sys(Yh guestFn_get_storage_original)c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v D Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear(or_introl eq_refl)).
Qed.
End QcLA.
Module QcLB.
Import Base Classical.
Import words.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QeO QbNf QbNg QbNh QZ QU QQ Qba Qab QcF QaR QN Qau Qat Qaz QLj QaT Qae QbE Qkg Qa0 QcU Q8c QbON Qju QD4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yi35 {F}(s t:state 64 F)bs tx msg fence first(O:word 64->N->Prop):O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first O ->O(YE bs)64 ->Ygp s tx(Build_record_table 24 52 56 32) ->Yaj bs tx ->Ya s(strlit "k")(YE bs) ->evaluate(Yep 24 "k",s)=(None,t) ->Y7 t bs tx msg fence first O/\ (forall b len a,O b len ->YD b len a ->memory t a=memory s a) /\ (forall ws cache kb pl rows n bo arr log builder,YbV s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbV t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros BsR TxR MsgR M Tables Buffer(h&q&P&Q&R)Order K Run.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_&Group&_&Bounds).
destruct(Ybv s tx _ _ spec Tx Member)as(pre&item&post&Parts&Slot&Width&_).
set(tab:=Yo item).
set(key:=YE bs).
destruct(Ymj s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx 24=Word tab)by(change(Yl(Yj en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(Mark:Yfw6 en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
assert(Query:mark_key en tab key).
{
assert(In:List.In item((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
pose proof(proj2 Slot)as Read;change(Yl s tx 24=Word(Yo item))in Read.
change(Yl s tx 24=Word(Yo q))in Q;rewrite Q in Read;injection Read as Eq.
pose proof(Yba s h hp q item(proj1 R)(proj1(proj1 Group item In))Eq)as Id.
subst q;unfold Yn in H,P;rewrite H in P;injection P as<-.
exists hp,item;split;[change(Yn(Yj en)hp);rewrite Entry;exact H|].
split;[reflexivity|split;[exact(YiZ s en hp item Entry R)|]].
right;unfold key.
refine(Yecq hp item(YE bs)8 _ _ _ _).
- apply aligned_align.
- rewrite Width;change(record_key_size spec)with 52;lia.
- exact(proj2(proj2(Bounds _ _ Buffer))).
- intros base len ptr width(-> & ->)Seg;exact(proj2(proj1 Group item In)_ _ _ _ Buffer Seg). }
destruct(Yfw8 en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(Ywg s en bs tx msg fence first O Entry Tables)Mark(Yfw2 _ _ _ _ Query)T Key V Body)as(Final&Protected&_).
pose proof(Ywg fin t bs tx msg fence first O Exit Final)as Own.
split;[exact Own|].
split.
2:{ intros ws0 cache kb pl rows n bo arr log builder Prefix.
apply(YcV fin t ws0 cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(YfxU en fin ws0 cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret(YcV s en ws0 cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Mark(Yfw2 _ _ _ _ Query)Me T Key V Body). }
intros b len a U C;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Protected b len a U C).
Qed.
End QcLB.
Module QcLC.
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
Import QeO QaD Qb9V Qb9k Qb9Z QbOM QU Qve Qwr Qvo QaE QQ Qba QcLB Qb8x QN Qau Qat Qaz QaT QbAX Qkg Qa0 Qio.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yi36 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kbuf address lo L:let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yaj bs tx ->Ygp s tx(Build_record_table 24 52 56 32) ->R s ->Ya s(strlit "k")(YE bs) ->evaluate(Yep 24 "k",s)=(None,t) ->R t.
Proof.
intros R M After Order Links Rows K Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf2i s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YIv(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
set(key:=YE bs).
destruct(Yi35 s t bs tx msg fence first O BsR TxR MsgR M Tables(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder)))Links Order K Run)as(Own&Keep&_).
destruct(Yf73(Yep 24 "k")s t hp None ltac:(vm_compute;reflexivity)M H A Lim Run Logic.I)as(stop&Ptr&_&Grow&_).
pose proof(Yf3p s t bs tx msg fence first O hp spec "k" key Tables Member M K Run(or_intror(or_introl eq_refl))H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YD b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf2j s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Ydo s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Ydo t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf31 s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
*exact(Yf12 t stop _ O _(fun b len Own=>or_introl Own)Gr).
*intros b len Own;exact(Bounds b len(or_introl Own)).
+intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(YfxS s t _(proj1 M)Run);cbn;auto.
+intros a Cell;exact(Keep tx 72 a TxR Cell).
+intros a Cell;apply(Keep log YP a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+intros q I b len a;exact(Inner q b len a I).
Qed.
End QcLC.
Module QcLD.
Import QcKr.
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
Import QeO QaD QbZ QbV1 QU QaE QQ Qba QcL3 QcLB QcLC QkM QN Qaz QaT Qkg Qio.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yi37 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin:mapped s ->w2n log+YP<=w2n tx ->Yaj bs tx ->Ygp s tx(Build_record_table 24 52 56 32) ->YyG s bs pl rows n bo arr tx log builder msg fence first kb origin ->Ya s(strlit "k")(YE bs) ->evaluate(Yep 24 "k",s)=(None,t) ->YyG t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After Order Links((Ix&prior&address&lo&inner&OK&Rows) &Q)Arg Run.
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
split.
- split.
+exact(YgIr s t bs pl rows n bo arr tx log builder msg fence first(YE bs)Tables Ix M Arg Run).
+exists prior,address,lo,inner;split;[exact OK|].
exact(Yi36 s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo inner M After Order Links Rows Arg Run).
- refine(Yi1y s t bs tx msg fence first origin _ Q).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 s bs tx msg fence first base X Tables RX)as Joined.
apply(Yen t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(Yi35 s t bs tx msg fence first O BsR TxR MsgR M Joined(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder)))Links Order Arg Run)).
Qed.
End QcLD.
Module QcLE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD Q9L QD4 Qju Qhe QbaB QyT Q8D QbO5 QbFk QqS QbFi QT QEW QU Qbg Qeu FirstDirectRows QwW QgJ QaE QQ Qba Qbe Qab QcL3 QcKr QcLB QcLC QcLD QN Qau SiteTracker Qaz Qbz QIJ QaT QaA.
Import QcL6 Qio.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem Yi38 {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb target:let I:=fun x=>YyG x bs pl rows n bo arr tx log builder msg fence first kb target in let Clear:=fun x=>Y6C x bs pl rows n bo arr tx log builder msg fence first kb cache(snd target)in 88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->I c ->Clear c ->88<=w2n ws ->Ycm c ws bs ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->YgC c tx ->YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhw c bs addr ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->exists mid last,lreach Ygf c YDz mid/\ evaluate(YDz,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ Ya mid(strlit "addr")addr/\Yhw mid bs addr/\ YbV mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ Ycm mid ws bs/\I mid/\Clear mid.
Proof.
intros I Clear Low Room Gap After Init SepRows WS Place M Addr Sk Order Links Cache Key Run.
pose proof(proj1 Init)as(_&old&base&lo&inner&_& (_& (_&_&_&_&_&Rc0&_) &_)).
pose proof(proj1 M)as C.
cbn[Ygf Yh guestFn_get_storage body]in Run.
destruct(Yxm Ygf c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YCn)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YGf c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjU c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbP _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- pose proof(YgW c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YIL c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YgW z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(YgmP c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yiy c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
split;[exact(YgmR x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)Rx(Yiy z1 x1 bs addr eq_refl Kz)Mx(YaS _ _ _)Mark)|].
pose proof(YgU2 c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
pose proof(Y68 c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcV c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
destruct(Yi35 x1 mid bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Mx Rx(or_introl(active_key_region bs pl rows n bo arr tx log builder)) (proj1 Lx)Order(YaS _ _ _)Mark)as(_&Hold&Preserve).
split;[exact(Preserve ws cache kb pl rows n bo arr log builder(YcV z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz))|].
assert(Buf:Yeh c x1(w2n(YE bs))52)by exact U1.
split.
+refine(Yhg c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros a LowA HighA.
transitivity(memory x1 a).
*apply(Hold(n2w 88)(w2n bs+80-88));[left;left;do 5 right;auto|].
unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
*apply Buf;left;destruct Order;lia.
+split.
*refine(Yi37 x1 mid bs pl rows n bo arr tx log builder msg fence first kb target Mx After Order(proj1 Lx)_(YaS _ _ _)Mark).
exact(Yi1z bs pl rows n bo arr tx log builder msg fence first kb target c x1 Low Room Order Gap After G1 D1 B1(or_intror(or_intror Buf)) (proj1 Init)(proj2 Init)).
*destruct SepRows as(Log&prior&address&floor&items&OK&Rows&Sep).
split;[exact Log|exists prior,address,floor,items;split;[exact OK|split;[|exact Sep]]].
exact(Yi36 x1 mid bs pl rows n bo arr tx log builder msg fence first prior kb address floor items Mx After Order(proj1 Lx) (YD2 c x1 bs pl rows n bo arr tx prior log kb address builder msg fence first floor items(proj1 Order)Gap After G1 D1 B1 Buf Rows) (YaS _ _ _)Mark).
Qed.
End QcLE.
Module QcLF.
Import QcKr.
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
Import Qju QfZ Qhe Q8D QbZ QFa QbFk QqS QU QaF Qah QaE QQ Qba Qac Qai QJ QbR Qec Qab Qd3 QcLA QcL3 QcLE QY QN SiteTracker QG Qaz Qbz.
Import QcL6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yi39 input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let I:=fun x=>YyG x bs pl rows n bo arr tx log builder msg fence first kb origin in reached QG.entry_call start Yz sys ->reached Yz sys Ygf c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm c ws bs ->YuW bs tx msg item ->Yaj bs tx ->Yhw c bs addr ->Ya c(strlit "addr")addr ->I c ->Y6C c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->88<=w2n ws ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YgC c tx ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear Low Room Gap Min Sk Links Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(Frame:forall x y,Yj y=Yj x ->I x ->I y).
{ intros x y E((Ix&prior&address&lo&inner&OK&Rows) &Q).
split.
- split;[exact(Yek x y bs tx E Ix)|].
exists prior,address,lo,inner;split;[exact OK|].
exact(Yc2 x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner B L E Rows).
- exact(Yi1y x y bs tx msg fence first origin(Ya0 x y bs tx msg fence first E)Q). }
destruct(Yi38 c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb origin Low Room Gap L Init Clear Min Placed(path_mapped _ _ _ _ Ms At)Addr Sk Order Links Cache Key Run)as(mid&last&Visit&End&Close&A&Readable&Cm&Pm&Im&Sep).
apply(Frame last t Close).
exact(Yi33 input ctxt s0 k lower sys YDz mid last bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v D Sys(QY.reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ Visit))U P Work WS B L Cm Pm Loc Order Readable A Im Sep(or_intror eq_refl)End Cut).
Qed.
End QcLF.
Module QcLG.
Import QcKr QcKz QcKY.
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
Import Qju Qhe Q8D Qdl QZ QT QaF Qf8 Qaq QJ QbR Qab QcL2 QcKV QY QN SiteTracker QG.
Import Qd3 QfZ QbaA QaE QQ Qap Qad Qai QbaP Qbz Qaz QcL3 QcKD QI5 QqS.
Open Scope N_scope.
Import QU QbFk QqS QcLA QcL6 QcKr Qh0 Qjr QbZd QbNj QcF Qat QbUw QdJ Qba QbaA QbUv.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Lemma Yi3A {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb dispatchOrigin target(Gd:row_guard):YyG s bs pl rows n bo arr tx log builder msg fence first kb(dispatchOrigin,target,Gd) ->Yhw s bs target.
Proof.
intros((Reads&prior&address&lo&inner&_& (_& (_&_&_&_&_&Tables&_) &_)) &_&Key).
destruct Key as[Sep|Created].
+assert(Q:Yet s bs tx target).
{ destruct Sep as[Before|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Reads Before)|now left]. }
pose proof Tables as(hp&_&_&_&H&Al&_).
destruct(YfwE s bs target hp H Al(proj2(Ygo s bs tx target Reads Q)))as(tab&Slot&h&r&Ph&Addr&Row&K).
destruct(proj2 Reads)as(h0&r0&P0&Slot0&Row0&Size).
assert(r=r0)by(apply(Yba s h h0 r r0(proj1 Row)(proj1 Row0));pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
+destruct(proj2(YlJ s bs tx msg fence first target Created Reads))as(h&r&H&Slot&Row&Size&Q).
exists h,r;exact(conj H(conj Slot(conj Row(conj Size(or_intror Q))))).
Qed.
Theorem Yi3B input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya1 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YuW bs tx msg cache ->mapped h ->YgC h tx ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhw h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ycm h ws bs ->w2n kb+128<=w2n ws -> (forall u p ol ort v z,lreach opcode h Yqv u ->QJ.entry_call u(strlit "get_storage_original")read_args p ol ort ->evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v),z) ->Y6C(set_locals ol(dec_clock u))bs pl rows n bo arr tx log builder msg fence first kb cache Gd) ->lreach opcode h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->body=Ygf/\ Ya(set_locals ls(dec_clock x))(strlit "addr")target/\ YgC(set_locals ls(dec_clock x))tx/\ (forall watch,(forall u ol,lreach opcode h Yqv u ->Yi0j(set_locals ol(dec_clock u))msg watch) ->Yi0j(set_locals ls(dec_clock x))msg watch) /\ Yi30(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb ws Gd.
Proof.
intros D start Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Clear Lex Call En.
destruct(YOl h x site args Lex Call)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YZy h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIj x target args body ls rt(Ydb _ _ _ _(proj1 M)Lex)Tx Call En)as(-> &Ax).
split;[reflexivity|split;[exact Ax|]].
assert(E:Yj(set_locals ls(dec_clock x))=Yj z)by(rewrite Resume;reflexivity).
destruct(Yhzf h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 KB Order All Cache u Yqv read_args Visit Called)as(_&_&_&_&Earlier).
destruct(Yi2f h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target Yqv read_args op ol ort M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Visit Called Enter)as(-> &Pc&C&K&Addr).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Visit)Called Enter)as Hit.
destruct(proj2(Yi32 input ctxt s0 k lower sys(Yh guestFn_get_storage_original) (set_locals ol(dec_clock u))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws cache value D Sys(QY.reached_trans _ _ _ _ _ _ At Hit)U P Work WS B L C Pc Loc Order K Addr(Clear u _ ol ort value z Visit Enter Read) (or_introl eq_refl)Read Cut))as(OriginalRecords&Cached).
split.
- exact(proj2(YgX z(set_locals ls(dec_clock x))tx msg E) (proj2 OriginalRecords(proj2(YgX u(set_locals ol(dec_clock u))tx msg eq_refl)(proj2 Earlier HeadLinks)))).
- destruct(Cached K88 ltac:(lia))as(Move&After).
split;[|exact(Yi31 z(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb ws Gd B L E After)].
intros watch Before;exact(Yi2W z _ msg E watch(Move watch(Before u ol Visit))).
Qed.
End QcLG.
Module QcLH.
Import QcKr.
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
Import QgA Qdl QZ QT QhH QBS QaF QaG Qyf QhV Qaq QJ Qab QcKV QY QN SiteTracker QG.
Import QfZ QQ Qap Qac QbaP Qqn Qbz Qaz QbVf QFa QcL3 QcL4 Qec Qvo QaU Qzs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Definition Yi3C {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=exists prior old address lo items,Gd address items/\YbN s bs pl rows n bo arr tx prior log old address builder msg fence first lo items.
Definition Yi3D {F}(s:state 64 F)lower ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=forall h,reached Yz s opcode h ->Yj h=Yj s ->forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->let I:=fun x:state 64 F=>YyG x bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)in forall site f args x body ls rt v z, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->lreach opcode h site x ->YJ site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z.
Theorem Yi3E input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YF s ev ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->YkS s ->YcA bs tx msg fence first s ev ->mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->lower<=clock(snd(evaluate(Yz,s))) ->Yi2p s bs pl rows n bo arr tx log builder msg fence first ->Yi3C s bs pl rows n bo arr tx log builder msg fence first Gd ->Yi3D s lower ev bs pl rows n bo arr tx log builder msg fence first Gd ->Yi2r start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core Target M Journal Time Head(prior&old&address&lo&items&OK&Rows)Calls.
split;[exact Head|].
intros h At E site args x body ls rt v z Lex Here _ _ _ _ kb cm target Kb Ptr Cell.
destruct(Yi2q input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first D Site At E Ev Warm Core Target Head)as(_&key&ptr&addr&Fr&Name&Key&Fit&_&P&C&Query).
rewrite Kb in Key;injection Key as<-;rewrite Ptr in P;injection P as<-;rewrite Cell in C;injection C as<-.
pose proof Rows as(_& (_&_&_&_&_& (hp&o&f&w&_&_&Max&BT&TF&FM&MF&FH&Bs&Ts&_) &_) &_).
destruct Core as(bs0&tx0&B&T&_&Reads).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
destruct(Yi2l input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg&J&_&Gap&Before&After).
rewrite Journal in J;injection J as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yhm input ctxt s0 k s D Site)as(block&buf&Low&_&BL&Buf&Room).
rewrite Bs in BL;injection BL as<-.
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord buf))in Buf.
rewrite(f_equal(@globals _ _)E:globals h=globals s)in Kb;rewrite Kb in Buf;injection Buf as<-.
assert(Init:YyG h bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)).
{ refine(conj(conj(Yek s h bs tx E Reads)_) (conj(fun X R=>R)Query)).
exists prior,address,lo,items;split;[exact OK|].
exact(Yc2 s h bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E(YCQ s bs pl rows n bo arr tx prior log old kb address builder msg fence first lo items ltac:(lia)Rows)). }
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u L.
pose proof(QY.reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ L))as Hit.
destruct(Ykt input ctxt s0 k s q u D Site Hit)as(b&Hb&Sk).
rewrite(Yvm s u _(proj1 M)Hit),Bs in Hb;injection Hb as<-;exact Sk. }
assert(Key:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
pose proof(YaP _ _ _ _ At)as Cut.
destruct(evaluate(opcode,h))as[r t]eqn:Run.
change(2701131776<=w2n kb)in Low.
destruct(Yi2o h t ev bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)lower r site x args(path_mapped _ _ _ _ M At)Name Fr Key ltac:(lia)Room Fit Order Gap After All(Calls h At E kb cm target Key Ptr Cell)Init Run(N.le_trans _ _ _ Time Cut)Lex Here)as(Ready&Pass&Mode).
split;[|exact(conj Ready Pass)].
intro New;destruct Mode as[Bad|Good];[|exact Good].
exfalso;exact(YgUe h bs tx msg fence first target New Bad).
Qed.
End QcLH.
Module QcLI.
Import QcKr.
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
Import QaD QbZ QbV0 QbOE QbOC QZ QT QU QaE QQ QcL3 QkM QN Qat Qae QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yi3F {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin r hp key value ret:mapped s ->w2n log+YP<=w2n tx ->YyG s bs pl rows n bo arr tx log builder msg fence first kb origin ->Yl s msg 160=Word(Yo r) ->YaT s hp r ->Yn s hp ->Yfx6 r hp key ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YyG t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After((Ix&prior&address&lo&items&OK&Rows) &Mode)Slot Tr H Q T K V Run.
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
split.
- split.
+exact(YgIp s t bs pl rows n bo arr tx log builder msg fence first _ _ _ ret Tables Ix(or_intror Slot)M T K V Run).
+exists prior,address,lo,items;split;[exact OK|].
exact(YfxB s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items r hp key value ret M After Rows(or_intror Slot)Tr H Q T K V Run).
- refine(Yi1y s t bs tx msg fence first origin _ Mode).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 s bs tx msg fence first base X Tables RX)as Joined.
apply(Yen t bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(Yfx7 s t bs tx msg fence first r hp key value ret Ow BsR TxR MsgR M Joined(or_intror Slot)Tr H Q T K V Run)).
Qed.
End QcLI.
Module QcLJ.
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
Import QT QaE Qaq QJ SiteTracker QG.
Import Qas Qba Qbe Qaz QbVj QbUv QbVJ QbUy Qap QQ QcKr QN Qbz Qab Qac QbV0 Qat QaT Qhl QkM QcL3 Qju Qbhh QjU Qb2 QcLI QD4 Qx5 QdJ QcKD QwW QgJ QbF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yi3G {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb target:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YfF c fl ev a b ->Ybi c ev msg ->Yaj bs tx ->YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YyG c bs pl rows n bo arr tx log builder msg fence first kb target ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->YyG t bs pl rows n bo arr tx log builder msg fence first kb target.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Low Fit Gap After(Rows&Mode)Run.
destruct(proj1(YgmV c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb M Fr Ev Sk Car Links Order Prefix Run))as(e&u&hp&rv&G&D&B&W&Me&Slot&Tr&H&Q&T&K&V&Body&E).
pose proof(Yi1z bs pl rows n bo arr tx log builder msg fence first kb target c e Low Fit Order Gap After G D B(or_intror(or_intror W))Rows Mode)as Pre.
destruct(Yi3F e u bs pl rows n bo arr tx log builder msg fence first kb target b hp(YE bs) (n2w 1)rv Me After Pre Slot Tr H(or_intror Q)T K V Body)as(Ru&Qu).
refine(Yi1z bs pl rows n bo arr tx log builder msg fence first kb target u t Low Fit Order Gap After(f_equal(@globals _ _)E) (f_equal(@memaddrs _ _)E) (f_equal(@be _ _)E)_ Ru Qu).
left;intros ptr _;rewrite(f_equal(@memory _ _)E:memory t=memory u);reflexivity.
Qed.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem Yi3H {F}(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache target site args body ls rt v:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->YyG x bs pl rows n bo arr tx log builder msg fence first kb target ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YyG z bs pl rows n bo arr tx log builder msg fence first kb target.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Gap After Lex Here(Rows&Mode)En Run.
destruct(proj1(Yhze h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Lex))as Mx.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yxg)as ->.
set(e:=set_locals ls(dec_clock x))in*.
refine(Yi3G e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb target Mx Fr Name(All site x Lex) (Yi5 x e fl ev c d eq_refl Car)L Order(YcV x e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Low Fit Gap After _ Run).
exact(Yi1z bs pl rows n bo arr tx log builder msg fence first kb target x e Low Fit Order Gap After eq_refl eq_refl eq_refl(or_introl(fun _ _=>eq_refl))Rows Mode).
Qed.
End QcLJ.
Module QcLK.
Import Qey Qmi Qat QcKN.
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
Import QgA QD4 QyT Q8D Qdl QZ QT QhH QBS QaF QaG Qyf Qf8 QdE QhV Qaq QJ Qab QcL2 QcKV QY QN SiteTracker QG.
Import Qd3 QfZ QQ Qap Qac Qai QbaP Qqn Qbz Qaz QbVf QFa QcL3 QcL4 QcL6 QI5 Qcp Qa0 QcL7 Qe5 QcD.
Open Scope N_scope.
Import QcLF QqS QcLG QbUv QbUw.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Import QcLH QcLJ QcLA QcKr Qh0.
  Definition write_guard {F}(s:state 64 F)bs tx msg fence first frames:row_guard:=fun _ items=>Ycx s bs tx msg fence first frames ->forall p r,List.In(p,r)frames ->forall base len,YeY s p base len ->forall q,List.In q items ->Yau(Yi05 base len)q.
Definition Yi3I {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=Yi2p s bs pl rows n bo arr tx log builder msg fence first/\ exists ws item old,Yay s ws item/\ Y6C s bs pl rows n bo arr tx log builder msg fence first old item Gd.
Import QcKY.
Definition Yi3J {F}(s:state 64 F)lower ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=forall h,reached Yz s opcode h ->Yj h=Yj s ->forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->let I:=fun x:state 64 F=>YyG x bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)in forall site f args x body ls rt v z, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->lreach opcode h site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->(I x ->I z) /\ (f=strlit "get_storage" ->forall watch,(forall u ol,lreach opcode h Yqv u ->Yi0j(set_locals ol(dec_clock u))msg watch) ->Yi0j(set_locals ls(dec_clock x))msg watch).
Theorem Yi3K input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YF s ev ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->YkS s ->Yav s ->YcA bs tx msg fence first s ev ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,s))) ->mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yi3I s bs pl rows n bo arr tx log builder msg fence first Gd ->Yi3J s lower ev bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev(child&rec&a&b&Fr&Lo&Gap&Stack&L)Core LinksAt Target U P Cut M Journal(Head&cw&item&old&Live&Log&floor&address&lo&items&OK&Rows&Apart)h At E kb cm target Kb Ptr Cell I site fn args x body ls rt v z Cases Lex Call En Run Time.
pose proof(proj1 Stack)as Ch;unfold YF in Ev,Ch;rewrite Ev in Ch;injection Ch as<-.
pose proof(proj1 L)as(hp&o&f&w&H&Al&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(Yi2l input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg&J&_&KeyGap&Before&After).
rewrite Journal in J;injection J as<-.
destruct(Yhm input ctxt s0 k s D Site)as(block&key&Low&_&BL&Key&Fit).
rewrite Bs in BL;injection BL as<-.
assert(Ks:FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite<-(f_equal(@globals _ _)E:globals h=globals s);exact Kb. }
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord key))in Key.
rewrite Ks in Key;injection Key as<-.
change(2701131776<=w2n kb)in Low.
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Ks)as(Order&ws&cache&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(YgQ s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St&Lh).
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u Visit.
pose proof(QY.reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ Visit))as Hit.
destruct(Ykt input ctxt s0 k s q u D Site Hit)as(b0&Hb&Sk).
rewrite(Yvm s u _(proj1 M)Hit),Bs in Hb;injection Hb as<-;exact Sk. }
destruct Cases as[Warm|Other].
- subst fn. split;[|intro Bad;discriminate Bad]. intro Pre.
refine(Yi3H h x z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache(h,target,Gd)site args body ls rt v(path_mapped _ _ _ _ M At)Lh(proj1 St)Fr Kb ltac:(lia)Fit Order _(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)KeyGap After Lex Call Pre En Run).
exact All.
- destruct(live_cache_unique s ws cache cw item(proj1 Cache)Live)as(-> & ->).
assert(Initial:Y6C h bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ split;[exact Log|exists floor,address,lo,items;split;[exact OK|split;[|exact Apart]]].
exact(Yc2 s h bs pl rows n bo arr tx floor log kb address builder msg fence first lo items Before After E(YCQ s bs pl rows n bo arr tx floor log old kb address builder msg fence first lo items ltac:(lia)Rows)). }
pose proof(Yi2y h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Gd(path_mapped _ _ _ _ M At)Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)Before KeyGap After Initial)as Reads.
destruct Core as(bs0&tx0&B&T&Code&Read).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
assert(Ix:Yd5 s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Read)).
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm0&target0&Ptr0&Cell0&Safe&Readable).
assert(Mem:memory h=memory s)by exact(f_equal(@memory _ _)E).
unfold Yl in Ptr0,Cell0;rewrite<-Mem in Ptr0,Cell0.
unfold Yl in Ptr,Cell;rewrite Ptr in Ptr0;injection Ptr0 as<-;rewrite Cell in Cell0;injection Cell0 as<-.
pose proof(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)as ChCache.
destruct Other as[Original|Current].
2:{ subst fn.
destruct(LinksAt bs tx Bs Ts)as(_&Linked&_).
assert(HeadLinks:YgC h tx).
{ apply(proj2(YgX s h tx msg E)).
unfold YgC;split;apply Linked;cbn[tx_rows List.In];tauto. }
assert(Sep:forall u p ol ort v0 z0,lreach opcode h Yqv u ->QJ.entry_call u(strlit "get_storage_original")read_args p ol ort ->evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v0),z0) ->Y6C(set_locals ol(dec_clock u))bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ intros u p ol ort v0 z0 Visit Ent R0.
assert(Here:YJ Yqv(strlit "get_storage_original")read_args)by(split;reflexivity).
exact(Reads u Yqv read_args ol Visit Here). }
destruct(Yi3B input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt Gd D Site At U P Cut Work WS Before After Loc(path_mapped _ _ _ _ M At)HeadLinks Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Safe Ptr Cell(Yiy s h bs target E Readable)ChCache(Ypg s h ws bs E Placed)PW Sep Lex Call En)as(-> &Addr&Links&Transfer&Place&fresh&Prefix&Gaps&Clear).
split;[|intros _;exact Transfer]. intro Pre.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Call En)as Enter.
pose proof(Yi1z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)x(set_locals ls(dec_clock x))ltac:(lia)Fit Order KeyGap After eq_refl eq_refl eq_refl(or_introl(fun _ _=>eq_refl)) (proj1 Pre)(proj2 Pre))as Init.
exact(Yi39 input ctxt s0 k lower s(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws fresh v D Site(QY.reached_trans _ _ _ _ _ _ At Enter)U P Work WS Before After Prefix Place Gaps Order(Yi3A _ bs pl rows n bo arr tx log builder msg fence first kb h target Gd Init)Addr Init Clear ltac:(lia)Fit KeyGap ltac:(lia) (All site x Lex)Links Run Cut). }
subst fn. split;[|intro Bad;discriminate Bad]. intro Pre.
pose proof(Reads x site args ls Lex Call)as Required.
destruct(Yi2f h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt(path_mapped _ _ _ _ M At)Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Safe Ptr Cell(Yiy s h bs target E Readable)ChCache(Ypg s h ws bs E Placed)PW Lex Call En)as(-> &Pc&C&K&Addr).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Call En)as Enter.
refine(Yi34 input ctxt s0 k lower s(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws cache v D Site(QY.reached_trans _ _ _ _ _ _ At Enter)U P Work WS Before After C Pc Loc Order K Addr _ Required Run Cut).
exact(Yi1z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)x(set_locals ls(dec_clock x))ltac:(lia)Fit Order KeyGap After eq_refl eq_refl eq_refl(or_introl(fun _ _=>eq_refl)) (proj1 Pre)(proj2 Pre)).
Qed.
Theorem Yi3L input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YF s ev ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->YkS s ->Yav s ->YcA bs tx msg fence first s ev ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->lower<=clock(snd(evaluate(Yz,s))) ->Yi3I s bs pl rows n bo arr tx log builder msg fence first Gd ->Yi2r start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core LinksAt Target U P M Journal Cut Source.
pose proof Source as(Head&ws&item&old&_&_&prior&address&lo&items&OK&Rows&_).
refine(Yi3E input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd D Site Ev Warm Core Target M Journal Cut Head ltac:(exists prior,old,address,lo,items;exact(conj OK Rows))_).
intros h At E kb cm target K Ptr Cell I site fn args x body ls rt v z Cases Lex Call Pre En Run Time.
exact(proj1(Yi3K input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd D Site Ev Warm Core LinksAt Target U P Cut M Journal Source h At E kb cm target K Ptr Cell site fn args x body ls rt v z Cases Lex Call En Run Time)Pre).
Qed.
End QcLK.
Module QcLL.
Import QcKr.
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
Import QcD Qhe Qb9S Qas QZ QbFc Qb9a Qvo Qab QcF Qd3 QcKs QcKo Q2W QcLK Qey Qmi QgR QaJ Qau Qat Qcr.
Open Scope N_scope.
Import ListNotations.
  Lemma Yi3M {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo inner b len:YbN x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner -> (forall r,List.In r inner ->forall c k,YV r c k ->YU b len c k) ->YGC x tx log b len.
Proof.
intros(prior& (count&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist& (hp&old&fresh&warm&Lay) &_&Ext&Cv) &_)Safe cnt i h r E Lt T H R No c k Seg.
rewrite N in E;injection E as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q&I&A).
destruct(Ext hp old fresh warm Lay)as(Group&_).
destruct(proj1 Group q(in_or_app _ _ _(or_introl I)))as(Rq&_).
assert(q=r)by exact(Yba x hp h q r Rq R A).
subst q;exact(Safe r I c k Seg).
Qed.
Lemma Yi3N {F}(x:state 64 F)frames bs pl rows n bo arr tx log buf address msg fence first lo inner:YbN x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner -> (forall r,List.In r inner ->Yau(fun b len=>exists p q,List.In(p,q)frames/\YeY x p b len)r) ->YNh x frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Rows Safe;split.
- destruct Rows as(prior& (count&H) &_).
exists address,count,prior,inner;exact H.
- intros p q I b len Seg.
refine(Yi3M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _).
intros r InR c k S;apply(Safe r InR b len c k);[exists p,q;auto|exact S].
Qed.
  Theorem Yi3O {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item floor kb address lo inner(Gd:row_guard):YbY s bs ws item ->sourceBase<=w2n ws ->Ycm s ws bs ->w2n bs<=w2n log ->YbN s bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner ->Gd address inner ->Yi3I s bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros W Low Place Gap Rows OK.
pose proof Rows as(_& (_&_&_&_&_&Rt&_&Ext&_) &_).
pose proof(Yi20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W Low Place Rt)as Head.
split;[exact Head|].
destruct Rt as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&A&Cap&BT&TF&FM&MF&FH&_).
exists ws,item,kb;split.
- exists hp;refine(conj H(conj A(conj Cap(conj Low _)))).
exact(Yjd s s bs hp ws item W ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- pose proof(Yl7 s bs ws item Low W)as Fit.
split.
+intros b len Seg;right;exact(N.le_trans _ _ _(proj2(proj2(Fit b len(or_intror Seg))))Gap).
+exists floor,address,lo,inner;split;[exact OK|split;[exact Rows|]].
intros r I b len c k Seg S;left.
destruct(Ext hp old fresh warm Lay)as(Group&_).
pose proof(Yf32 s bs pl rows n bo arr tx log builder fence first hp _ r c k Group(in_or_app _ _ _(or_introl I))S)as Floor.
specialize(Fit b len(or_intror Seg));lia.
Qed.
Lemma Yi3P {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames ws item:YbY s bs ws item ->sourceBase<=w2n ws ->Ycm s ws bs ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ycx s bs tx msg fence first frames ->Yj1 s bs pl rows n bo arr tx log builder msg fence first/\Yi1m s frames.
Proof.
intros W Low Place Rt(owns&_&Above).
split;[exact(Yi20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W Low Place Rt)|].
pose proof(Yl7 s bs ws item Low W)as Fit.
destruct Rt as(hp0&os&fs&ws0&_&_&_&BT&TF&FM&_).
destruct W as(K& (_&Sl) &_&_&B&V&Str&T).
intros hp w q C.
destruct(cache_transfer(Yj s)s hp w q eq_refl eq_refl eq_refl C)as(K' & (_&Sl') &_&_&B' &V' &Str' &T').
change(FLOOKUP(globals s)(strlit "ws")=Some(ValWord w))in K'.
rewrite K in K';injection K' as<-.
assert(E:q=item).
{ refine(Yba s hp bs q item(conj B'(conj V'(conj Str'(YL9 _ _ _ _ _ _ T')))) (conj B(conj V(conj Str(YL9 _ _ _ _ _ _ T))))_).
change(Yl s ws 32=panSem.Word(Yo q))in Sl';congruence. }
subst q;intros b len c k(p&r&I&Rel)Seg;right.
pose proof(proj2(Above p r I b len Rel));specialize(Fit c k(or_intror Seg));lia.
Qed.
End QcLL.
Module QcLM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcKl QcKN Qcr Q6a Qat.
Open Scope N_scope.
Lemma Yi3Q {F}(s:state 64 F)msg hp ws item:YbY s hp ws item ->w2n ws<=w2n msg ->Yau(Yi03 msg)item ->Yi1f s msg.
Proof.
intros(W& (_&Slot) &_&_&R)Low Apart top w i(W1& (_&Slot1) &_&_&R1).
rewrite W in W1;injection W1 as<-.
rewrite Slot in Slot1;injection Slot1 as Addr.
rewrite<-(YecU s top i R1),<-Addr,(YecU s hp item R).
exact(conj Low Apart).
Qed.
End QcLM.
Module QcLN.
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
Import QD4 QhH Qsm QaF QdJ Qab QJ QcKl QcLM Qd3 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Theorem Yi3R input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yj1 s bs pl rows n bo arr tx log builder msg fence first ->Y5I start s ev rec/\Yi1f(Yj s)msg.
Proof.
intros D start Site Links Owner.
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Kb&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Kb)as(_&ws&item&WS&Work&_&Loc&_&Prefix&Apart).
pose proof(YcV s(Yj s)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)as Frame.
split.
- exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,a,b;split;[exact Links|].
intros key Eq;change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord key))in Eq.
unfold QZl.YeE in Kb;rewrite Kb in Eq;injection Eq as<-.
exists ws,item;exact(conj Work(conj Apart Frame)).
- destruct Frame as((hp&_&_&_&_&Cache) &_).
pose proof(proj1 Links)as(_&_&_&_&_&_&_&BT&TF&FM&_).
apply(Yi3Q(Yj s)msg hp ws item Cache ltac:(lia)).
intros c len d size(-> & ->)Seg;exact(proj2(proj2(Loc d size Seg))).
Qed.
End QcLN.
Module QcLO.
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
Import QAx QbOy QLt QZ QT QU Qee QaF Qap QbD QaV Qbo QbE7 QQ Qbu Qbc QJ Qab Qaj Qgz QY QN QG QdU Qar.
Import Qco Qbv Qs4 Qj7 QIo QbTD Qb1 BBCopy.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate dispatcher.
Theorem Yi3S {F}(start a out:state 64 F)ev rec l op:mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YOq(Yj a)ev rec l ->Yad a ev ->YZ a ->YeD a ->evaluate(Yz,a)=(None,out) ->qbb a ev rec out.
Proof.
intros Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call.
destruct(Ywc a ev Bf Ba(Ready ev(proj1(proj1 St))))as(H32&G64&Gas&Align&_).
assert(Al:YdU a ev)by(eexists;exact(conj H32 Align)).
set(gas:=load_table(memory a)ev 64)in*.
set(height:=load_table(memory a)ev 16).
assert(H16:Yl a ev 16=Word height)by apply Ybx.
set(P:=qbb a ev rec).
assert(Pcl:forall x y,Yj y=Yj x ->P x ->P y)by(intros;apply(Yho a x y ev rec);assumption).
set(en_d:=Ya2 a(n2w op)).
pose proof(Yjn _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfQS en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yj en=Yj a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yx en=Yx a)by(unfold Yx;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(YeG a en ev rec MG St)as Sen.
assert(W:YOq en ev rec l)by(change(YOq(Yj en)ev rec l);rewrite SFa;exact Logs).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yad en ev)by exact(Yem a en ev MG Bf).
assert(Baen:YZ en)by(unfold YZ,YaH in*;rewrite G;exact Ba).
assert(H16e:Yl en ev 16=Word height)by(unfold Yl in*;rewrite Mem;exact H16).
assert(G64e:Yl en ev 64=Word gas)by(unfold Yl in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y75 en ev rec l en).
{ split;[exact(conj Sen W)|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(Yoc a a en ev rec MG(conj(conj St Al)(N.le_refl _))))|apply N.le_refl]. }
pose proof(YgDI start en ev rec l _ gas height Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:YaX o)by(destruct o;[exact Fl|contradiction Fl]).
destruct(PP en o zz(reached_root _ _)L0 Body Lf)as((Sz&_) &Bz&_&Oz&_).
refine(conj(conj Sz _)Bz);intros c A;rewrite(Oz c A);exact(f_equal(fun m=>m c)Mem). }
split;[exact(Y7D a out ev rec _ Fetch M Fe Gap(fun z r E G=>proj1(Transfer z r E G))Call)|].
refine(proj2(Ydct a out ev rec _ Fetch M Fe Gap(conj(proj1 St)Bf)_ Call)).
intros z r E Fz;destruct(Transfer z r E Fz)as((Sz&_) &Bz);exact(conj(proj1 Sz)Bz).
Qed.
End QcLO.
Module QcLP.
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
Import QbOy QLt QZ QT QU QeY Qee QaF Qaa Qap QbD QaV Qbo QbE7 QQ Qbu Qbc QJ Qab Qaj Qgz QY QN QG QdU Qar QbTB Qae Qad QbTE QbBR QgH QfP Qay Qao Qb1.
Import QaR QbTA Qco Qbv QbTG BBCopy QcLO.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem Yi3T {F}(start a out:state 64 F)ev rec l op(hp:word 64) (Q:word 64->Prop):YHI a ev l hp Q ->mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YOq(Yj a)ev rec l ->Yad a ev ->YZ a ->YeD a ->evaluate(Yz,a)=(None,out) ->YgDQ a out ev rec hp Q.
Proof.
intros Storage Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call.
destruct(Ywc a ev Bf Ba(Ready ev(proj1(proj1 St))))as(H32&G64&Gas&AlignLen&_).
assert(Al:YdU a ev)by(eexists;exact(conj H32 AlignLen)).
set(gas:=load_table(memory a)ev 64)in*.
set(height:=load_table(memory a)ev 16).
assert(H16:Yl a ev 16=Word height)by apply Ybx.
pose proof Storage as(data&count&cap&H&Hi&_&_&_&_&_&_&Cells).
assert(Below:forall c,Q c ->w2n c+8<=w2n hp)by(intros c A;exact(proj1(Cells c A))).
set(P:=fun z:state 64 F=>YgDQ a(Yj z)ev rec hp Q).
assert(Pcl:forall x y,Yj y=Yj x ->P x ->P y)by(unfold P;intros x y E;now rewrite E).
set(en_d:=Ya2 a(n2w op)).
pose proof(Yjn _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfQS en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yj en=Yj a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yx en=Yx a)by(unfold Yx;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(YeG a en ev rec MG St)as Sen.
assert(W:YOq en ev rec l)by(change(YOq(Yj en)ev rec l);rewrite SFa;exact Logs).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yad en ev)by exact(Yem a en ev MG Bf).
assert(Baen:YZ en)by(unfold YZ,YaH in*;rewrite G;exact Ba).
assert(H16e:Yl en ev 16=Word height)by(unfold Yl in*;rewrite Mem;exact H16).
assert(G64e:Yl en ev 64=Word gas)by(unfold Yl in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y75 en ev rec l en).
{ split;[exact(conj Sen W)|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(Yoc a a en ev rec MG(conj(conj St Al)(N.le_refl _))))|apply N.le_refl]. }
assert(Hen:Yn en hp)by(unfold Yn;rewrite G;exact H).
pose proof(YgDL start en ev rec l _ gas height hp Q Hen Hi Below Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:YaX o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)Q en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply YgDB|]. change(YHI(Yj en)ev l hp Q);rewrite SFa;exact Storage. }
destruct(PP en o zz(reached_root _ _)Init Body Lf)as(((Sz&_) &_&Arena&_) &B&T&Keep&Slots&stop&Le&_&_&_&_&Hs&Lim&_).
destruct Arena as(h&fp&sp& (Hh&_) &_&_&_&_&_&Align&_).
unfold Yn in Hs;rewrite Hh in Hs;injection Hs as<-.
rewrite G in B,T;rewrite Mem in Keep;unfold Yl in Slots;rewrite Mem in Slots.
exact(conj(proj1 Sz)(conj B(conj T(conj Keep(conj Slots(ex_intro _ h(conj Hh(conj Align(conj Le Lim))))))))). }
destruct(Yaz YA Yz a)as(kk&W).
destruct(YhL a out _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&HH&_)]).
- exact(Transfer z _ Run Logic.I).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Mz:mapped z)by exact(YI _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(Yiv u out exn(proj1 Mz)Er Handler)as(err&ls&v&rv& -> &Arg&Body&End).
set(entry:=set_locals ls(dec_clock u))in*.
assert(Pre:YgDQ a entry ev rec hp Q)by exact(Transfer z _ Run eq_refl).
destruct Pre as((Ev&Cur&Empty&_) &B&T&Keep&Slots&stop&Hs&Align&Bounds).
destruct(Ypr entry v ev rec err rv(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fe Gap Arg Body)as(Keys&Words).
pose proof(YcS a ev rec St)as Rlo.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(MemO:memory out=memory v)by exact(f_equal(@memory 64 F)End).
assert(GO:globals out=globals v)by exact(f_equal(@globals 64 F)End).
split;[exact(proj1(proj1(proj1(Yi3S start a out ev rec l op Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call))))|].
rewrite GO,(Keys(strlit "bs")ltac:(cbn;tauto)),(Keys(strlit "ts")ltac:(cbn;tauto)).
split;[exact B|split;[exact T|split]].
+intros c A;rewrite MemO,Words;[exact(Keep c A)|].
specialize(Below c A);split;[intros i I E;subst c;rewrite Off in Below by(cbn in I;intuition lia);lia|intros ->;lia].
+split.
*intros i I;rewrite<-(Slots i I);unfold Yl;rewrite MemO;apply Words;split.
-- intros j' J' E;apply(f_equal w2n)in E;rewrite !Off in E by(cbn in J';intuition lia);cbn in J';intuition lia.
-- intro E;apply(f_equal w2n)in E;rewrite Off,R32 in E by lia;lia.
*exists stop;split;[unfold Yn;rewrite GO,Keys by(cbn;tauto);exact Hs|exact(conj Align Bounds)].
Qed.
  Definition Yi3U {F}(a:state 64 F)ev(msg:word 64):=forall l data,Yl a ev 88=panSem.Word l ->Yl a l 0=panSem.Word data ->w2n data<scratchStart ->w2n msg+40<=w2n data.
Lemma Yi3V {F}(start a out:state 64 F)ev rec l op bs tx msg fence first owns:mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YOq(Yj a)ev rec l ->Yad a ev ->YZ a ->YeD a ->evaluate(Yz,a)=(None,out) ->Y7 a bs tx msg fence first owns ->Yl out ev 112=Yl a ev 112/\ (Yi3U a ev msg ->Yl out msg 32=Yl a msg 32).
Proof.
intros Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call(hp&old&fresh&warm&H&_&Max&_&_&_&Size&Room&_).
change(w2n Yy)with scratchStart in Max.
assert(Storage:YHI a ev l hp(fun c=>Yi3U a ev msg/\c=(msg+n2w 32)%w)).
{ change(YOq a ev rec l)in Logs.
destruct Logs as((_&l' &data&n&cap&Slot&Vec&Low&High&Pos&Fit&End&_) &_&Ptr).
rewrite Ptr in Slot;injection Slot as<-.
exists data,n,cap;refine(conj H(conj Max(conj Vec(conj Pos(conj Fit(conj Low(conj High(conj End _)))))))).
intros c(Floor& ->);rewrite Yq by(pose proof(w2n_lt hp);lia).
split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(Floor l data Ptr(proj1 Vec)Heap);lia. }
destruct(Yi3T start a out ev rec l op hp _ Storage Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call)as(_&_&_&Keep&Slots&_).
exact(conj(Slots 112(or_introl eq_refl))(fun Floor=>Keep _(conj Floor eq_refl))).
Qed.
End QcLP.
Module QcLQ.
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
Import QbOy QZ QfB QcKt QcLP Qmi Qab.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Lemma Yi3W {F}(x s:state 64 F)ev msg rec l:memory s=memory x ->Yi22 x ev msg ->YOq(Yj s)ev rec l ->Yi3U s ev msg.
Proof.
intros E Floor((_&Log) &_)p d Slot Ptr Low.
pose proof(Yi23 x s ev msg _ E Floor Log p d Slot Ptr Low);lia.
Qed.
Lemma Yi3X {F}(x s:state 64 F)ev msg rec:memory s=memory x ->Yi22 x ev msg ->YcG s ev rec -> (forall l data,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->w2n data<scratchStart ->w2n msg+176<=w2n data) /\ (forall b len,YeY s ev b len ->w2n msg+176<=w2n b).
Proof.
intros E Floor(tab&keys&nodes&ord&cap&size&stride&_&_&_&Owned&_).
split;[exact(Yi23 x s ev msg _ E Floor Owned)|].
intros base len R;apply(Floor base len);left.
unfold YeY,Yl in R;now rewrite E in R.
Qed.
End QcLQ.
Module QcLR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QfY QbRG Ql5 Qaw QdX QmM QeY Qb1 QaF Qap QaG QbD Qfp QbRI Qnd Qmq QQ QbRH Qnf QVn QWY Qmb QHV QdT QbRF Qhq QJ QN QG Qkh Qku Qmc Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Lemma Yi3Y input ctxt s0 k a u v ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->Ynd a v ->eval a Yar=Some(ValWord(n2w v)) ->evaluate(Yz,a)=(None,u) ->mapped a ->YZ a ->YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YdX a u ev rec/\Yad u ev.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap.
pose proof(YcS a ev rec L)as Lo.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy&Ready)|[->|[(rev& ->)|(Store&Check)]]]].
- exact(Yg6D input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap Lo L Buf Arena(YVU start a M(Yaa guestAst _ s0 D)Site)Body).
- destruct(Ywc a ev Buf Arena(Ready ev E))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Copy as[->|[->|[->| ->]]].
+exact(Yg67 input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg67 input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg64 input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg6A input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap Lo L Buf Arena Lc Gc Gc2 Alc Rfc Body).
- pose proof(YfM2 a u ev rec Fetch Ma Fr Gap L Buf Arena Body)as B.
split;[exact B|].
destruct(YfU2 a u Ma Arena Fetch Body(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact Out.
- exact(Yg5x input ctxt s0 k a u rev ev rec D Site Fetch Ma Fr Gap L Buf Arena Body).
- destruct(Ye2p a ev rec Fr(proj1 L)Buf(Check ev E))as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Store as[->| ->].
+exact(YfN9 true a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
+exact(YfN9 false a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
Qed.
Lemma Yi3Z input ctxt s0 k a u v ev rec l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->Ynd a v ->eval a Yar=Some(ValWord(n2w v)) ->evaluate(Yz,a)=(None,u) ->mapped a ->YZ a ->YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->placeP a ev rec l ->placeP u ev rec l/\ forall x,Yna ev rec x ->Yfq ev rec x ->w2n rec<=w2n x ->x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w -> (forall i,List.In i YT7 ->Ymy(w2n ev+i)8 x) ->cellP a ev rec x(memory a x) ->memory u x=memory a x.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap Place.
pose proof(YcS a ev rec L)as Lo.
pose proof(YVU start a M(Yaa guestAst _ s0 D)Site)as ReadyK.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy&Ready)|[->|[(rev& ->)|(Store&Check)]]]].
- split;[exact(YfWy input ctxt s0 k a u ev rec l D Site Fetch Ma Fr Gap Lo Buf Arena Place ReadyK Body)|].
intros x C H R N32 N40 _ P.
exact(YfWx input ctxt s0 k a u ev rec x D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P ReadyK Body).
- destruct(Ywc a ev Buf Arena(Ready ev E))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Copy as[->|[->|[->| ->]]].
+split;[exact(YfOd input ctxt s0 k a u true ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Place Body)|].
intros x C H R N32 N40 _ P.
exact(YfOc input ctxt s0 k a u true ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+split;[exact(YfOd input ctxt s0 k a u false ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Place Body)|].
intros x C H R N32 N40 _ P.
exact(YfOc input ctxt s0 k a u false ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+split;[exact(YfOL input ctxt s0 k a u ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Place Lc Gc Gc2 Alc Rfc Body)|].
intros x C H R N32 N40 _ P.
exact(YfOK input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
+split;[exact(YfUT input ctxt s0 k a u ev rec l _ _ D Site Fetch Ma Fr Gap Lo Buf Arena Place Lc Gc Gc2 Alc Rfc Body)|].
intros x C H R N32 N40 _ P.
exact(YfUS input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
- split;[exact(YfMR a u ev rec l Fetch Ma Fr Gap Buf Arena Place Body)|].
intros x C H R N32 N40 _ P;exact(YfMQ a u ev rec x Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Body).
- split;[exact(YfNx input ctxt s0 k a u rev ev rec l D Site Fetch Ma Fr Gap Buf Arena Place Body)|].
intros x C H R N32 N40 O P;exact(YfNw input ctxt s0 k a u rev ev rec x D Site Fetch Ma Fr Gap C H R N32 N40 O Buf Arena P Body).
- destruct(Ye2p a ev rec Fr(proj1 L)Buf(Check ev E))as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Store as[->| ->].
+split;[exact(YfNZ a u ev rec l cur gas Fetch Ma Fr Gap Buf Arena Len Gas Cap Align Roof Place Body)|].
intros x C H R N32 N40 _ P;exact(YfNY a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
+split;[exact(YfNP a u ev rec l cur gas Fetch Ma Fr Gap Buf Arena Len Gas Cap Align Roof Place Body)|].
intros x C H R N32 N40 _ P;exact(YfNO a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
Qed.
End QcLR.
Module QcLS.
Import Qm4.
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
Import QV8 Q1E QbFw QMI QAx QbbM QbZ9 Qf3 QbDe QVS Qag QdX Qgp QeY QdM QaF Qaa QfB QbJ Qah Qa6 Qlh QazD Qzs Qyf Qfp QQ Qbu Qbc QwM QBh Qgb QJ QcKu QIa Qmi QaR QN Qau QG Qkh Qaz Qbz QgP Qae QVr QbEZ Qad QbD Qar QcLR QfY Qan Qhq QdT Qaw Qmq.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")YdE Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst dispatcher.
  Theorem Yi3a input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l(byte:word 8)bs tx msg fence first owns PropertyOfSegment:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->(((Ylf byte \/w2n byte=64) \/w2n byte=92) \/Ynd a(w2n byte)) ->w2n YG<=w2n bs -> (Ynd a(w2n byte) ->Yad a ev) ->YZ a ->eval a Yar=Some(ValWord(w2w byte)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YaC a ev rec tail ->Y7 a bs tx msg fence first owns ->evaluate(Yz,a)=(None,out) ->YtB a msg ->Yi2E a PropertyOfSegment -> (forall x,YeP a ev x ->memory out x=memory a x) /\ xinv ev rec tail l out/\ Yeu a out ev rec/\ Yi2E out PropertyOfSegment.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N Live Chain Rt Call FloorAtInput Old.
pose proof Live as(_&Ps&_).
pose proof Live as(Sx& (Act&Tl&_) &Pl&L88).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof(YcS a ev rec Sx)as Low.
destruct(Y99 input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
rewrite Bs in B;injection B as<-.
change(w2n Yy)with scratchStart in Hi.
assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Obs:Yeu a out ev rec).
{ destruct Cases as[Cases|LoadOp].
2:{ exact(proj2(proj1(Yi3Y input ctxt s0 k a out _ ev rec D Ms Site LoadOp Fetch Call M Arena Sx(Buf LoadOp)Fe Gap))). }
destruct Cases as[Arith|Tload].
- assert(Price:Y1V(n2w(w2n byte))=true).
{ destruct Arith as[Ar|Eq];[exact(proj2(YgVi byte Ar))|rewrite Eq;vm_compute;reflexivity]. }
exact(proj2(YWI input ctxt s0 k a out ev rec _ D Site Price Fetch M Fe Gap Sx Call)).
- change(eval a Yar=Some(ValWord(n2w(w2n byte))))in Fetch;rewrite Tload in Fetch.
exact(proj2(YfSw input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)). }
assert(Effects:placeP out ev rec l/\ FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr") /\ (forall x,w2n msg+176<=w2n x ->w2n x+8<=w2n hp ->memory out x=memory a x) /\ (forall x,Yna ev rec x ->Yfq ev rec x ->scratchStart<=w2n x ->w2n rec<=w2n x ->x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w -> (forall i,List.In i YT7 ->Ymy(w2n ev+i)8 x) ->cellP a ev rec x(memory a x) ->memory out x=memory a x)).
{ destruct Cases as[Cases|LoadOp].
2:{ destruct(Yi3Z input ctxt s0 k a out _ ev rec l D Ms Site LoadOp Fetch Call M Arena Sx(Buf LoadOp)Fe Gap(conj Sx(conj Pl L88)))as(Placed&Protect).
pose proof(YVU start a Ms(Yaa guestAst _ s0 D)Site)as Rdy.
destruct(YgEV input ctxt s0 k a out _ ev rec hp D Site LoadOp Rdy M Arena Sx(Buf LoadOp)Fetch Fe Low Gap Hp Hi Call)as(_&Keys&Wint).
split;[exact Placed|split;[exact(Keys(strlit "heap_ptr")(or_introl eq_refl))|split]].
- intros x L H;exact(Wint x ltac:(lia)ltac:(lia)).
- intros x Cls Hd _;exact(Protect x Cls Hd). }
destruct Cases as[Cases|Tload].
2:{ change(eval a Yar=Some(ValWord(n2w(w2n byte))))in Fetch;rewrite Tload in Fetch.
destruct(YM5 input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ykt input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YE bs)+52<=scratchStart)by lia.
split;[exact(YfT1 input ctxt s0 k a out ev rec l D Site Fetch M Fe Gap(conj Sx(conj Pl L88))Call)|].
destruct(YfTB input ctxt s0 k a out ev rec kb(YE bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_&Keys&Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
- intros x L H;exact(Wint x ltac:(split;right;lia)ltac:(lia)).
- intros x Cls Hd Sa _ _ _ _ Cell;exact(YfT0 input ctxt s0 k a out ev rec x D Site Fetch M Fe Gap Cls Hd Sa Cell Call). }
destruct Cases as[Ar|Eq].
- pose proof(proj1(YgVi byte Ar))as Check.
split;[exact(YfZt input ctxt s0 k a out ev rec l ws _ D Site Check Fetch Fe Gap W(conj Sx(conj Pl L88))Call)|].
destruct(YfZv input ctxt s0 k a out ev rec _ ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
+intros x L H;exact(Wint x ltac:(lia)ltac:(lia)).
+intros x Cls Hd Sa _ _ _ _ Cell;exact(YfZr input ctxt s0 k a out ev rec x ws _ D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)Cell Call).
- assert(Check:YfIc(n2w(w2n byte))=true)by(rewrite Eq;exact ancestor_byte_checked).
assert(Lb:w2n bs+80<=scratchStart)by lia.
split;[exact(YfM6 start a out ev rec l bs _ Ms Site Check Fetch Fe Gap Bs Lb(conj Sx(conj Pl L88))Call)|].
destruct(YfM8 start a out ev rec _ bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_&Keys&Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
+intros x L H;exact(Wint x ltac:(lia)ltac:(lia)).
+intros x Cls Hd Sa _ _ _ _ Cell;exact(YfM5 start a out ev rec x bs _ Ms Site Check Fetch Fe Gap Cls Hd Bs Lb ltac:(right;lia)Cell Call). }
destruct Effects as((Wo&Plo&L88o) &Heap&Wint&High).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YvG a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
  assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeY a p b len ->forall x,YD b len x ->w2n msg+176<=w2n x/\w2n x+8<=w2n hp).
{ intros p r b len I Rs x Cw.
pose proof(FloorAtInput ev rec tail Chain p r I b len(or_introl Rs))as Mb.
assert(Pp:YEa a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YfC a ev rec Act)|exact(YfC a p r(Tl p r I))]).
destruct(YJt a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YD in Cw;split;lia. }
assert(Keep:forall x,YeP a ev x ->memory out x=memory a x).
{ intros x A.
destruct(YAd a ev rec hp x(YfC a ev rec Act)Fe Hp A)as[Hlow|X].
{ destruct(YLi a ev rec hp x(YfC a ev rec Act)Fe Hp A Hlow)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2). }
pose proof(YVg a ev rec base(w2n cap)hp(YfC a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfM9 ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YT7 ->Ymy(w2n ev+i)8 x).
{ intros i I;unfold Ymy;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(High x Cls Hd Sa(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out(conj Sx(conj(Ba x Bm)eq_refl))).
}
split;[exact Keep|].
split.
2:{ split;[exact Obs|].
refine(Yi2F a out ev rec tail root stack PropertyOfSegment Chain N Tl Old(proj1 Wo)Obs(Yi2B a out ev rec(proj1 Chain) (proj1(proj1 Wo))Fe Act(fun x A _=>Keep x A))_).
intros b0 len0 Alloc.
refine(YgRk a out ev rec Fe Act(fun a A _=>Keep a A)b0 len0 Alloc).
}
split;[exact Wo|split;[|exact(conj Plo L88o)]].
apply(YV8 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite Heap;exact(conj H Bd).
- exact Keep.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
Qed.
Theorem Yi3b input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l(byte:word 8)bs tx msg fence first owns PropertyOfSegment:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->(((Ylf byte \/w2n byte=64) \/w2n byte=92) \/Ynd a(w2n byte)) ->w2n YG<=w2n bs ->Yad a ev ->YZ a ->eval a Yar=Some(ValWord(w2w byte)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YaC a ev rec tail ->Y7 a bs tx msg fence first owns ->evaluate(Yz,a)=(None,out) ->YtB a msg ->Yi2E a PropertyOfSegment ->xinv ev rec tail l out/\ Yeu a out ev rec/\ Yi2E out PropertyOfSegment.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N Live Chain Rt Call FloorAtInput Old.
exact(proj2(Yi3a input ctxt s0 k a out root stack ev rec tail l byte bs tx msg fence first owns PropertyOfSegment D Site Cases Front(fun _=>Buf)Arena Fetch M N Live Chain Rt Call FloorAtInput Old)).
Qed.
End QcLS.
Module QcLT.
Import Qm4.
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
Import QbFw Qlu QfY Qaw QeY Qb1 Qan QaF Qap QbD Qah Qmq QQ Qb4 QJ QaR Qdu QN QG Qae Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yi3c input ctxt s0 k a out ev rec(op:word 8)bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a -> (Ye6 a op \/Ynd a(w2n op)) ->w2n YG<=w2n bs ->Yad a ev ->YZ a ->eval a Yar=Some(ValWord(w2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Y7 a bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->evaluate(Yz,a)=(None,out) ->Yfz a out bs tx msg fence first.
Proof.
intros D start Site Cases Front Buf Arena Fetch M Fe Gap X Rt Prefix Run.
pose proof Rt as(hp&os&fs&ws&Hp&_&Max&_).
pose proof(YcS a ev rec X)as Low.
assert(Effect:(forall key,List.In key Ynv ->FLOOKUP(globals out)key=FLOOKUP(globals a)key) /\ forall p,w2n bs<=w2n p ->w2n p+8<=w2n hp ->memory out p=memory a p).
{ destruct Cases as[Price|Mem].
- destruct(YH0 a out ev rec hp op Price Fetch M Fe Low Gap(proj1 X)Hp Max Run)as(_&Keys&Write).
split;[intros key I;apply Keys;apply in_or_app;now left|intros p _ End;exact(Write p End)].
- assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YgEV input ctxt s0 k a out(w2n op)ev rec hp D Site Mem(YVU start a Ms(Yaa guestAst _ s0 D)Site)M Arena X Buf Fetch Fe Low Gap Hp Max Run)as(_&Keys&Write).
split;[exact Keys|intros p L End;exact(Write p(N.le_trans _ _ _ Front L)End)]. }
destruct Effect as(Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
intros extra T;exists extra;split;[|auto].
refine(YfZx a out bs tx msg fence first extra owns(w2n bs)T Rt Prefix(N.le_refl _)_ _ _ Dom Be _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros h H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;exact Keep.
Qed.
Import Qf3 QbJ Qbu QcKu Qk4 QcLS QIa QdM.
Lemma Yi3d input ctxt s0 k a out root stack ev rec tail l(op:word 8)bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a -> ((Ylf op \/w2n op=64 \/w2n op=92) \/Ye6 a op \/Ynd a(w2n op)) ->w2n YG<=w2n bs ->Yad a ev ->YZ a ->eval a Yar=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YaC a ev rec tail ->Y7 a bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->evaluate(Yz,a)=(None,out) ->YtB a msg ->Ytn a bs tx msg fence first ->Yu7 a -> ((Ylf op \/w2n op=64 \/w2n op=92) ->Yfz a out bs tx msg fence first) ->Ytn out bs tx msg fence first.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N X C Rt Prefix Run Old Own Order Read.
refine(Yi2L a out bs tx msg fence first Own _ _).
- destruct Cases as[Ar|Other];[exact(Read Ar)|].
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
exact(Yi3c input ctxt s0 k a out ev rec op bs tx msg fence first owns D Site Other Front Buf Arena Fetch M Fe Gap(proj1 X)Rt Prefix Run).
- intros Q Prev.
destruct Cases as[Ar|[Price|Mem]].
+refine(proj1(proj2(proj2(Yi3b input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first owns Q D Site _ Front Buf Arena Fetch M N X C Rt Run Old(conj Prev Order)))));tauto.
+pose proof Rt as(hp&os&fs&ws&Hp&_&Max&_).
exact(proj1(proj2(proj2(Yi2J input ctxt s0 k a out root stack ev rec tail op hp l Q D Site Price Fetch M N X Hp Max C Run(conj Prev Order))))).
+exact(proj1(proj2(proj2(Yi3b input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first owns Q D Site(or_intror Mem)Front Buf Arena Fetch M N X C Rt Run Old(conj Prev Order))))).
Qed.
End QcLT.
Module Q5b.
Import QZ Qm4 QkJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qf3 QbZ Qgp Qj5 Qhh QdM Qmj QaF Qaa Qcm FrameIterationWork Qa3 QbS Qam QbJ QaG Qbp QaP QaH Qbu Qhb QCW Qay QbEN Qb4 QJ Qab QgQ QcKu QIa QN QG Qao Qa2 QDP.
Import QcE QfY.
Import QeJ BBCopy Qku.
Import Qk4 Qlu.
Import BBPc QkJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi3e(s t:S)Q:Yj t=Yj s ->YPU s Q ->YPU t Q.
Proof.
intros Frame Old ev rec tail(E&R&Ch)p r I b len Item.
rewrite(f_equal(@globals 64 _)Frame:globals t=globals s)in E,R.
pose proof(Yhj t s ev rec _(eq_sym(f_equal(@memory 64 _)Frame))Ch)as Chain.
apply(Old ev rec tail(conj E(conj R Chain))p r I b len).
change(YcF(Yj s)p b len);rewrite<-Frame;exact Item.
Qed.
Lemma YzZ(s t:S)msg:Yj t=Yj s ->YtB s msg ->YtB t msg.
Proof. exact(Yi3e s t(Yi2C msg)). Qed.
Lemma YDa(s t:S)bs tx msg fence first:Yj t=Yj s ->Ytn s bs tx msg fence first ->Ytn t bs tx msg fence first.
Proof.
intros Same(owns&R&All);exists owns.
exact(conj(Ya0 s t bs tx msg fence first Same owns R) (Yi3e s t owns Same All)).
Qed.
Definition Yi3f(start:S)bs tx msg fence first(Live:S->Prop):=forall x a u(op:word 8),Live x ->(Ylf op \/w2n op=64 \/w2n op=92) ->Yj a=Yj x ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->Yfz a u bs tx msg fence first.
Theorem Yi3g {F}(start s t:state 64 F)ev rec tail l:Yv2 start s ->YaC s ev rec tail ->clock t<=clock s ->Yeu s t ev rec ->xinv ev rec tail l t ->Yv2 start t.
Proof.
intros(B&X)Cs Time Obs Xt.
pose proof B as(ev0&rec0&tail0&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof Cs as(E&R&C).
destruct(proj1 Live)as(V&Cur&_);unfold YF in V;rewrite E in V;injection V as<-;rewrite R in Cur;injection Cur as<-.
pose proof(YmQ s ev rec _ Spill _ C)as Eq;injection Eq as ->.
destruct(X ev rec tail Cs)as(_&Pk).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a)by(intros a A;apply Obs;split;[right;exact A|intro Ea;subst a;rewrite R32 in A;lia]).
destruct(YZa start s t root stack ev rec tail Nest Spill Launch Time Obs)as(Sp&La).
assert(Bt:parked_banks(memory t)tail=true)by(rewrite(YfEb s t root stack ev rec tail Nest High);exact Banks).
destruct(X ev rec tail Cs)as((l0&Xs) &_).
pose proof Xs as(_&(_&Tl&_) &_).
pose proof(YfRb s t root stack ev rec tail Nest Tl Pk High)as Pt.
pose proof Xt as(St&_).
pose proof(proj1 St)as(Et&Crt&_).
assert(Ct':YaC t ev rec tail)by exact(conj Et(conj Crt Sp)).
split.
- exists ev,rec,tail,root,stack;split;[exact St|split;[exact Nest|split;[exact Sp|split;[exact La|exact Bt]]]].
- intros ev' rec' tail'(E' &R' &C').
unfold YF in Et;rewrite Et in E';injection E' as<-;rewrite Crt in R';injection R' as<-.
pose proof(YmQ t ev rec _ Sp _ C')as Eq2;injection Eq2 as<-.
exact(conj(ex_intro _ l Xt)Pt).
Qed.
Definition packet_live {F}(Live:state 64 F->Prop) (start:state 64 F)bs tx msg fence first x:=Live x/\Yv2 start x/\YtB x msg/\Ytn x bs tx msg fence first/\Yu7 x.
Lemma Yi3h {F}(Live:state 64 F->Prop)start bs tx msg fence first head x:live_history(packet_live Live start bs tx msg fence first)head x ->live_history Live head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- exact(history_next _ _ a b IH Past On Run(proj1 La) (fun On'=>proj1(Lb On'))).
Qed.
Definition Yi3i {F}(head:state 64 F)lower(Live:state 64 F->Prop):=forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->live_history Live head x ->forall a(op:word 8),Yj a=Yj x ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->List.In(w2n op)YgBV ->YeD a/\forall ev,YF a ev ->YMF(memory a)ev=true.
Lemma Yi3j {F}(a:state 64 F)(op:word 8): ~(((Ylf op \/w2n op=64) \/w2n op=92) \/Ynd a(w2n op)) -> ~Ye6 a op -> (List.In(w2n op)YgBV ->YeD a/\forall ev,YF a ev ->YMF(memory a)ev=true) ->List.In(w2n op)Yf2.
Proof.
intros Ex P Ranges.
assert(N:~Ylf op)by(intro Ar;apply Ex;left;left;now left).
assert(B:w2n op<>64)by(intro H;apply Ex;left;left;now right).
assert(T:w2n op<>92)by(intro H;apply Ex;left;now right).
assert(No:~Ynd a(w2n op))by(intro H;apply Ex;now right).
destruct(YgBh a op N B T P)as[Yes|[R|[LoadOp|[K|[Ret|Rev]]]]];[exact Yes| | | | |];exfalso;apply No.
- destruct(Ranges R)as(C&St).
assert(Which:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ unfold YgBV in R;cbn[List.In]in R;intuition congruence. }
destruct Which as[Copy|Store];[right;left;auto|right;right;right;right;auto].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev.
Qed.
Definition Yi3k {F}(start head:state 64 F)lower bs tx msg fence first(Live Aux:state 64 F->Prop):=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->live_history Live head x ->Live y ->lower<=clock y ->source_work YA YR(dec_clock x)=Some j ->Aux x ->Yb4 start x ->Yv2 start x ->YtB x msg ->Ytn x bs tx msg fence first ->Yu7 x -> (YbS(dec_clock x)y j ->Yl y msg 32=Yl x msg 32/\Yv2 start y/\YtB y msg/\Ytn y bs tx msg fence first/\Yu7 y) /\ (forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->~(((Ylf op \/w2n op=64) \/w2n op=92) \/Ynd a(w2n op)) ->evaluate(Yz,a)=(None,u) ->Yj y=Yj u ->reached driver head Yz a ->lower<=clock u -> ~YbS(dec_clock x)y j ->y=Yku(dec_clock x)u pc -> ~Ye6 a op ->List.In(w2n op)Yf2 ->Yv2 start y/\YtB y msg/\Ytn y bs tx msg fence first/\Yu7 y).
End Q5b.
Module QcLU.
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
Import QiD QbZU QbYg QbYj QbZR Qbvr Qbvt Qbvu Qbsa QAC Qbvz Qbvx Qba5 QbYU QbZQ QblR Qbw2 Qbw3 QbYi Qp2 QbiV QbiX Qdl QD8 QI8 Qbia Qh0 Qci QZ QT Qa4 Qkq Qan QaF Qaa QfB QaG QbD Qah Qce QaV QtB QaM QQ Qba Qbu Qac Qai Qaq QJ QaU Qab Qbv Qmi QY QN Qau Qc5 SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yi3l input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ykl s bs tx msg fence first ev -> (forall h mid,reached main start opcode h ->Yj h=Yj s ->caller_path emit_mark YgSm mid opcode h ->forall b len,YeY s ev b len ->forall p,YD b len p ->memory mid p=memory s p) ->forall h site args x,reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "htab_set")args ->YgZ x/\YgQO s x ev tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
intros h site args x Hit Eq At Here.
destruct(YaK _ _ _(proj1 B))as((Fr&_) &_).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(YgSs h x site args(fun u=>YgZ u/\YgQO s u ev tx msg)Mh _ _ _ At Here).
- intros u v Data Dom Be(Range&Pre).
split;[apply(Yb2f u v);[now rewrite(f_equal snd Data:globals v=globals u)|exact Range]|].
exact(YgQP s u v ev tx msg Data Dom Be Pre).
- intros mid Path.
pose proof(YKM input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
split.
{ destruct(proj1(proj1(Prefix _(or_introl(or_introl eq_refl)))))as(top&_&_&_&Hp&Al&Max&BT' &TF' &FM' &MF' &FH' &_).
exists top;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|exact(conj Max Al)]]. }
split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YgQX s ev rec l hp tab p Packet Fr Ptr Slot Pub Cell)as[Watch|(base' &len&Seg&Word)].
+exact(proj2(proj2(Prefix p Watch))).
+exact(HeapKeep h mid Hit Eq Path base' len Seg p Word).
- intros q u argv body ls rt z v Trail Name En Call(_&Pre).
pose proof(YKM input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h u q argv Trail Name))as Prefix.
pose proof(YGY s u ev l Slot(fun p Watch=>proj2(proj2(Prefix p(or_introl Watch)))))as Header.
pose proof(YgPu s ev rec bs tx msg fence first hp Fr Packet Log Ptr Hi Msg Tx)as Seed.
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
exact(YgQQ input ctxt initial k s h u z hp ev rec bs pl rows n bo arr tx log builder msg fence first q argv body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Ptr Msg Tx Packet Seed Header(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor) (proj1(Prefix _(or_introl(or_introl eq_refl))))Trail Name En Call Pre).
Qed.
Theorem Yi3m input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ykl s bs tx msg fence first ev ->forall h t r,reached main start opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Yad h ev ->Yad t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f YOK ->lreach opcode h site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(Yh7E input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YKM input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgTu input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yi3l input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y15 input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgSv s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
assert(GL:call_global_check(strlit "frame_mem_ptr")(preserves_key(strlit "frame_mem_ptr")22)opcode=true)by(vm_compute;reflexivity).
pose proof(YbU _ _(YbM(strlit "frame_mem_ptr")22)_ GL h t r(proj1(path_mapped _ _ _ _ M Hit))Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Cells:forall off,List.In off[24;32;40] ->Yl t ev off=Yl h ev off).
{ intros off I.
assert(Small:off<=40)by(cbn in I;intuition lia).
assert(Off:w2n(ev+n2w off)%w=w2n ev+off)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
refine(Ygoe h t ev r lower(ev+n2w off)%w(path_mapped _ _ _ _ M Hit)Eh Fr _ ltac:(lia)_ Run Flow Bound).
- intros i J E;apply(f_equal w2n)in E;cbn in I,J;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L(ev+n2w off)%w ltac:(lia)). }
unfold Yad,load_table;unfold Yl in Cells.
rewrite Keep,(Cells 24 ltac:(cbn;auto)),(Cells 32 ltac:(cbn;auto)),(Cells 40 ltac:(cbn;auto));auto.
Qed.
Theorem Yi3n input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ykl s bs tx msg fence first ev ->Yad s ev -> (forall h site args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->rj_inv s ev rec tail l bs tx msg fence first x ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->rj_inv s ev rec tail l bs tx msg fence first z) ->forall t,evaluate(Yz,s)=(None,t) ->rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf Emit t Call.
pose proof(proj1 B)as N.
refine(YhE0 main start s t root stack ev rec tail l bs tx msg fence first Site Fetch(path_mapped _ _ _ _ M Site)N _ Call).
intros h y r Hit Eq Run Flow.
pose proof(YaP _ _ _ _ Hit)as Tick;rewrite Run in Tick;cbn[snd]in Tick.
assert(Low:lower<=clock y)by exact(N.le_trans _ _ _ Time Tick).
split.
2:{ refine(Yi3m input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log h y r Hit Eq Run Flow Low _).
change(Yad(Yj h)ev);rewrite Eq;exact Buf. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(J:rj_inv s ev rec tail l bs tx msg fence first y).
{ refine(YhE1 h y s root stack ev rec tail l bs tx msg fence first r lower Mh N _(Ykm s h s root stack ev rec tail l bs tx msg fence first N Eq(proj1(proj2 B)))Run Flow Low).
intros site f args x body ls rt v z Name At Here Ix En Body Bound.
pose proof(YhEB input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal h site f args x body ls rt v z Hit Eq)as Q.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
1-4:exact(Q ltac:(cbn[Qbvx.YhE8 map In];auto)At Here En Body Bound Ix).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Ix En Body Bound).
- assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 B)))))).
exact(YhDy s h x z root stack ev rec tail l bs tx msg fence first site args body ls rt v Mh Eh N Ix At Here En Body). }
destruct J as(X&C&Obs);split;[exact X|split;[exact C|]].
intros addr H;rewrite(Obs addr H);symmetry;exact(f_equal(fun x=>memory x addr)Eq).
Qed.
Theorem Yi3o input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ykl s bs tx msg fence first ev ->Yad s ev ->YXn s ev tail ->forall t,evaluate(Yz,s)=(None,t) ->rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf Apart t Call.
pose proof(proj1 B)as N.
refine(Yi3n input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf _ t Call).
intros h site args x body ls rt v z Hit Eq At Here J En Run Bound.
pose proof(Ygte input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Rel.
pose proof(YgoR input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal At Here)as Prefix.
pose proof(proj1(proj1(proj2 B)))as X.
pose proof(YGY s x ev l(proj2(proj2(proj2 X))) (fun p W=>proj2(Prefix p W)))as Header.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Into.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Hit)(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ _ _ _ D)).
exact(YhEE input ctxt initial k y z s root stack ev rec tail l bs tx msg fence first v D Map(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))N(Ykm x y s root stack ev rec tail l bs tx msg fence first N eq_refl J) (YhEF s y root stack ev rec tail l bs tx msg fence first N(proj1(proj2 X)) (Ykm x y s root stack ev rec tail l bs tx msg fence first N eq_refl J)Log Apart(YrE s x y _ _ _ _ _ Rel(Ywr x y _ _ _ _ _ eq_refl))Header)Run).
Qed.
End QcLU.
Module Qgv.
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
Import QiD Qp2 Qdl QI8 QT QaF QbD Qah QaM QQ Qbu Qac Qai QJ Qab QN Qc5 SiteTracker QG.
Import SourceSemantics.
Import QcLU Qzs QbFM Qj7 Qah QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Yt9(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=exists root stack tail l bs pl rows n bo arr tx log builder msg fence first a b,Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s/\ YcA bs tx msg fence first s ev/\ Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ Ykl s bs tx msg fence first ev/\YXn s ev tail.
Theorem Yi3p input ctxt s0 k s t ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->Yt9 s ev rec ->Yad s ev ->qbb s ev rec t.
Proof.
intros D start U P Site Fetch Run Time(root&stack&tail&l&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&B0&Loc&Init&Journal&Log&Apart)Pb.
pose proof(proj1 Init)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQH input ctxt s0 k s D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
destruct(Yi3o input ctxt s0 k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms(reached_root _ _)Fetch B0 Loc Order Floor Cut Init Journal Log Pb Apart t Run)as(((X&_) &_&Obs) &Bt).
exact(conj(conj X Obs)Bt).
Qed.
End Qgv.
Module QcLV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QbSU QJ QN QCO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import ReachKey Q1c Qab Qap.
End QcLV.
Module QcLW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf QIP Qas QT QU Q0X Q6n Qbg Qap Qbs QQ Q34 Q8t QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qbj QbdS.
Lemma Yi3q(g x:S)val ev:mapped g ->YdFX g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val -> (forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key) ->reached YW0 g delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros M Priced Dl Project At.
destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold YW0 in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>cbn[eval]in Eq;rewrite Dl in Eq;destruct Priced as[(other& ->)|(key&fee&R&Rel)]; [injection Eq as<-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as<-]end.
- change(reached panLang.Skip g delegated_warm x)in Tail.
destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(? & ? &Impossible&_)];[discriminate Bad|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g delegated_warm x)in Tail.
destruct(charge_site g x delegated_warm M Tail eq_refl)as(_&Run).
destruct(Ydh g x None _ _ Run)as(b&ls&sh&ret&u&_&_&_&Loc).
exists key;unfold Ya;rewrite Loc;exact Word.
Qed.
Lemma Yi3r op(mid x:S)val ev: (op=244 \/op=250) ->mapped mid ->YdFX mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(YdFf op))mid delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Placed Dl At.
destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(q&u&E&R)];[discriminate Bad|].
inversion E;subst.
- refine(Yi3q g x val ev M(YZb mid g ev val eq_refl Placed)Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as<- end;apply YaS.
- match goal with Run:evaluate(YW0,g)=(None,u)|-_=>pose proof(YI _ _ _ _ Run(M:mapped g))as Mu end.
destruct(Ygb3 _ _ _ _(proj1(proj2(Ygb4 op Op)))Mu R eq_refl)as(Bad&_).
destruct Op as[->| ->];discriminate Bad.
Qed.
End QcLW.
Module QcLX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qaz QT QN QQ Qap QaJ Qwg QwL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import Qj7 QbOQ QFc Qa4 Qajk Qkc QmR QBG.
Local Abbreviation gc:=(Yh guestFn_get_code).
Lemma Yi3s {F}(x z:state 64 F)r:panSem.code x=Yi ->evaluate(gc,x)=(r,z) ->forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run k I;cbn[frame_keys map List.In]in I.
repeat destruct I as[<-|I];try match goal with|- FLOOKUP _ ?k=_=>exact(YbU k _(YbM k 16)(gc)ltac:(vm_compute;reflexivity)x z r C Run)end.
all:contradiction.
Qed.
Theorem Yi3t {F}(s t o:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first:let buf:=YE bs in Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(gc,s)=(Some(panSem.Return ret),t) ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros buf RM Lo Hi M B Run Fe Gap(Banks&Buffer).
destruct(Yft s ev rec(proj1 Banks))as(sp&_&L&H).
refine(YDV o s t ev rec Fe Gap(Yi3s s t _(proj1 M)Run)_ Banks Buffer).
intros a A;apply(YdcM s t bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi M B Run).
change(scratchStart<=w2n a);lia.
Qed.
Lemma Yi3u:YrL gc.
Proof. unfold YrL,YbLi;intros k I;cbn[YKZ map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yi3v:complete_pairs gc=true.
Proof. vm_compute;reflexivity. Qed.
End QcLX.
Module QrE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QN QQ Qap.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Import QG Qai Qan Qba QU Qf8 Qah Qac QY QJ QiD Qab QbF QbYl Qak QbIP Qic QDV.
Import QbYs Q4V Qajc Qaj.
Lemma Yfg {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yj y=Yj x ->Yd5 x bs pl rows n bo arr tx log builder msg fence first ->Yd5 y bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E H;exact(YiX x y _ _ _ _ _ _ _ _ _ _ _ _ H(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
Qed.
Theorem Yi3w input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yd5 ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Yd5 ef bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Time Sponge Ready Order Addr Target Run.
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
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yfg ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as(Rm&Cache&Idx).
pose proof(Y7I input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge Rm Cache Idx Order eq_refl(YC6 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as ReadyZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(Yfg z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yfg last1 ef _ _ _ _ _ _ _ _ _ _ _ _ Ft1).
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
pose proof(Yfg u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as(RM2&C2&I2).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
destruct(YdaU en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as(Rz&Cz).
pose proof(YdcA en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 I2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Iz.
apply(Yfg last2 last1 _ _ _ _ _ _ _ _ _ _ _ _ Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
apply(Yfg u2 last2 _ _ _ _ _ _ _ _ _ _ _ _(Ykz _ _ _ _ Tail2)).
exact(Yfg z2 u2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Rz(conj Cz Iz))).
Qed.
End QrE.
Module QYc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QN QQ Qap QaJ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import Qj7 Qajk Qkc.
Import SourceSemantics.
Import QcLX Qs4 Qsl QG Qai Qan Qec Qba QU Qf8 Qah Qac QY QJ QiD Qab QgY Qjr QbF QbYl Qak QbIP Qic QDV.
Import QZ Qaa.
Theorem Yi3x input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->qbb o ev rec ef/\Yl ef ev 112=Yl ex ev 112.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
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
pose proof(Yho o ex en ev rec eq_refl Ix)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:Yb0 en bs tx)by exact(Yek ex en _ _ eq_refl Idx).
assert(Key:Yet en bs tx target)by(exact(YC6 ex en _ _ _ Target eq_refl eq_refl eq_refl)).
destruct(Ygo en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YfyM input ctxt s0 k en z o ev rec v1 sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Fe Gap RMen target Kp Kaddr Spen SpLo SpRec Ien)as Iz.
pose proof(proj1(YgQg input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen))as RMz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(Yho o z u1 ev rec eq_refl Iz)as I1.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
pose proof Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(High:w2n(ev+n2w 112)%w=w2n ev+112)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ptr:Yl z ev 112=Yl ex ev 112).
{ exact(Y7G input ctxt s0 k en z v1(ev+n2w 112)%w sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)RMen target Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia)). }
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
pose proof(Yho o u1 en2 ev rec eq_refl I1)as Ien2.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Yi3t en2 z2 o ev rec v2 bs pl rows n bo arr tx log builder msg fence first RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 Fe Gap Ien2)as Iz2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
split.
2:{ unfold Yl;rewrite(f_equal memory Ft1:memory ef=memory last1),(f_equal memory Ft2:memory last1=memory last2), (f_equal memory(Ykz _ _ _ _ Tail2):memory last2=memory u2).
exact(eq_trans(YdcM en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2(ev+n2w 112)%w ltac:(change(w2n Yy)with scratchStart;lia))Ptr). }
apply(Yho o last1 ef ev rec Ft1).
apply(Yho o last2 last1 ev rec Ft2).
exact(Yho o u2 last2 ev rec(Ykz _ _ _ _ Tail2)(Yho o z2 u2 ev rec eq_refl Iz2)).
Qed.
Theorem Yi3y input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->qbb o ev rec ef.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
exact(proj1(Yi3x input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run)).
Qed.
End QYc.
Module QZp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QN QQ Qap QaJ Qar Qad Qwg QwL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QQX QbOQ QFc Qmx Qkc QmR QBG.
Import SourceSemantics.
Import Qs4 QG Qai Qan Qec Qba QU Qf8 Qah Qac QY QJ Qab QgY QbF QbYl QDV.
Import QYc QXi Qql Qby Qae QDc QoG QvE.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma Yi3z:YrL ec.
Proof. unfold YrL,YbLi;intros k I;cbn[YKZ map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yi40:complete_pairs ec=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi41 {F}:@YEX F YjG.
Proof.
apply(YBJ YpA(@Yip F)).
vm_compute;reflexivity.
Qed.
Lemma Yi42 {F}(x y o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->fresh_step x y ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros Fe Gap(hp&stop&HF&G&Hi) (Banks&Buffer&fp0&fp&sp& (Hp&Fp&Sp) &L&H&A&B&C&Al&Af&As0).
pose proof(table_heap_before _ _ _ _ HF)as Hb;unfold Yn in Hb;rewrite Hp in Hb;injection Hb as<-.
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k I;apply G;cbn[frame_keys map List.In]in I;repeat destruct I as[<-|I];try discriminate 1;contradiction. }
destruct(Yft x ev rec(proj1 Banks))as(ptr&_&Lo&Hr).
destruct(YDV o x y ev rec Fe Gap Keys(fun a Ha=>Hi a ltac:(lia))Banks Buffer)as(W&Buf).
split;[exact W|split;[exact Buf|]].
exists stop,fp,sp;split.
- split;[exact(table_heap_after _ _ _ _ HF)|];rewrite(G(strlit "frame_mem_ptr"))by discriminate 1;rewrite(G(strlit "scratch_ptr"))by discriminate 1;auto.
- pose proof(table_heap_span _ _ _ _ HF)as Span;change(w2n Yy)with scratchStart in Span.
unfold YbD;split;[lia|split;[lia|exact(conj A(conj B(conj C(conj(table_heap_aligned _ _ _ _ HF)(conj Af As0)))))]].
Qed.
Import QZ Qaa.
Theorem Yi43 input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(YjG)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(YjG,ex)=(Some(panSem.Return v),ef) ->rjbL o ev rec ef/\Yl ef ev 112=Yl ex ev 112.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
set(Q:=fun y:state 64 HostMemory.HostMemory=>rjbL o ev rec y/\Yl y ev 112=Yl ex ev 112).
refine(Y6b ex ef v Q Mx Run _(fun x X=>proj2(proj2(proj1 X)))_ _).
- intros x y E _ _(H&Slot);split;[exact(rjbL_data o x y ev rec E H)|].
unfold Yl;rewrite(f_equal(@fst _ _)E:memory y=memory x);exact Slot.
- intros x y Fresh(H&Slot);split;[exact(Yi42 x y o ev rec Fe Gap Fresh H)|].
destruct Fresh as(_&_&_&_&Hi).
rewrite<-Slot;unfold Yl;apply Hi.
pose proof Fe as(Base&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached YjG ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(QY.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(Yi3x input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge Fe Gap(YqP o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix)))) (Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (Yek ex en _ _ eq_refl Idx)Order eq_refl(YC6 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as((W&Buf) &Slot).
split;[|exact Slot].
exact(conj W(conj Buf(YgAD input ctxt s0 k lower en z ec _ D U P Re Yi3z Yi40 Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End QZp.
Module QJg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QN QQ Qap QaJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QQX.
Import SourceSemantics.
Import Qsl QG Qai Qan Qec Qba QU Qf8 Qah Qac QY QJ Qab QbF QbYl Qak.
Import QYc Qql Qby QDc QoG QaV.
Import QZp QbK QaF Qbl Qaq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Definition Yi44(en:S):=exists bs pl rows n bo arr tx log builder msg fence first target,w2n YG<=w2n bs/\Yaj bs tx/\ Yak en bs pl rows n bo arr tx log builder msg fence first/\ Yb0 en bs tx/\Ya en(strlit "addr")target/\Yet en bs tx target.
Import QZ.
Definition Yi45(o:S)ev rec(x:S):=rjbL o ev rec x/\Yl x ev 112=Yl o ev 112.
Lemma Yi46 input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi44(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL o ev rec z/\Yl z ev 112=Yl x ev 112.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(Ysk a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(QY.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Floor&Order&RM&Idx&Addr&Key).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+destruct(Yi3x input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body)as((Bz&Pz) &Slot).
split;[|exact Slot].
exact(conj Bz(conj Pz(YgAD input ctxt s0 k lower en z ec _ D U P Re Yi3z Yi40 Body Logic.I Lz(proj2(proj2 Ien))))).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yip(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+destruct(Yi43 input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body)as(Q&Slot).
exact(conj Q Slot).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi41 en z ex C Body).
Qed.
Lemma Yi47 input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi44(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(rjbL o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
exact(proj1(Yi46 input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)).
Qed.
End QJg.
Module QcLY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT QU QDc Qap Qf8 QDV QQ QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qac QY Qab QcLW QCO QbdS.
Import Qah Qad QrE Qai Qan Qba Qak5 QG QbF.
Import SourceSemantics.
Import extra.
Lemma Yi48 input ctxt s0 k s t lower addr ret bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YjG s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->w2n YG<=w2n bs ->let P:=fun u=>Yd5 u bs pl rows n bo arr tx log builder msg fence first in P s ->Yaj bs tx ->Ya s(strlit "addr")addr ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->evaluate(YjG,s)=(Some(panSem.Return ret),t) ->P t/\YddA t bs tx ret.
Proof.
intros D start Site U P Time Floor Ready Rs Order Arg High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(YddF s t bs pl rows n bo arr tx log builder msg fence first addr ret Ms Arg High Fit Run).
intros b ls rt val z Enter Call.
pose proof Enter as(vs&Args&Look&Tick);cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(u:=en)in*end.
assert(Reach:reached YjG s(Yh guestFn_ext_code_of)u).
{ change YjG with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdFM).
eapply reached_child;[constructor|eapply bound_run;exact Enter]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ Reach Run Call)as T.
exact(Yi3w input ctxt s0 k u z val lower bs pl rows n bo arr tx log builder msg fence first addr D(reached_trans _ _ _ _ _ _ Site Reach)U P ltac:(lia)Floor(YiX s u _ _ _ _ _ _ _ _ _ _ _ _ Rs eq_refl eq_refl eq_refl)Order eq_refl(or_introl(conj High Fit))Call).
Qed.
End QcLY.
Module QKi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf QIP Qas QT QU Q0X Qbg Qav Qap Qf8 Q8J Qbs QDV QQ Q34 Q8t Q8Y Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qab QcLW Qqq QCO QbdS.
Import Qan Qba QG QbF.
Import SourceSemantics.
Import extra.
Import QJg QcLY.
Definition YIq(en:S)bs pl rows n bo arr tx log builder msg fence first:=exists key,w2n YG<=w2n bs/\Yaj bs tx/\ Yd5 en bs pl rows n bo arr tx log builder msg fence first/\ Ya en(strlit "addr")key/\Yet en bs tx key.
Lemma Yi49 en bs pl rows n bo arr tx log builder msg fence first:YIq en bs pl rows n bo arr tx log builder msg fence first ->Yi44 en.
Proof.
intros(key&Low&Order& (R&_&I) &Rest).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key.
exact(conj Low(conj Order(conj R(conj I Rest)))).
Qed.
Lemma Yi4A(x:S)bs pl rows n bo arr tx log builder msg fence first name key p ls rt:mapped x ->w2n YG<=w2n bs ->Yaj bs tx ->Yd5 x bs pl rows n bo arr tx log builder msg fence first ->Ya x name key ->Yet x bs tx key ->QJ.entry_call x(strlit "ext_code_of")[Var Local name]p ls rt ->YIq(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Floor Order Ix Word Key(vs&Args&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists key;refine(conj Floor(conj Order(conj _(conj eq_refl _)))).
- lazymatch goal with|-Yd5 ?en _ _ _ _ _ _ _ _ _ _ _ _=>exact(YiX x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)end.
- lazymatch goal with|-Yet ?en _ _ _=>exact(YC6 x en _ _ _ Key eq_refl eq_refl eq_refl)end.
Qed.
Definition Yi4B(q:prog 64):=match q with panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "ext_code_of")|_=>false end.
Example ext_closed:forallb(YaD Yi4B Y6a)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example gate_no_ext:excludes_site Yi4B Y6a YW0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi4C op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt: (op=244 \/op=250) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->Ygs mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd5 mid bs pl rows n bo arr tx log builder msg fence first ->YdFX mid ev val ->YddA mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(YdFf op))mid site x ->YJ site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->YIq(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS. }
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaR _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YW0,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YI _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Ygb3 _ _ _ _(proj1(proj2(Ygb4 op Op)))Mu R Mark)as(-> & ->).
destruct(YddM g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl) (Ype mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (YiX mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) (YddB mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YZb mid g _ _ eq_refl Placed)Dl(Project 1)Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
rewrite(YddP op Op)in Here;destruct Here as(_& <-).
refine(Yi4A u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
End QKi.
Module QcLZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qap QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qab QcLW QCO QbdS.
Import QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY.
Import QKi.
End QcLZ.
Module QcLa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qav Qap QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qab QcLW QCO QbdS.
Import QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY.
Import QKi.
Import QcLZ QAu QlI QbSV.
Definition priced_arg op(args:list(exp 64)):=match args with|[Var Local name]=>bool_decide(name=YhS op) |_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(YhS op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Definition Yi4D op(q:prog 64):=match q with|panLang.Call _ f _=>bool_decide(f=strlit "calculate_delegation_cost") |panLang.DecCall _ _ f args _=>bool_decide(f=strlit "calculate_delegation_cost") &&negb(priced_arg op args) |_=>false end.
Example price_shapes op:(op=244 \/op=250) ->forallb(YaD(Yi4D op)outside_price)(functions guestAst)=true/\ excludes_site(Yi4D op)outside_price(Ydu(Yh(Ygd op)))=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
End QcLa.
Module Qpf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qap QeU QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT QjM Qab QcLW QCO QbdS.
Import Qan Qba QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY.
Import QKi.
Import QcLZ QbSV.
Definition priced_arg op(args:list(exp 64)):=match args with|[Var Local name]=>bool_decide(name=YhS op) |_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(YhS op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Import QcLa Qcf QbF.
Lemma YJb f:Ydz Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost".
Proof.
intros M A B;apply Ync in M;cbn[Yh4 map List.In]in M.
destruct M as[<-|[<-|[<-|[<-|[]]]]];auto;contradiction.
Qed.
Definition YfM(a:S)bs pl rows n bo arr tx log builder msg fence first:=w2n YG<=w2n bs/\Yaj bs tx/\Yff a bs pl rows n bo arr tx log builder msg fence first.
End Qpf.
Module QcLb.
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
Import QiD QI5 QbZU QbZp QbYV QbYU QbYi QbiW QbiV QbiX Qdl QI8 QZ QT Qan QaF QfB QaG QcLU QQ Qba Qbu Qac Qai QJ QY QN Qc5 SiteTracker QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yi4E input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ykl s bs tx msg fence first ev ->evaluate(Yz,s)=(None,t) ->Yl t msg 32=Yl s msg 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Res Run.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(proj1(YgoT input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal _ Run)).
intros h site f args x body ls rt v z Hit Eq Name At Here Hx Rx En Call Bound.
destruct(YaK _ _ _(proj1 B))as((Fr&_) &_).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Eh:YF h ev)by(unfold YF;rewrite G;exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YgPu s ev rec bs tx msg fence first hp Fr Packet Res Ptr Hi Msg Tx)as Seed.
pose proof(YgoR input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal At Here)as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s x ev l Slot(fun p Watch=>proj2(Prefix p Watch)))as Header.
destruct(proj1(Prefix _(or_introl eq_refl))hp Ptr)as(top&_&_&Words).
pose proof(YgPy s x ev tx msg hp rec Fr Packet Ptr Seed Header Words)as Live.
assert(Ph:Yn h hp)by(unfold Yn;rewrite G;exact Ptr).
destruct(YgTW input ctxt initial k h x z hp ev tx msg site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Ph Hi Msg Tx At Here Hx Live En Call)as(Post&Keep).
exact(conj Post(YhC s x z tx msg Rx Keep)).
- destruct(Yi3l input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Res(fun h' mid H E Path=>Y15 input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(_&Cov&Cells).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgSv s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr Msg Tx Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(Post&Keep&_).
exact(conj Post(YhC s x z tx msg Rx Keep)).
Qed.
End QcLb.
Module QcLc.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD Qb2 Qbi Qbv QaJ QaR Qat QaT Qae Q2z.
Open Scope N_scope.
Lemma Yi4F {F}(s:state 64 F)ev old msg left right:Ybi s ev old ->Ybi s ev msg ->List.Forall2(YaU s old)message_access_rows left ->List.Forall2(YaU s msg)message_access_rows right ->List.Forall2(YaU s msg)message_access_rows left.
Proof.
intros(A&B)(C&D)X Y.
assert(E:forall spec,List.In spec message_access_rows ->load_table(memory s)old(record_offset spec)=load_table(memory s)msg(record_offset spec)).
{ intros spec[<-|[<-|[]]];[exact(eq_trans(eq_sym A)C)|exact(eq_trans(eq_sym B)D)]. }
revert right Y E;induction X as[|spec item rest items H T IH];intros right Y E;[constructor|].
inversion Y as[|spec' other rest' others K U];subst.
destruct H as(P&Width&Stride).
pose proof(proj1 K)as V.
assert(Same:Yo item=Yo other).
{ rewrite<-(YeHr _ _ _ _ P),<-(YeHr _ _ _ _ V);exact(E spec(or_introl eq_refl)). }
constructor.
- split;[now rewrite Same|exact(conj Width Stride)].
- exact(IH _ U(fun a I=>E a(or_intror I))).
Qed.
Lemma Yi4G {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first old f low owns:Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev old ->Ybi s ev msg ->Y7 s bs tx old f low owns ->Y7 s bs tx msg fence first owns.
Proof.
intros(hp&_&_&warm&Ptr&_&_&_&Lower&Middle&Upper&End&_&_&_&_&W&_)Old New(h&os&fs&ws&H&A&Max&Fit&_&_&_&_&Bs&Ts&O&R&V&Rest).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
exists h,os,fs,ws.
refine(conj H(conj A(conj Max(conj Fit(conj Lower(conj Middle(conj Upper(conj End(conj Bs(conj Ts(conj O(conj R(conj _ Rest))))))))))))).
exact(Yi4F s ev old msg ws warm Old New V W).
Qed.
End QcLc.
Module QcLd.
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
Import Qdl Qb2 QZ QdM QaF Qah Qgv Qpf QQ Qbu Qac Qai QJ QcLb QcLc Qmi QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yi4H {F}(s:state 64 F)ev(msg:word 64):= (forall l data,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->w2n data<scratchStart ->w2n msg+176<=w2n data) /\ (forall b len,YeY s ev b len ->w2n msg+176<=w2n b).
Theorem Yi4I input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yt9 s ev rec ->Yi4H s ev msg ->Yl t msg 32=Yl s msg 32.
Proof.
intros D start U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal(root&stack&tail&l&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b& (Nest& (X& (owns&R&Own) &Obs) & (Startup&_&Access&Old) &_) &_& (R0&Reads&Fields&Linked) &_&Res&_) (LogFloor&PacketFloor).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yi4G s ev bs pl rows n bo arr tx log builder msg fence first old f low)as Change.
  destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Active:xinv ev rec[]l s).
{ destruct X as(Stack& (Packet&_) &Bank&Header).
refine(conj Stack(conj(conj Packet(conj _ _))(conj Bank Header))).
- intros p r Bad;inversion Bad.
- intros tab stride Htab Hstride Small p r base len Bad;inversion Bad. }
refine(Yi4E input ctxt s0 k Yz s s t rec[]ev rec[]l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P(path_mapped _ _ _ _ M Site) (reached_root _ _)Fetch _ Target Order Floor ltac:(rewrite Run;exact Time) (conj Tables(conj Reads(conj Fields Linked)))Journal _ Run).
- refine(conj(single_frame ev rec Fe Gap)(conj(conj Active(conj _ Obs))(conj(conj Startup(conj Tables(conj Access Links)))Handles))).
exists owns;split;[exact(Change owns Tables Old Links R)|].
intros p r In base len Rel.
destruct In as[Eq|Bad];[injection Eq as<- <-|inversion Bad].
exact(conj(proj1(Own ev rec(or_introl eq_refl)base len Rel))(PacketFloor base len Rel)).
- intros h data cap Slot Data Size Limit Low.
destruct(Res h data cap Slot Data Size Limit Low)as(_&other&Ro&Saved).
split;[exact(LogFloor h data Slot Data Low)|].
exists other;exact(conj(Change other Tables Old Links Ro)Saved).
Qed.
End QcLd.
Module QcLe.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBo Qbd QaW QG Qaf QJ QQ QT QN Qaz Qaw Qah QaJ Qc5 Qba QfK Qac QY Qab QbZZ Qbfe Qdl Qlh Qyf QDz QU QaF Qbz QeA Qag QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YM0 input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d body en ->Yak en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yaj bs tx/\FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) /\ w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)).
Proof.
intros D start Site Later R J.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof R as(h&old&fresh&warm&_&_&Limit&Positive&Tlo&Fence&Msg&Bound&B&T&_).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&Q&Visit&From).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
destruct(YyF input ctxt s0 k st _ en bs tx D Visit Path B T Positive)as(j&Low&High&Name).
destruct journal_globals_fixed as((Stable&JK) & (Fixed&CK)).
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
rewrite(proj2(Yaf _ _ JK _ _ _ _ Cs Stable Path)),Name in J;injection J as ->.
destruct(Yyj start st M(Qaw.Yaa _ _ _ D)Visit)as(buf&actual&stop& (_&_&Cap&_) &_).
destruct(Ykt input ctxt s0 k d _ en D Site Later)as(base&BG&K).
rewrite B in BG;injection BG as<-.
pose proof(Yk3 bs ltac:(lia)).
split;[split;lia|]. split;[exact K|]. split;[lia|]. split;[exact High|].
rewrite(proj2(Yaf _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.
Theorem Yi4J input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "addr")addr ->Ycp bs tx msg fence first en addr ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->Ybu t bs pl rows n bo arr tx log builder msg fence first/\ (forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(YM0 input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:Ynu tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
destruct(YgT2 en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as(New&Index&Floor&All&High&_).
exact(conj(conj New(conj Index(conj Floor All)))High).
- destruct(Yggt en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Created Run)as(New&Index&Floor&All&_&High&_).
exact(conj(conj New(conj Index(conj Floor All)))High).
Qed.
End QcLe.
Module QcLf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbZi QfZ QDl QT QcLe QaF QQ QJ QbMr QN Qau Qc5 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem Yi4K input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first ca ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_destroy_storage)en ->mapped en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->Yci en bs tx msg fence first ca ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->evaluate(Yh guestFn_destroy_storage,en)=(Some(panSem.Return ret),t) ->Ybu t bs pl rows n bo arr tx log builder msg fence first/\ Yci t bs tx msg fence first ca/\YKT en t bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory t a=memory en a) /\ (forall a,YD msg 176 a ->memory t a=memory en a).
Proof.
intros D start Site Path M(R&Ix&Order&Links)Key J Run.
destruct(YM0 input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first D Site Path R J)as(SK&K&Before&After&Cap).
pose proof(YgTM en t bs pl rows n bo arr tx log builder msg fence first ret M R Ix Order Links SK K Before After J Cap Run)as Step.
destruct(Y4e en t bs pl rows n bo arr tx log builder msg fence first ret M R Ix Order Links SK K Before After J Cap Run)as(T&I&F&A&High&Msg).
refine(conj(conj T(conj I(conj F A)))(conj _(conj Step(conj High Msg)))).
exact(Yca en t bs tx msg fence first ca(fun owns H=>proj1(proj2 Step owns H))Key).
Qed.
End QcLf.
Module QQH.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qjr QeO Qbt QaB QT QU QoG QaF Qap QP6 QbFZ QFc Qbl Qah QbOQ QQX Qj7 Qs4 Qql Qsl QQ QbF Qbc Q6t QO5 Qda Qac Qai Qaf Qaq QRS QJ QbK QgY Qab Qbj Qic Qnu QY QaJ QN Qkc Qu2 QsA QG QaT Qak Qaj9 Qaji.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YH4 {F} initial(s:state 64 F)tx key:=account_key_phase initial s tx key \/Yfp s tx 8 20 key.
Lemma readable_frame {F} phase(s t:state 64 F)tx key:Yj t=Yj s ->YH4 phase s tx key ->YH4 phase t tx key.
Proof.
intros E[A|B];[left;exact(account_key_phase_frame phase s t tx key E A)|right;exact(YoZ s t tx 8 20 key E B)].
Qed.
Theorem Yi4L {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R s ->YH4 phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->R t/\(phase=true ->YH4 false t tx key).
Proof.
intros R Tables[Old|Res]M K Run.
- destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key Tables Old M K Run)as(Rt&Next).
split;[exact Rt|intro E;left;exact(Next E)].
- destruct(Yg83 s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" 20 key(or_introl eq_refl)ltac:(cbn;lia)M Tables Res K Run)as(Rt&Next).
split;[exact Rt|intro E;right;exact Next].
Qed.
Theorem Yi4M input ctxt s0 k en result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account_optional)en ->Yak en bs pl rows n bo arr tx log builder msg fence first ->YH4 true en tx target ->Ya en(strlit "addr")target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->memory result addr=memory en addr.
Proof.
intros D start Visit R Phase Key Sp Cap Floor U P Run Low.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaG(Yep 8 "addr")(Yoe(Yh guestFn_get_account_optional))en result rv eq_refl Run)as(after&Mark&Tail).
pose proof(Yi4L true en after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra&Next).
pose proof(YdaS en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(YdcH en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")Yx7)by(unfold Yx7;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh en after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(AtTail:reached(Yh guestFn_get_account_optional)en(Yoe(Yh guestFn_get_account_optional))after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(YzX _ _ after result target rv AtTail(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycu after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yi4L false m z bs pl rows n bo arr tx log builder msg fence first target Rm(readable_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz&_).
pose proof(YdaS m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(YdcH m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yj m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ya7 _ _ _ _ _ _ _ _ Where Run0 Read)as Tl.
pose proof(YfYn input ctxt s0 k z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit Where)Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite<-H1;change(memory(Yj result)addr=memory(Yj after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
Theorem YKL input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->forall key,YH4 true s tx key ->Ya s(strlit "addr")key ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Sp Cap Floor U P Run Low.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Root)as Cs.
destruct(Yd8B input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite YxI in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"] (Seq(If YrW Yg7 panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-YxI;exact(reached_root _ _)).
destruct(YMU _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(Yed _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(readable_frame true s en tx key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(QY.reached_trans _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(Yi4M input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.
Theorem Yi4N input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yak en bs pl rows n bo arr tx log builder msg fence first ->forall key,YH4 true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)by(intros a A;exact(YKL input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yua en z _(proj1 Men)Run _(or_introl eq_refl)).
+exact(Yua en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+exact(Yua en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yua en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YK9 en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
exact(YDV o en z ev rec Fe Gap Gk High Bs Ps).
Qed.
Definition Yi4O(en:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first key,Yak en bs pl rows n bo arr tx log builder msg fence first/\YH4 true en tx key/\Ya en(strlit "addr")key.
  Lemma Yi4P input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->mapped start' ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args -> (forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls(dec_clock x)) /\lower<=clock z/\ Yi4O(set_locals ls(dec_clock x))) ->YcR root start'(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re&Low& (bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YqP o x _ ev rec eq_refl Ix).
destruct(Yft _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi4N input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma Yi4Q input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yi4O(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(rjbL o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(Ysk a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "get_account")args p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\Yi4O(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(Ysk a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' &Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' &_&Look' &_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(Yi4P input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
exact(conj Bz(conj Pz(YgAD input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)YgAB YgAC Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QQH.
Module QC0.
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
Import Parameters SourceSemantics.
Import extra.
Import Qjr QfZ QD8 QbZ QT QU Qan Qtt QbF Qai QJ Qaj QY QN Qc5 QG Qae QmG Qdl QQ0 QbfU QTg Qby Qab QQ QcLe Qvv QaF QeA QQH QbO QaD QbE QcF QajJ Qat Qa0 QaT QaL Qbi QcU QaJ QRI Qec.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yi4R input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot getter s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->Tables s ->Ya s(strlit "addr")ca ->Ycv bs ca ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
refine(YMw input ctxt initial k getter s s t ret Tables D Site(reached_root _ _)I _ _ _ _ Call).
- intros u w Frame L.
exact(Yd0 u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)L).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Indexes&Ord&Links)F.
exact(Yq1 u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F).
- intros en last rv At Fr Ad L Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
exact(Yfu1 input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca D(reached_trans _ _ _ _ _ _ Site At)U P ltac:(lia)L Floor(Ad ca Addr)Key Opt).
Qed.
Lemma Yi4S {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yb0 s bs tx ->w2n key+27<=w2n bs+80 ->Ydaz true s tx key.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Low.
unfold Yn in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold YbE;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaU s base)specs items ->List.In spec specs ->Yan s base(record_offset spec)(Yo q) ->YaT s hp q ->Yaw q=20 ->Ydal hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybv s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Yba s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
Qed.
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Theorem Yi4T input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycp bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Sp Floor Call Time.
assert(Phase:YH4 true s tx ca).
{ pose proof(proj1(proj2 I))as Reads.
destruct(YwL bs tx msg fence first s ca K Reads)as[[Low|High]|[Res _]].
- left;right;exact(Yi4S s bs pl rows n bo arr tx log builder msg fence first ca(proj1 I)Reads Low).
- left;left;exact(conj(proj1 Reads)High).
- right;exact Res. }
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z).
{ intros g z val At E Arg Get.
pose proof(Yd0 s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct K as[Sep|Created].
- exact(conj(Yi4R input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Sep Floor Get ltac:(lia))(or_introl Sep)).
- pose proof(Yca s g _ _ _ _ _ _(Ya0 s g _ _ _ _ _ E)Created)as Kg.
destruct(YZU input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Kg Floor Get ltac:(lia))as(New&Keep&_).
exact(conj New(or_intror(Yca g z _ _ _ _ _ _ Keep Kg))). }
unshelve epose proof(YggU s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz).
pose proof(Yq1 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yca z u _ _ _ _ _ _(fun X H=>proj1(Yv4 z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Yi4J input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v D Root Path New Ju A Ku Body)as(Final&High).
split;[exact(Yd0 last t _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx End)(f_equal memaddrs End)(f_equal be End)Final)|].
intros a H Fit.
rewrite(f_equal memory End:memory t=memory last),High by exact H.
rewrite(fresh_high _ _ _ _ Fresh a H),<-(f_equal memory E:memory g=memory s).
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
exact(YKL input ctxt initial k g z val a sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Visit) (proj1(Yd0 s g _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I))ca(readable_frame true s g tx ca E Phase)Arg ltac:(rewrite(f_equal globals E:globals g=globals s);exact Sp)Fit H U P Get ltac:(lia)).
Qed.
End QC0.
Module QcLg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QbLy QbMe QbN6 QQ Qbe Qab Qaf QJ QaJ QY QN.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation set_account:= (Yh guestFn_set_account).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Abbreviation journal_set:= (Yh guestFn_jset).
Local Abbreviation Yu9:= (Yh guestFn_sk_make).
Import SourceSemantics.
Import QbN8 Qsi QeA Qag Qa6 QbLn Qaw QG.
Local Opaque evaluate guestAst Yi.
Definition Yi4U {F}(en:state 64 F)(R:state 64 F->Prop)log:Prop:=FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\ (forall u,reached commit en journal_set u ->R u) /\ (forall u,reached commit en clear_storage u ->R u/\(forall z,reached clear_storage u table_set z ->R z) /\ (forall z,reached clear_storage u journal_del z ->R z)).
Example commit_journal_stable:keeps_key(strlit "journal")YdE commit=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi4V input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start commit en ->let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in Yi4U en R log ->YfuX en R bs log.
Proof.
intros D start M Visit R(J&Writes&Clear).
pose proof(YN _ _(proj1 M)_ _ Visit)as Ce.
assert(Binding:forall body u,(body=journal_set \/body=journal_del) ->reached commit en body u ->YfuT u log).
{ intros body u Kind At.
destruct(YfiS start u body M(Qaw.Yaa _ _ _ D)Kind(reached_trans _ _ _ _ _ _ Visit At))as(hp&buf&_&_&_&_&Cap).
split;[|exact Cap].
rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Ce commit_journal_stable At));exact J. }
split.
- intros u At;exact(conj(Writes u At)(Binding _ _(or_introl eq_refl)At)).
- intros u At;destruct(Clear u At)as(Ru&Setters&Deletes).
refine(conj Ru(conj Setters(conj _ _))).
+intros z Key.
destruct Ru as(h&old&fresh&warm&_&_&_&_&_&_&_&_&BG&_).
exact(YfqV input ctxt s0 k u bs D(reached_trans _ _ _ _ _ _ Visit At)BG _ z Key).
+intros z Del;exact(conj(Deletes z Del)(Binding _ _(or_intror eq_refl)(reached_trans _ _ _ _ _ _ At Del))).
Qed.
End QcLg.
Module QcLh.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbLn Qsi Qbd QaW Qag QG Qaf QJ QQ QT QN QY Qaz QaE QeA QaJ.
Open Scope N_scope.
Local Opaque evaluate.
Import QcLg QBo QfK QbN8 QbLy QPC Qac Qab.
Local Opaque Yi guestAst.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_set:= (Yh guestFn_jset).
Example write_after_init:YfA Yeg ProofBatch0087.Qsi.Y1B ProofBatch0087.Qsi.YfiR journal_set=false.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi4W input ctxt s0 k en body u bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start commit en -> (body=journal_set \/body=clear_storage) ->reached commit en body u ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yak u bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\w2n(YE bs)+64<=w2n tx.
Proof.
intros D start Root Kind Visit J(hp&old&fresh&warm&_&_&Limit&Positive&TF&FM&MF&End&B&T&_).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Bad:YfA Yeg ProofBatch0087.Qsi.Y1B ProofBatch0087.Qsi.YfiR body=false).
{ destruct Kind as[->| ->];[exact write_after_init|exact destroy_requires_initialization]. }
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _ C Good Bad(reached_trans _ _ _ _ _ _ Root Visit))as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YyF input ctxt s0 k st _ u bs tx D Init Path B T Positive)as(j&Low&High&Name).
destruct journal_globals_fixed as((Stable&JK) &_).
pose proof(Yaf _ _ JK _ _ _ _(YN _ _ C _ _ Init)Stable Path)as FromInit.
pose proof(Yaf _ _ JK _ _ _ _(YN _ _ C _ _ Root)commit_journal_stable Visit)as FromCommit.
rewrite<-(proj2 FromCommit),(proj2 FromInit),Name in J;injection J as<-.
pose proof(Yk3 bs ltac:(lia));lia.
Qed.
Theorem Yi4X input ctxt s0 k en t bs pl rows n bo arr tx log builder msg fence first ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start commit en ->Yi4U en(fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first)log ->scratchStart<=w2n a ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros D start M Visit L High Run.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
destruct(Yi4V input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first D M Visit L)as(Journal&Clear).
refine(Y3J en t(fun st=>memory st a=memory en a)ret Map Run _ _ _ eq_refl).
- intros u v Frame Old;exact(eq_trans(f_equal(fun z:state 64 HostMemory.HostMemory=>memory z a)Frame)Old).
- intros u v _ Same _ _ Old;rewrite(f_equal fst Same:memory v=memory u);exact Old.
- intros body u v val Kind At Eval Old;rewrite<-Old.
assert(Tables:Yak u bs pl rows n bo arr tx log builder msg fence first).
{ destruct Kind as[->| ->];[exact(proj1(Journal u At))|exact(proj1(Clear u At))]. }
destruct(Yi4W input ctxt s0 k en body u bs pl rows n bo arr tx log builder msg fence first D Visit Kind At(proj1 L)Tables)as(Before&After&Buffer).
destruct Kind as[->| ->].
+destruct(Journal u At)as(_&Log&Cap).
exact(Yfr5 en u v bs pl rows n bo arr tx log builder msg fence first val a Map Tables Before After Log Cap At Eval High).
+exact(YfuW u v bs pl rows n bo arr tx log builder msg fence first val a(path_mapped _ _ _ _ Map At)(Clear u At)Before After Buffer High Eval).
Qed.
End QcLh.
Module QcLi.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG Qlc Qci Qf7 Qav QJ Qmo QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QRz QT.
Definition Yi4Y(p:prog 64):=match p with|DecCall k One f[Var Local addr]_=>bool_decide(k=strlit "a") &&bool_decide(f=strlit "get_account") &&bool_decide(addr=strlit "addr") |_=>false end.
Example nonce_heap_checks:forallb(YaD Yi4Y Qlc.writer_family)(functions guestAst)=true/\ forallb(YaD Yi4Y Ykd)(functions guestAst)=true/\ excludes_site Yi4Y Ykd YgO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yi4Z {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_increment_nonce)s ->YgZ s.
Proof.
intros M Base Hit.
destruct nonce_heap_checks as(Writers&Init&First).
exact(YdbN start s Yi4Y(Yh guestFn_increment_nonce)M Base Writers Init eq_refl eq_refl First eq_refl Hit).
Qed.
End QcLi.
Module QcLj.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qbq QT Qa4 QLr Qc6 QQ Qij QD5 QN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Example is_account_alive_frame_globals:call_global_check(strlit "ev")(enabled(YHB(strlit "ev")))(Yh guestFn_is_account_alive)=true/\ call_global_check(strlit "cur_cont")(enabled(YHB(strlit "cur_cont")))(Yh guestFn_is_account_alive)=true/\ call_global_check(strlit "evm_empty")(enabled(YHB(strlit "evm_empty")))(Yh guestFn_is_account_alive)=true/\ call_global_check(strlit "frame_mem_ptr")(enabled(YHB(strlit "frame_mem_ptr")))(Yh guestFn_is_account_alive)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example get_account_optional_scratch_check:arena_check Ydca(Yh guestFn_get_account_optional)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi4a {F}(s t:state 64 F)sp v:mapped s ->Ym8 sp(globals s) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return v),t) ->Ym8 sp(globals t).
Proof.
intros M Sp Run.
pose proof(Yp4 YrI(@YtF(Ym8 sp)F) (@YE3(Ym8 sp)(YXT sp)F)YdcZ YdcX(YdcY sp))as Env.
exact(Yqo _(YXT sp)_ Env _ get_account_optional_scratch_check s t _ M Sp Run Logic.I).
Qed.
Theorem Yi4b {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yh guestFn_is_account_alive,s)=(r,t) ->forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Run k K;destruct is_account_alive_frame_globals as(G1&G2&G3&G4).
destruct K as[->|[->|[->| ->]]].
- exact(YbU _ _(@Yoh F _)_ G1 s t r C Run).
- exact(YbU _ _(@Yoh F _)_ G2 s t r C Run).
- exact(YbU _ _(@Yoh F _)_ G3 s t r C Run).
- exact(YbU _ _(@Yoh F _)_ G4 s t r C Run).
Qed.
End QcLj.
Module QcLk.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLj QmR Qbf QT QBG QwL QU QoG QaF Qap QbFZ QFc Qwg Qbl Qah QbOQ QQX Qj7 Qs4 Qql Qsl QQ QbF Qbc Qac Qai Qaq QJ QbK QY Q4V QaJ QN QbA9 Qkc QG Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem Yi4c input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yak en bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya7 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YTt en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi4a x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(YfYo input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yi4b en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+exact(Yi4b en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+exact(Yi4b en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yi4b en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
exact(YqP o last _ ev rec eq_refl(YDV o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma Yi4d:YrL(Yh guestFn_is_account_alive).
Proof. unfold YrL,YbLi;intros k I;cbn[YKZ map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yi4e:complete_pairs(Yh guestFn_is_account_alive)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi4f input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->mapped start' ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "is_account_alive")args -> (forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->reached QG.entry_call start(Yh guestFn_is_account_alive)(set_locals ls(dec_clock x)) /\lower<=clock z/\ ga_rt(set_locals ls(dec_clock x))) ->YcR root start'(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re&Low& (bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YqP o x _ ev rec eq_refl Ix).
destruct(Yft _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi4c input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma Yi4g input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "is_account_alive")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(rjbL o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(Ysk a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "is_account_alive")args p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->reached QG.entry_call start(Yh guestFn_is_account_alive)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\ga_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(Ysk a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' &Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' &_&Look' &_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(Yi4f input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
exact(conj Bz(conj Pz(YgAD input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)Yi4d Yi4e Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QcLk.
Module QcLl.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QT QoG Qap Qbl Qs4 QQ QbF Qac Qai Qaq QJ Qab QY QN Qkc QG QaT Qak.
Import QQH Qsl Qj7 QaF SiteTracker Qfz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YW1 root(h:S)f(Seed:S->Prop):=forall site args x p ls rt,YJ site f args ->lreach root h site x ->QJ.entry_call x f args p ls rt ->Seed(set_locals ls(dec_clock x)).
Lemma Yi4h input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args ->YW1(before_mark mark body)h(strlit "get_account")Yi4O ->Yhc(before_mark mark body)h(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Ysk a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YqP o x _ ev rec eq_refl Ix).
destruct(Yft _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi4N input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QcLl.
Module QAn.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import QT Qa4 QP6 QFc QQ Qf2 QcDp Qij Qaf QJ Qfv QD5 QN Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Example nonce_keys_check:List.forallb(fun k=>call_global_check k(enabled(YHB k))nonce_copy_tail)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Example nonce_evm_check:evm_free YeU nonce_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi4i {F}(s t:state 64 F)sp v:mapped s ->Ym8 sp(globals s) ->evaluate(nonce_body,s)=(Some(panSem.Return v),t) ->forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Sp Run k In.
assert(Shape:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail)by reflexivity.
rewrite Shape in Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 M)Fn Lookup)as ->.
rewrite(f_equal globals Frame:globals t=globals last).
pose proof nonce_keys_check as All;rewrite List.forallb_forall in All.
rewrite(YbU _ _(@Yoh F k)nonce_copy_tail(All k In)_ _ _(YN _ _(proj1 M)_ _ Post)Tail).
change(FLOOKUP(globals mid)k=FLOOKUP(globals s)k).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]].
all:try solve[apply(Yua(set_locals ls(dec_clock s))mid _(proj1 M)Get);auto 5].
change(Ym8 sp(globals s))in Sp.
unfold Ym8,scratch_key in Sp;rewrite Sp;exact(YK9(set_locals ls(dec_clock s))mid sp value M Sp Get).
Qed.
End QAn.
Module QcLm.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QC0 Qc5 Qdl QU Qan QcLh QcLg QcLi Qci QT QcLl QAn Qaw QaF Qap Qah QbOQ QhB Qj7 Qs4 Qsl QQ QbF Qf2 QcDp Qac QQH Qai Qaq QJ QgY Qab Qfz QY QaJ QN Qkc SiteTracker QG Qae Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Definition Yi4j(s:S):=forall en,reached nonce_body s(Yh guestFn_modify_state_commit)en ->exists bs pl rows n bo arr tx log builder msg fence first,Yi4U en(fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first)log.
Definition Yi4k(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr,Ybu s bs pl rows n bo arr tx log builder msg fence first/\ Ya s(strlit "addr")addr/\Ycp bs tx msg fence first s addr/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs.
Definition Yi4l(s:S):=Yi4j s \/Yi4k s.
Definition Yi4m(s:S):=(Yi4O s/\Yi4j s) \/Yi4k s.
Theorem Yi4n input ctxt s0 k(d s t o:S)ev rec ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d nonce_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->w2n rec+104<=w2n ev ->Yi4m s ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros D start Site Rd U P Run Low Fr Gap Seed I.
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Visit.
destruct Seed as[Seed|Indexed].
2:{ destruct Indexed as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&Tables&Addr&Key&J&Floor).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yft s ev rec(proj1(proj1 I)))as(sp&Sp&Bound&Cap).
destruct(Yi4T input ctxt s0 k d s t key lower bs pl rows n bo arr tx log builder msg fence first ret sp D Site Rd U P Ms Tables Addr Key J Sp Floor Run Low)as(_&High).
refine(YDV o s t ev rec Fr Gap(Yi4i s t sp ret Ms Sp Run)_(proj1 I)(proj2 I)).
intros a Hi;exact(High a ltac:(lia)ltac:(lia)). }
destruct Seed as((bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Phase&Addr) &Sites).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yaa _ _ _ D)as Base.
pose proof(Yi4Z start s Map Base Visit)as Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yft s ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
refine(YDV o s t ev rec Fr Gap(Yi4i s t sp ret Ms Sp Run)_(proj1 I)(proj2 I)).
set(H:=fun x:S=>forall a,w2n rec<=w2n a ->memory x a=memory s a).
refine(YhiW s t ret(fun x=>H x/\YgZ x)H Ms(conj(fun a _=>eq_refl)Init)_ _ _ _ _ _ Run).
- intros u v E A;change(H(Yj v) /\YgZ(Yj v));rewrite E;exact A.
- intros u v E A;change(H(Yj v));rewrite E;exact A.
- intros en last v At Frame Arg(Old&Heap)Get.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Get)as Time.
split.
+intros a Hi;rewrite<-(Old a Hi).
exact(YKL input ctxt s0 k en last v a sp lower bs pl rows n bo arr tx log builder msg fence first D Root(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Frame RM)key(readable_frame true s en tx key Frame Phase)(Arg key Addr)ltac:(rewrite(f_equal globals Frame:globals en=globals s);exact Sp)ltac:(lia)ltac:(lia)U P Get ltac:(lia)).
+exact(YxZ QG.entry_call start 0(proj1 Map)Base(Yxd start Map Base)(Yh guestFn_get_account,en)Root eq_refl _ _ Get Logic.I(N.le_0_l _)Heap).
- intros pre At(_&hp&Ptr&_&Hi&Al);exists hp;exact(conj Ptr(conj Al Hi)).
- intros pre updated hp next At(Old&h&Ptr&Lo&_) [Before After Al Span _ _ _ _ _]Keys Keep.
split.
+intros a Hi;rewrite(Keep a ltac:(lia));exact(Old a Hi).
+unfold Yn in Before;rewrite Ptr in Before;injection Before as<-.
exists next;split;[exact After|split;[exact(N.le_trans _ _ _ Lo(proj1 Span))|exact(conj(proj2 Span)Al)]].
- intros en last v At Arg(Old&_)Edit a Hi.
destruct(Sites en At)as(b&p&r&count&out&ar&tr&l&bu&m&f&fst&Layout).
rewrite<-(Old a Hi).
exact(Yi4X input ctxt s0 k en last b p r count out ar tr l bu m f fst v a D Map(reached_trans _ _ _ _ _ _ Visit At)Layout ltac:(lia)Edit).
Qed.
Lemma Yi4o input ctxt s0 k lower(a u h o:S)ev rec body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "increment_nonce")args ->YW1(body)h(strlit "increment_nonce")Yi4m ->Yhc(body)h(qbb o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd At)(YLW x site _ args p ls rt Here Enter))as Rp.
pose proof(Ya7 _ _ _ _ _ _ _ _ Rp DRun Body)as Bound.
assert(Low:lower<=clock z)by lia.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4n input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(YqP o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl).
Qed.
End QcLm.
Module QcLn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfZ Qbft Qma QZ QT QU QaZ Qaf QJ Qab QY QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yi4p(s:S)ca body(u v:S):Prop:=reached Yf5 s body u/\Ya u(strlit "addr")ca/\ exists ret,evaluate(body,u)=(Some(panSem.Return ret),v).
Definition Yi4q(s:S)ca z:Prop:=exists a b c d e f,Yj a=Yj s/\Yi4p s ca(Yh guestFn_destroy_storage)a b/\ Yj c=Yj b/\Yi4p s ca(Yh guestFn_mark_account_created)c d/\ Yj e=Yj d/\Yi4p s ca(Yh guestFn_increment_nonce)e f/\ Yj z=Yj f.
Theorem Yi4r(s z:S)m ca:code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->Yl s m 32=panSem.Word ca ->evaluate(Yf5,s)=(None,z) ->Yi4q s ca z.
Proof.
intros C M K Cell Prefix.
assert(Site:reached Yf5 s Yggj s).
{ eapply reached_child;[apply reached_root|].
unfold Yf5;cbn[Yh guestFn_start_child body].
lazymatch goal with|-child_run(If ?g ?a ?b)_ _ _=>exact(branch_run g a b s(n2w 1)ltac:(cbn[eval];rewrite K;reflexivity))end. }
rewrite evaluate_eqn in Prefix;cbn[Yf5 Yh guestFn_start_child body evaluate_body eval]in Prefix.
rewrite K in Prefix.
destruct(YghT s z m ca C M Cell Prefix)as(x&fin&At&Eq&Target&Writes&Out).
pose proof(reached_trans _ _ _ _ _ _ Site At)as W.
destruct(Ya5 _ _ _ _ Writes)as(y&Delete&More).
destruct(Ya5 _ _ _ _ More)as(w&Mark&Nonce).
pose proof(reached_child _ _ _ _ _ _ W(seq_right_run _ _ _ _ Delete))as Y.
pose proof(reached_child _ _ _ _ _ _ Y(seq_right_run _ _ _ _ Mark))as N.
destruct(YghU x y(strlit "destroy_storage")(strlit "addr")(Yh guestFn_destroy_storage)ca(YN _ _ C _ _ W)ltac:(vm_compute;reflexivity)Target Delete)as(a&b&v&P&A&Addr&Del&B&Ty).
destruct(YghU y w(strlit "mark_account_created")(strlit "addr")(Yh guestFn_mark_account_created)ca(YN _ _ C _ _ Y)ltac:(vm_compute;reflexivity)Ty Mark)as(c&d&v' &Q&D&Adr&Mk&E&Tw).
destruct(YghU w fin(strlit "increment_nonce")(strlit "addr")(Yh guestFn_increment_nonce)ca(YN _ _ C _ _ N)ltac:(vm_compute;reflexivity)Tw Nonce)as(e&f&v'' &R&F&Arg&Inc&G&_).
exists a,b,c,d,e,f.
refine(conj(eq_trans A Eq)(conj _(conj(eq_trans D B)(conj _(conj(eq_trans F E)(conj _(eq_trans Out G))))))).
- split;[eapply reached_trans;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply reached_trans;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- split;[exact(reached_trans _ _ _ _ _ _ N R)|split;[exact Arg|now exists v'']].
Qed.
End QcLn.
Module QcLo.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QB4 Qlt Qqz QZ QT Qli Qaw QaF Qaa Qap Qbl Qah Qj7 Qql QQ Qf2 Qax Qac Qai QgV Qaq QJ Qfz QY QN Qkc SiteTracker QG QdU Qos.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi4s input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "child_message")args ->Yhc(before_mark mark body)h(qbb o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Yg4 mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yxt _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdMo start a Yz lower site' x args Map(Qaw.Yaa _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YI3(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Order&_).
destruct(Yft x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YPx(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m& -> &Lo&Hi&Gm).
destruct(YTT(set_locals ls(dec_clock x))z fp sp gas bank(ValWord m)C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
split.
- refine(Yfxk x z o ev rec fp sp m Fe Gap Ga Fp Sp Lo ltac:(lia)Cap Gm _(proj1 Ix)).
intros addr A;apply Outside;unfold Yym;lia.
- apply(YjP x z ev);[| |exact(proj2 Ix)].
+change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+intros i I;unfold Yn8 in I;unfold Yl;apply Outside;unfold Yym;right.
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcLo.
Module QcLp.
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
Import SourceSemantics.
Import Base.
Import QbmG QZ QT QpT QU Qaa Qap QaK Qcf QV1 Qbo QbOP Qj7 Qs4 QQ QvE Qac Q3r Qaq QbK Qaj Qmx QCG QN Qak QaA Qa7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Definition qroom {F}(o:state 64 F)ev rec(x:state 64 F):=qbb o ev rec x/\Yjb x ev.
Lemma Yi4t {F}(o x z:state 64 F)ev rec:Yx z=Yx x ->qroom o ev rec x ->qroom o ev rec z.
Proof.
intros D(Ix&Fit);split;[exact(YqP o x z ev rec D Ix)|].
refine(Y3h x z ev Fit _);intros;unfold Yl;now rewrite(f_equal fst D:memory z=memory x).
Qed.
Lemma Yi4u {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "charge_state_gas")args ->YcR root start(qroom o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At(Ix&Fit)Enter Body Fl.
split;[exact(Yfy9 root start o ev rec site args M Fe Gap Here x p ls rt r z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx&_) &_).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(Yfxu(set_locals ls(dec_clock x))z ev _ YbOb r(proj1 Mx)Ev Fe(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
refine(Y3h x z ev Fit _).
intros i[-> | ->];apply Kp;right;right;[exists 16|exists 232];cbn;tauto.
Qed.
Lemma Yi4v {F}(x z o:state 64 F)ev rec r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->qroom o ev rec x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaX r ->qroom o ev rec z.
Proof.
intros Mx Fe Gap(Ix&Fit)Run Flow.
split;[exact(YfyA x z o ev rec r Mx Fe Gap Ix Run Flow)|].
destruct Ix as((Sx&Ox) &Bx).
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEX F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YBJ _(Yn9 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:QaA.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbP _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9C entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
refine(Y3h x(set_locals(locals x)u)ev Fit _).
intros i I;apply Keep;intros j J Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
Qed.
Lemma Yi4w {F}(x z o:state 64 F)ev rec a e r:YwN[64;72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->qroom o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaX r ->qroom o ev rec z.
Proof.
intros Sq Fe Gap(Ix&Fit)Run Flow.
split;[exact(YfyB x z o ev rec a e r Sq Fe Gap Ix Run Flow)|].
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
refine(Y3h x z ev Fit _).
intros j J;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));intro Eq.
apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in In;intuition lia.
Qed.
End QcLp.
Module Q8U.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcA Qji QT Qkq Q2L QcLl QcLo QAn QcLm QwB QaF Qap Qbl Qah QCw Qj7 Qs4 Qsl QQ Qf2 Qac Qai Qaq QJ Qfz QY QN SiteTracker QG QSe Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Yp8 YcK).
Definition YPf f:=YNK f||bool_decide(f=strlit "child_message").
Example tail_covered:create_checked YPf prefix=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi4x input ctxt s0 k lower(a u h o:S)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YcK h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "increment_nonce")args ->YW1 prefix h(strlit "increment_nonce")Yi4m ->Yhc prefix h(qbb o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Ysk a u h x z Yp8 YcK site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4n input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(YqP o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl).
Qed.
Import Qb1.
Definition tail_active(h:S):=exists ev rec,YaE h ev rec.
Definition tail_sites(o:S)ev rec(h:S):=YW1 prefix h(strlit "increment_nonce")Yi4m/\ forall w last ex,tail_active h ->reached YcK h YhP w ->qbb o ev rec w ->evaluate(YhP,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.
Lemma Yi4y input ctxt s0 k lower(a u h last o:S)ev rec ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YcK h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->tail_sites o ev rec h ->qbb o ev rec h ->evaluate(YcK,h)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap(Seed&Launch)I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
assert(W:YhyZ o ev rec prefix h YPf).
{ intros site f args Name Here;unfold YPf,YNK in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Yi4x input ctxt s0 k lower a u h o ev rec site args D U P Root Rd DRun Cut M Fe Gap Here Seed).
- exact(Yi4s input ctxt s0 k lower a u h o ev rec Yp8 YcK site args D U P Root Rd DRun Cut Fe Gap Here). }
destruct(YDG _ _ _ sc_cut YcK h h last _ ex(reached_root YcK h)Run)as[Pre|(w&lst&Path&Site&Bind)].
{ exact(Yhya h last o ev rec _ _ YPf tail_covered M Fe Gap W I Pre eq_refl). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yhya h pre o ev rec _ None YPf tail_covered M Fe Gap W I Exec Logic.I)as Ipre.
pose proof(YqP o pre w ev rec(eq_sym Data)Ipre)as Iw.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Sc&Ret)|(_&Sc)].
- exfalso;rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;discriminate Ret.
- exact(Yho o lst last ev rec Exit(Launch w lst ex(ex_intro _ ev(ex_intro _ rec(proj1(proj1 I))))(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))Iw Sc)).
Qed.
End Q8U.
Module QcLq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qjr QiD QbYl Qas QT QU QbIP Qan Qap Qah Qf8 Qj7 Qs4 QDV QQ QbF Qba Qac Qai QJ Qec QgY QY Qajk QaJ QN Qkc QG Qak Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Theorem Yi4z input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall addr,w2n rec<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr Above.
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
pose proof(Yho o ex en ev rec eq_refl Ix)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:Yb0 en bs tx)by exact(Yek ex en _ _ eq_refl Idx).
assert(Key:Yet en bs tx target)by(exact(YC6 ex en _ _ _ Target eq_refl eq_refl eq_refl)).
destruct(Ygo en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(Y7G input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)RMen _ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia))as Kz.
pose proof(proj1(YgQg input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen))as RMz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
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
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YdcM en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n Yy)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal(@memory 64 _)Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal(@memory 64 _)Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _=>_ end]=>destruct x end;inversion Tail2;subst;change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
Theorem Yi50 input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr Above.
exact(Yi4z input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr ltac:(lia)).
Qed.
End QcLq.
Module QcLr.
Import Qkc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QbmG QXi Qas QZ QT QU QDc QcLq Qan Qaa Qap Qah Qf8 QQX Qs4 QYc QZp Qql QDV QQ QbF Qba Qac Qai QJ Qec QgY QCG QY QaJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Definition has_room {F}(o:state 64 F)ev rec(x:state 64 F):=rjbL o ev rec x/\Yjb x ev.
Lemma Yi51 {F}(x z:state 64 F)ev:YH ev ->Yjb x ev -> (forall a,w2n ev<=w2n a ->memory z a=memory x a) ->Yjb z ev.
Proof.
intros(L&H&_)Fit K.
change scratchEnd with 2965299200 in H.
apply(Y3h x z ev Fit);intros i I;unfold Yl;apply K.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yi52 input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(YjG)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(YjG,ex)=(Some(panSem.Return v),ef) ->forall q,w2n rec<=w2n q ->memory ef q=memory ex q.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run q Above.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
refine(proj2(Y6b ex ef v(fun y=>rjbL o ev rec y/\memory y q=memory ex q)Mx Run _(fun x X=>proj2(proj2(proj1 X)))_ _)).
{ intros x y E _ _(Bx&Fx);split;[exact(rjbL_data o x y ev rec E Bx)|].
now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx&Fx);split;[exact(Yi42 x y o ev rec Fe Gap Step Bx)|].
destruct Step as(hp&stop&HF&G&Hi).
rewrite<-Fx;apply Hi.
destruct(Yft x ev rec(proj1(proj1 Bx)))as(sp&_&Lo&Bound);lia. }
intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached YjG ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(QY.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(Yi3y input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge Fe Gap(YqP o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix)))) (Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (Yek ex en _ _ eq_refl Idx)Order eq_refl(YC6 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W&Buf).
split.
2:{
exact(Yi4z input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge Fe Gap(YqP o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix)))) (Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (Yek ex en _ _ eq_refl Idx)Order eq_refl(YC6 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body q Above). }
exact(conj W(conj Buf(YgAD input ctxt s0 k lower en z ec _ D U P Re Yi3z Yi40 Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
Theorem Yi53 input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(YjG)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(YjG,ex)=(Some(panSem.Return v),ef) ->Yjb ex ev ->Yjb ef ev.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run Fits.
apply(Yi51 ex ef ev Fe Fits).
intros q Above.
exact(Yi52 input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run q ltac:(lia)).
Qed.
End QcLr.
Module QcLs.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qap Qaa QCG QZ QcLr Qj7 Qs4 Qaj QcLp.
Import Parameters SourceSemantics.
Open Scope N_scope.
  Definition parent_watch {F}(origin:option(state 64 F))(x:state 64 F)ev:=match origin with|None=>Yjb x ev|Some s=>Yl x ev 112=Yl s ev 112 end.
Definition Yi54 {F}(origin:option(state 64 F))(o:state 64 F)ev rec x:=qbb o ev rec x/\parent_watch origin x ev.
Lemma Yi55 {F} origin(x z:state 64 F)ev:YH ev ->parent_watch origin x ev -> (forall a,w2n ev<=w2n a ->memory z a=memory x a) ->parent_watch origin z ev.
Proof.
destruct origin as[s|];[|exact(Yi51 x z ev)].
intros(_&Roof&_)Eq Keep;change scratchEnd with 2965299200 in Roof.
unfold parent_watch,Yl in*;rewrite Keep;[exact Eq|].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yi56 {F} origin(o x z:state 64 F)ev rec:Yx z=Yx x ->Yi54 origin o ev rec x ->Yi54 origin o ev rec z.
Proof.
intros E(B&Watch);split;[exact(YqP o x z ev rec E B)|].
destruct origin.
- unfold parent_watch,Yl in*;rewrite(f_equal fst E:memory z=memory x);exact Watch.
- exact(proj2(Yi4t o x z ev rec E(conj B Watch))).
Qed.
End QcLs.
Module QcLt.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QB4 Qci Qlt Qqz QT Qkq QcLh QcLl QC0 QcLo QAn QcLi QcLm QwB Q8U Qli Qaw QaF Qap Qbl Qah QhB Qj7 Qs4 Qsl QQ QbF Qf2 Qax QcDp Qac QQH Qai QgV Qaq QJ QgY Qab Qfz QY QN Qkc SiteTracker QG Qae Qak Qos.
Import QcLs.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Theorem Yi57 saved input ctxt s0 k(d s t o:S)ev rec ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d nonce_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->w2n rec+104<=w2n ev ->Yi4m s ->qbb o ev rec s ->parent_watch saved s ev ->parent_watch saved t ev.
Proof.
intros D start Site Rd U P Run Low Fr Gap Seed I Fits.
apply(Yi55 saved s t ev Fr Fits);intros cell Above.
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Visit.
destruct Seed as[Seed|Indexed].
2:{ destruct Indexed as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&Tables&Addr&Key&J&Floor).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yft s ev rec(proj1(proj1 I)))as(sp&Sp&Bound&Cap).
destruct(Yi4T input ctxt s0 k d s t key lower bs pl rows n bo arr tx log builder msg fence first ret sp D Site Rd U P Ms Tables Addr Key J Sp Floor Run Low)as(_&High).
exact(High cell ltac:(lia)ltac:(lia)). }
destruct Seed as((bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Phase&Addr) &Sites).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yaa _ _ _ D)as Base.
pose proof(Yi4Z start s Map Base Visit)as Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yft s ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
set(H:=fun x:S=>forall a,w2n rec<=w2n a ->memory x a=memory s a).
enough(Final:H t)by exact(Final cell ltac:(lia)).
refine(YhiW s t ret(fun x=>H x/\YgZ x)H Ms(conj(fun a _=>eq_refl)Init)_ _ _ _ _ _ Run).
- intros u v E A;change(H(Yj v) /\YgZ(Yj v));rewrite E;exact A.
- intros u v E A;change(H(Yj v));rewrite E;exact A.
- intros en last v At Frame Arg(Old&Heap)Get.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Get)as Time.
split.
+intros a Hi;rewrite<-(Old a Hi).
exact(YKL input ctxt s0 k en last v a sp lower bs pl rows n bo arr tx log builder msg fence first D Root(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Frame RM)key(readable_frame true s en tx key Frame Phase)(Arg key Addr)ltac:(rewrite(f_equal globals Frame:globals en=globals s);exact Sp)ltac:(lia)ltac:(lia)U P Get ltac:(lia)).
+exact(YxZ QG.entry_call start 0(proj1 Map)Base(Yxd start Map Base)(Yh guestFn_get_account,en)Root eq_refl _ _ Get Logic.I(N.le_0_l _)Heap).
- intros pre At(_&hp&Ptr&_&Hi&Al);exists hp;exact(conj Ptr(conj Al Hi)).
- intros pre updated hp next At(Old&h&Ptr&Lo&_) [Before After Al Span _ _ _ _ _]Keys Keep.
split.
+intros a Hi;rewrite(Keep a ltac:(lia));exact(Old a Hi).
+unfold Yn in Before;rewrite Ptr in Before;injection Before as<-.
exists next;split;[exact After|split;[exact(N.le_trans _ _ _ Lo(proj1 Span))|exact(conj(proj2 Span)Al)]].
- intros en last v At Arg(Old&_)Edit a Hi.
destruct(Sites en At)as(b&p&r&count&out&ar&tr&l&bu&m&f&fst&Layout).
rewrite<-(Old a Hi).
exact(Yi4X input ctxt s0 k en last b p r count out ar tr l bu m f fst v a D Map(reached_trans _ _ _ _ _ _ Visit At)Layout ltac:(lia)Edit).
Qed.
Local Abbreviation prefix:=(before_mark Yp8 YcK).
Lemma Yi58 saved input ctxt s0 k lower(a u h o:S)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YcK h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "increment_nonce")args ->YW1 prefix h(strlit "increment_nonce")Yi4m ->Yhc prefix h(Yi54 saved o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi4x input ctxt s0 k lower a u h o ev rec site args D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Ysk a u h x z Yp8 YcK site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi57 saved input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(YqP o x _ ev rec eq_refl Ix)Fits).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl).
Qed.
Lemma Yi59 saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "child_message")args ->Yhc(before_mark mark body)h(Yi54 saved o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi4s input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)|].
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Yg4 mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yxt _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdMo start a Yz lower site' x args Map(Qaw.Yaa _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YI3(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Order&_).
destruct(Yft x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YPx(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m& -> &Lo&Hi&Gm).
destruct(YTT(set_locals ls(dec_clock x))z fp sp gas bank(ValWord m)C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
apply(Yi55 saved x z ev Fe Fits);intros addr A;apply Outside;unfold Yym;lia.
Qed.
End QcLt.
Module QC1.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QfZ Qvv QHY QbZ Qbfw QeA Qma QZ QU QcLf QcLm QcLn Qan QaF Qap QbOQ Qj7 Qs4 QQ QbF Qac Qai QJ Qab Qaj QY QN Qkc Qc5 QG Qad QcLt QcLs.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yi5A(s:S):=exists bs pl rows n bo arr tx log builder msg fence first m ca,Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "cm")m/\Ya s(strlit "kind")(n2w 2) /\ Yl s m 32=panSem.Word ca/\Yci s bs tx msg fence first ca.
Lemma Ym7(x y:S)bs pl rows n bo arr tx log builder msg fence first ca:let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Yci u bs tx msg fence first ca in Yj y=Yj x ->Tables x ->Key x ->Tables y/\Key y.
Proof.
intros Tables Key Eq Tbl K;split.
- exact(Yd0 x y bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)Tbl).
- exact(Yca x y bs tx msg fence first ca(Ya0 x y _ _ _ _ _ Eq)K).
Qed.
Theorem Yi5B input ctxt s0 k lower(d u s z o:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yf5 s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->mapped s ->Yi5A s ->qbb o ev rec s ->evaluate(Yf5,s)=(None,z) ->qbb o ev rec z/\Yl z ev 112=Yl s ev 112.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&m&ca&T&J&Floor&Cm&Kind&Cell&K)I Pre.
destruct(Yi4r s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Ym7 s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi4K input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&_&High&_).
destruct(Ym7 b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YQX c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&_).
pose proof(Yca c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ym7 v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya7 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
assert(Seed:Yi4m e).
{ right.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
exact(conj Te(conj Arg(conj(or_intror Ke)(conj(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd)Floor)))). }
destruct(Yft s ev rec(proj1(proj1 I)))as(sp&_&Bound&Cap).
assert(Preserve:forall x,w2n rec<=w2n x ->memory e x=memory s x).
{ intros x H;change(w2n Yy)with scratchStart in Hi;rewrite(f_equal memory E:memory e=memory v),Hi,(f_equal memory B:memory c=memory b),High,(f_equal memory A:memory a=memory s);[reflexivity|lia|lia]. }
assert(Ie:qbb o ev rec e).
{ refine(YDV o s e ev rec Fe Gap _ Preserve(proj1 I)(proj2 I)).
+intros key In.
rewrite(f_equal globals E:globals e=globals v), (Yggo c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In), (f_equal globals B:globals c=globals b), (Yggo a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In), (f_equal globals A:globals a=globals s);reflexivity.
}
split.
- exact(Yho o f z ev rec F(Yi4n input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia)Fe Gap Seed Ie)).
- rewrite(f_equal(fun state=>Yl state ev 112)F:Yl z ev 112=Yl f ev 112).
refine(Yi57(Some s)input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia)Fe Gap Seed Ie _).
refine(Yi55(Some s)s e ev Fe eq_refl _).
intros x H;apply Preserve;lia.
Qed.
End QC1.
Module QcLu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qyi Qma QT Ql4 QJ Qab QN QJz QbEK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QB7 Qf2 QMG Qaj.
Lemma Yi5C(s t:S)err:code s=Yi ->evaluate(Yh guestFn_start_child,s)=(Some(Exception evm_tag err),t) ->exists z,reached(Yh guestFn_start_child)s Yf5(YhZ s) /\ evaluate(Yf5,YhZ s)=(None,z) /\Yx t=Yx z.
Proof.
intros C Run;rewrite start_child_exn_shape in Run|-*.
destruct(Yd6l true _ _ _ _ _ _ err Run)as(v&u& [= <-] &B& ->).
lazymatch type of B with evaluate(?q,_) =_=>change(evaluate(q,YhZ s)=(Some(Exception evm_tag err),u))in B end.
destruct(YH2 Yf5 _(YhZ s)u err C ltac:(vm_compute;reflexivity)B)as(z&Pre&Tail).
exists z;split.
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
split;[exact Pre|].
destruct(YMz _ _ _ _ _ Tail)as[(r&_&Guard)|(v&Guard&Rest)].
- destruct(YdIg _ _ _ _ _ _ Guard)as(M&G);exact(f_equal2 pair M G).
- exfalso;pose proof(evaluate_code_invariant _ _ _ _ Guard)as Cv.
rewrite(evaluate_code_invariant _ _ _ _ Pre)in Cv;change(code v=code s)in Cv;rewrite C in Cv.
destruct(YH2 panLang.Skip _ v u err Cv eq_refl Rest)as(w&Skip&Start).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YH2 YdIf _ v u err Cv ltac:(vm_compute;reflexivity)Start)as(y&Open&After).
exact(YdAc y u err(eq_trans(evaluate_code_invariant _ _ _ _ Open)Cv)After).
Qed.
End QcLu.
Module QcLv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QfZ Qbfn Qma QZ QT QU QC1 QcLu QwB Qan QaF Qap Qah Qj7 Qs4 QQ Qf2 QB7 Qac Qai QJ Qab Qaj QY QN Qc5 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yi5D(s:S):=exists bs pl rows n bo arr tx log builder msg fence first m ca,Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "cm")m/\ Yl s m 32=panSem.Word ca/\Yci s bs tx msg fence first ca.
Definition Yi5E(s:S)msg:=exists bs pl rows n bo arr tx log builder fence first m ca,Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "cm")m/\ Yl s m 32=panSem.Word ca/\Yci s bs tx msg fence first ca.
Lemma Yi5F msg(s t:S)err:code s=Yi ->Yi5E s msg ->evaluate(YhP,s)=(Some(Exception evm_tag err),t) ->exists en z,(Yi5E en msg/\Ya en(strlit "kind")(n2w 2) /\ FLOOKUP(locals en)(strlit "cm")=FLOOKUP(locals s)(strlit "cm")) /\reached YhP s Yf5 en/\Yj en=Yj s/\ evaluate(Yf5,en)=(None,z) /\Yx t=Yx z.
Proof.
intros C(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&T&J&Floor&Cm&Cell&K)Run;unfold YhP in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Tick;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,_))as[[r|]last]eqn:Body;[destruct r|];try discriminate Run.
1:destruct(negb _)in Run;discriminate Run.
injection Run as -> -> <-.
assert(At:reached YhP s p(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=rt)];exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Tick]]. }
change(extra.OPT_MMAP(eval s)Qbfn.create_args=Some vs)in A.
cbn[Qbfn.create_args extra.OPT_MMAP eval]in A;rewrite Cm in A.
destruct(FLOOKUP(locals s)(strlit "child_mark"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "child_mem_mark"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
destruct(Yi5C(set_locals ls(dec_clock s))last err C Body)as(z&R&Pre&Data).
exists(YhZ(set_locals ls(dec_clock s))),z.
split.
{ subst ls;split;[|split;[reflexivity|rewrite Cm;reflexivity]];exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca.
lazymatch goal with|-Ybu ?en _ _ _ _ _ _ _ _ _ _ _ _/\ _=>destruct(Ym7 s en bs pl rows n bo arr tx log builder msg fence first ca eq_refl T K)as(Ts&Ks)end.
exact(conj Ts(conj J(conj Floor(conj eq_refl(conj Cell Ks))))). }
exact(conj(reached_trans _ _ _ _ _ _ At R)(conj eq_refl(conj Pre Data))).
Qed.
Lemma Yi5G(s t:S)err:code s=Yi ->Yi5D s ->evaluate(YhP,s)=(Some(Exception evm_tag err),t) ->exists en z,Yi5A en/\reached YhP s Yf5 en/\Yj en=Yj s/\ evaluate(Yf5,en)=(None,z) /\Yx t=Yx z.
Proof.
intros C(bs&pl&rows&n&bo&arr&tx&log&builder&msg&Seed)Run.
assert(At:Yi5E s msg)by(exists bs,pl,rows,n,bo,arr,tx,log,builder;exact Seed).
destruct(Yi5F msg s t err C At Run)as(en&z& ((b&p&rs&ct&out&ar&tr&l&build&fence&first&m&ca&T&J&Floor&Cm&Cell&K) &Kind&_) &Rest).
exists en,z;split;[|exact Rest].
exists b,p,rs,ct,out,ar,tr,l,build,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))).
Qed.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Lemma Yi5H input ctxt s0 k lower(a u w last o:S)ev rec ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YhP w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->Yi5D w ->qbb o ev rec w ->evaluate(YhP,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last/\Yl last ev 112=Yl w ev 112.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(Yi5G w last ex(proj1 Mw)Seed Run)as(s&z&Ready&At&Frame&Pre&Data).
destruct(Yi5B input ctxt s0 k lower a u s z o ev rec D U P Root(reached_trans _ _ _ _ _ _ Rd At)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw At)Ready(Yho o w s ev rec Frame I)Pre)as(Q&Slot).
split;[exact(YqP o z last ev rec Data Q)|].
unfold Yl in Slot|-*;rewrite(f_equal fst Data:memory last=memory z),Slot,(f_equal memory Frame:memory s=memory w);reflexivity.
Qed.
Lemma Yi5I input ctxt s0 k lower(a u w last o:S)ev rec ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YhP w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->Yi5D w ->qbb o ev rec w ->evaluate(YhP,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
exact(proj1(Yi5H input ctxt s0 k lower a u w last o ev rec ex D U P Root Rd DRun Cut Fe Gap Seed I Run)).
Qed.
End QcLv.
Module QcLw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbYN QcD6 QcCt Qc3z Qd5 Qb8 Q9n Qcy QT QU Qcb Qaw QH7 Qah QbQX QKn Qb6 QQ Qac QJ QY QN QG QcIL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import panLang.
  Theorem Yi5J input ctxt s0 k b t bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start YaM b ->evaluate(YjF,b)=(None,t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR b bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell.
Proof.
intros D start Checked Rb Run Ws Pl Low Cat.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(Yfa start M(Yaa _ _ _ D)(Yfb _(proj1 M)Checked))as[U P].
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
rewrite(proj2 beacon_call_shape)in Run.
destruct(Y1P b t Yk2(proj1 Mb)Run)as(ls&rv&z&Body& -> &Rs&Entry).
set(sys:=set_locals ls(dec_clock b))in*.
assert(Site:reached YaM b(Yh guestFn_process_unchecked_system_transaction)sys).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);eapply reached_trans;[|exact Rs].
eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Rb Site)as Root.
destruct(Yg2d input ctxt s0 k b sys D Rb Site U P)as(_&_&_&_&_&_&ws&Wh&_&Sw&_).
rewrite Ws in Wh;injection Wh as<-.
destruct(YYp start b 0 M(Yaa _ _ _ D)U P Rb(N.le_0_l _))as(before&Rbefore&ToB&BeB&_).
destruct(YYO input ctxt s0 k 0 D U P before Rbefore(N.le_0_l _))as(be&hp&Be&_).
rewrite Be in BeB.
pose proof(YhS9 input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb(N.le_0_l _)Cat BeB)as Room.
pose proof(YgPg Yk2 sys input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb(N.le_0_l _)Cat BeB Entry Root)as Band.
destruct(Yhgv input ctxt s0 k b sys z 0 bs pl rows n bo arr cell(be+n2w 32)%w rv D Rb Pl Entry Root U P(N.le_0_l _)Body Cat Sw Low Band Room(fun j=>Yhgc Yk2 sys j input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb(N.le_0_l _)Cat BeB Entry Root))as(Early&Join&_).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(Yx6 b sys bo arr pl rows n bs cell Mb eq_refl Cat)as C.
destruct(YhVM input ctxt s0 k b sys z rv 0 bs pl rows n bo arr cell D Rb Pl Root Body(N.le_0_l _)U P Low Early Join C)as(Final&_).
exact(Yx6 z(set_locals(locals b)z)bo arr pl rows n bs cell(YI _ _ _ _ Body Ms)eq_refl Final).
Qed.
End QcLw.
Module QcLx.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbf QEu QfZ QbZ QbiJ Q00 QT QU Qan Qah Qf8 QrE QQ QbF Qbc Qac Qai QJ Qab QY QN QG Qaz QcLj.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import alignment.
Theorem Yi5K input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs<=w2n(YE bs) ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Yci en bs tx msg fence first key ->Ya en(strlit "addr")key ->Yd5 z bs pl rows n bo arr tx log builder msg fence first/\ Ycb en z bs tx msg fence first/\ (forall sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
Proof.
intros D start At0 U P Run Low Floor Order Ix Created Ka.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya7 _ _ _ _ _ _ _ _ At Whole B)as Tl.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as ->Out.
assert(Ez:Yj z=Yj last)by(rewrite<-Out;reflexivity).
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
pose proof(reached_trans _ _ _ _ _ _ At0 At)as Site.
pose proof(Yfg en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca en x bs tx msg fence first key(Ya0 en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(YlJ x bs tx msg fence first key Cx(proj2(proj2 Index)))as(Tx&Bl).
assert(Arg:Ya x(strlit "addr")key)by reflexivity.
pose proof(Ygo4 input ctxt s0 k x y _ key lower bs pl rows n bo arr tx log builder msg fence first D Site U P ltac:(lia)Floor Order Index Tx Bl Arg B)as Post.
pose proof(YgZG input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D Site U P B ltac:(lia)Floor key Tx Bl Arg(proj1 Index))as Pass.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split;[apply(Yfg last z _ _ _ _ _ _ _ _ _ _ _ _ Ez);exact(YiX y last _ _ _ _ _ _ _ _ _ _ _ _ Post Data Dom Byte)|].
split.
- intros X R.
pose proof(Pass X(Ya0 en x _ _ _ _ _ eq_refl X R))as Ry.
exact(Ya0 last z _ _ _ _ _ Ez X(YR3 y last bs tx msg fence first X Ry Data Dom Byte)).
- intros sp Sp.
rewrite(f_equal globals Ez:globals z=globals last),(f_equal snd Data:globals last=globals y).
exact(Yi4a x y sp _ Me Sp B).
Qed.
End QcLx.
Module QcLy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QUH QT Qag QaW Qa6 QmA Qbd Qc1 Qeh Qaf QJ QkH QN QG QnI Qjp.
Open Scope N_scope.
Local Fixpoint preceding_calls(p:prog 64):list funname:=if Yeg p then[]else match p with|Seq a b|If _ a b=>preceding_calls a++preceding_calls b|While _ b|Dec _ _ _ b=>preceding_calls b|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b|Call _ f _=>[f] |_=>[]end.
Local Fixpoint preceding_functions fuel seen pending:=match fuel,pending with|S k,f::tail=>if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail else preceding_functions k(f::seen)(preceding_calls(body_named f)++tail) |_,_=>seen end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000[](preceding_calls QG.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition witness_read_suffix(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.
Local Example witness_after_initialization:forallb(cut_entry Yeg witness_read_suffix before_name)(functions guestAst)=true/\ YfA Yeg witness_read_suffix before_name QG.entry_call=true/\ YfA Yeg witness_read_suffix before_name(Yh guestFn_ws_storage_root_of)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example nibble_stable:keeps_key YaF YsS Yev=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque functions keeps_key Qag.entry_ok forallb.
Theorem Yi5L input ctxt initial k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_ws_storage_root_of)s ->YcuQ s YaF 64.
Proof.
intros D start Visit.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct witness_after_initialization as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q&st&K&Before&After).
pose proof(Yc7 Yeg _ _ _ _ C Before K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ycvj input ctxt initial k st D Before)as(bs&ptr&B&P&Fit).
pose proof(YN _ _ C _ _ Before)as Code.
exists bs,ptr;split;[|split;[|exact Fit]].
- rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Code(proj2 block_pointer_after_init)After));exact B.
- rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ Code nibble_stable After));exact P.
Qed.
End QcLy.
Module QcLz.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qbd5 Qbd6 QT Qa4 Qah QQ Qac Qai Qij QJ QN QG Qb48 Qae Qad.
Import Qbd7 QcLy QbdB Qbcw QbA1 QbA7 QsA QaJ QbOQ QFc Qs4 Qj7 Qkc QY Qab Qap QU QbF QgY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Theorem Yi5M input ctxt s0 k(s t o:S)ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start deploy_checks s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgaQ _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(Yho o s t ev rec Eq I). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycu s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf4f x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(Yho o s x ev rec Ex I)as Ix.
destruct(Yft x ev rec(proj1(proj1 Ix)))as(sp&Sp&Floor&Cap).
assert(Iy:qbb o ev rec y).
{ refine(YDV o x y ev rec Fr Gap _ _(proj1 Ix)(proj2 Ix)).
- intros name In;apply G;unfold Yx7,frame_keys in*;cbn[List.map List.In]in In|-*;tauto.
- intros addr Hi;apply(Yf4A x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yy)with scratchStart;lia. }
pose proof(Yho o y a ev rec Ea Iy)as Ia.
apply(Yho o b t ev rec Et).
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi5L input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name Yx7 ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold Yx7;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yj a)hp);rewrite Ea;exact H).
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
refine(YDV o a b ev rec Fr Gap _ _(proj1 Ia)(proj2 Ia)).
- intros name In;assert(Cases:List.In name YgaG \/name=strlit "scratch_ptr").
{ unfold frame_keys in In;unfold YgaG;cbn[List.map List.In]in In|-*;intuition congruence. }
destruct Cases as[InK| ->].
+pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(YbU _ _(@Yoh _ name)root_read(All name InK)a b _(proj1 Ma)Read).
+rewrite Spa;exact(YgaF a b sp q Ma Spa Read).
- intros addr Hi;refine(Yga7 input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yy)with scratchStart in Lim;lia.
Qed.
End QcLz.
Module QcM0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qbt Q26 Qbcu Q9A Qbca Qas QT QU Qaw Qan Qap Qah QQ Qda Qac Qai QRS QJ Qfv QY QN Qu2 QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import Qbci QaJ QgY Qnu QTg QeR Qlb QbF.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If YrW Yg7 panLang.Skip).
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yi5N input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->Yak en bs pl rows n bo arr tx log builder msg fence first ->Yfp en tx 8 20 target ->Yfp en bs 72 20 target ->Ya en(strlit "addr")target ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->Yak z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Root U P Time Sponge RM Tk Bk Addr Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root(Yh guestFn_get_account)en)as Visit.
destruct(Yd8B input ctxt s0 k en z ret D Root Run)as(args&ls0&result&y&A0&L0&Get0&HighK).
rewrite YxI in Visit,Run,Root.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yed _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qda.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(Ya7 _ _ _ _ _ _ _ _ ReadSite Run Get0)as T.
pose proof(proj1(YgZE input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Root ReadSite)U P Get0 ltac:(lia)Sponge target(YoZ en e _ _ _ _ eq_refl Tk) (YoZ en e _ _ _ _ eq_refl Bk)K(Ycu en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)))as Ry.
destruct Ry as(hp&old&fresh&warm&L).
pose proof L as(Ptr&Align&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(YgZj start en y(set_var(strlit "a")result(set_locals(locals en)y))last z _ hp ret M0(Qaw.Yaa _ _ _ D)Root Post Ptr Align Lim ltac:(lia)eq_refl Tail Frame HighK)as(stop&Out).
exists stop,old,fresh,warm.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(Ysg y z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L(fresh_new _ _ _ _ Out)(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out) (G(strlit "bs")ltac:(discriminate))(G(strlit "ts")ltac:(discriminate))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_).
intros a Cell.
exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Sponge(YKF y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)) (YuH y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
End QcM0.
Module QcM1.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QT QU Qap Qbl Qs4 QQ QbF Qac Qai Qaf Qaq QJ QgY Qab Qnu QY QaJ QN Qkc QG QaT Qak.
Import QQH Qsl Qj7 QaF SiteTracker Qfz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcLl QcLz QcM0 Qbcw Qf2 Qfv QbF QgY QY Qnu Qan QaJ QU Qs4.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Definition deploy_seed(en:S):=exists bs pl rows n bo arr tx log builder msg fence first target,w2n YG<=w2n bs/\ Yak en bs pl rows n bo arr tx log builder msg fence first/\ Yfp en tx 8 20 target/\Yfp en bs 72 20 target/\ Ya en(strlit "addr")target.
Theorem Yi5O input ctxt s0 k(en z o:S)ev rec ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->deploy_seed en ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start Visit U P Run Low Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Sponge&RM&Tk&Bk&Addr)I.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycu en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(YoZ en e _ _ _ _ eq_refl Tk)as Te.
pose proof(Yi5N input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target D Root U P ltac:(lia)Sponge Re Te(YoZ en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(Yft en ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
pose proof(Yi4N input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Fr Gap Re target(or_intror Te)eq_refl Sp Floor Cap(Yho o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
apply(Yho o last z ev rec Frame).
pose proof(Ya7 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(Yi5M input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Fr Gap Key(Ycu mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(Yho o mid x ev rec eq_refl Im)).
Qed.
Lemma Yi5P input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "account_deployable")args ->YW1(before_mark mark body)h(strlit "account_deployable")deploy_seed ->Yhc(before_mark mark body)h(qbb o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Ysk a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi5O input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(YqP o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
Qed.
End QcM1.
Module QcM2.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLj Qbf QT QU QoG QaF Qap QFc Qbl Qah QbOQ Qj7 Qs4 Qsl QQ QbF Qbc Qac Qai Qaq QJ QY Q4V QaJ QN Qkc QG Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import QQH Qfz SiteTracker QcLl QcM1 Qan Qbae QaR Qf8.
Import alignment.
Theorem Yi5Q input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yak en bs pl rows n bo arr tx log builder msg fence first ->forall key,YH4 true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya7 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YTt en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi4a x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(Yi4M input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yi4b en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+exact(Yi4b en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+exact(Yi4b en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yi4b en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
exact(YqP o last _ ev rec eq_refl(YDV o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma Yi5R input ctxt s0 k lower(a u h o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "is_account_alive")args ->YW1(before_mark mark body)h(strlit "is_account_alive")Yi4O ->Yhc(before_mark mark body)h(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Ysk a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YqP o x _ ev rec eq_refl Ix).
destruct(Yft _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi5Q input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Definition Yi5S(s:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first addr owns,w2n YG<=w2n bs/\Yd5 s bs pl rows n bo arr tx log builder msg fence first/\ Y7 s bs tx msg fence first owns/\owns addr 24/\aligned 3 addr/\Ya s(strlit "addr")addr.
Lemma Yi5T s:Yi5S s ->deploy_seed s.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&owns&Floor& (RM&Cache&Read) &Own&Room&Al&Addr).
destruct(YVb s bs tx msg fence first addr(ex_intro _ owns(conj Own Room))Al Read)as(Tk&Bk).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj Floor(conj RM(conj Tk(conj Bk Addr)))).
Qed.
Lemma Yi5U s:deploy_seed s ->Yi4O s.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&_&RM&Tk&_&Addr).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj RM(conj(or_intror Tk)Addr)).
Qed.
End QcM2.
Module QcM3.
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
Import QaD QfZ Qb9Z Qb90 QbOC Qbm Q0I Qae1 Qdq QZ QT QU Qwr QuP QQ Q8c QcF Qae2 QKw QYv Qs2 QNP Qb8x Qbh QaJ QaR QN Qau Qat QsA QaT Qae QbE Qa0 QcU.
Open Scope N_scope.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque evaluate Yi guestAst.
  Lemma Yi5V {F}(x:state 64 F)bs tx msg fence first ca hp row:let spec:=Build_record_table 152 20 24 4 in Yci x bs tx msg fence first ca ->Yl x msg 152=panSem.Word(Yo row) ->Yn x hp ->Ybl x hp row ->YLv hp row ca.
Proof.
intros spec(Al&_&owns& (top&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&T&Group&_&Bounds) &Own)Slot H Ready.
pose proof(Ydo x hp top H Ptr)as Eq;subst top.
destruct(Ybv x msg message_access_rows warm spec T(or_introl eq_refl))as(pre&actual&post&Ord& (Field&Bytes&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;right;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(R&Apart).
assert(Eq:row=actual)by(apply(Yba x hp hp row actual Ready R);pose proof(proj2 Field)as B;change(Yl x msg 152=panSem.Word(Yo actual))in B;rewrite Slot in B;now injection B).
subst actual;destruct(Bounds ca 24 Own)as(_&_&End).
change(Yaw row=20)in Bytes.
refine(Yecq hp row ca 3 Al ltac:(lia)End _).
intros b len c n[-> ->]Seg;exact(Apart ca 24 c n Own Seg).
Qed.
Theorem Yi5W {F}(s t:state 64 F)bs tx msg fence first r hp key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->warm_binding s msg r ->YaT s hp r ->Yn s hp ->YLv hp r key ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ Yf30 s t tx hp/\exists top,Yn t top/\w2n hp<=w2n top.
Proof.
intros BsOwn TxOwn FenceOwn M(h0&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Row H Q ArgD Key Val Run.
pose proof(Ydo s hp h0 H Ptr)as E;subst h0.
destruct(Yfx5 s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybv s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite<-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Yba s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(Ylk s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run)as Keep.
assert(Mutable:Yf30 s t tx hp).
{ intros off q I SlotQ Tr b len a Seg Cell.
destruct(YY2 off I)as(specQ&InSpec&Mut&E);subst off.
destruct(Ybv s tx tx_rows fresh specQ Tx InSpec)as(preR&row&postR&Parts& (Sq&_)).
assert(Iq:List.In row(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(Im:List.In row((old++fresh)++warm))by(apply in_or_app;now left).
assert(row=q)by(apply(Yba s hp hp row q(proj1(proj1 Gr row Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
subst row.
assert(Ne:Yo r<>Yo q)by(intro Bad;exact(Yf16(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(proj1(YfV _ _)Peer b len Seg)Cell). }
rewrite Eq in Gr,ND.
destruct(YqA s t hp ret M H A Max Run)as(_&top&P&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Next:exists arrays,Ydn t top owns(front++Yd7 r arrays::post) /\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
{ destruct(YeIx s t hp r key value ret Row H A Max Q M ArgD Key Val Run)as[Same|(ns&ord&stop&Ps&_&Grown)].
- exists(table_arrays_at r);replace(Yd7 r(table_arrays_at r))with r by(destruct r;reflexivity).
pose proof(Ysp _ _ _ _ Same(proj1 Span))as New.
exact(YdEd s t hp top owns front r post Gr ND(proj1 Span)Bounds Dom Byte(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj2(proj2(proj2(proj1 New))))).
- pose proof(Ydo t top stop P Ps)as E;subst stop.
exists(table_arrays_at(relocated_row r hp ns ord)).
exact(YdEf s t hp top owns front r post ns ord Gr ND(proj1 Span)Bounds Dom Byte(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj1 Grown)). }
destruct Next as(arrays&Group&W).
split;[|split;[exact W|split;[exact Mutable|exists top;exact(conj P(proj1 Span))]]].
pose proof(YEl s t ret M Run)as Gl.
exists top,old,fresh,(pre++Yd7 r arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(YYc t msg _ pre r post arrays);rewrite<-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YD;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*replace((old++fresh)++(pre++Yd7 r arrays::post))with(front++Yd7 r arrays::post)by(unfold front;repeat rewrite<-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QcM3.
Module Q7n.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QRH QaD QaB QSI QfZ QbZ QeK QZ QT QU QcM3 Qko Qap Qf8 QaL QrE QQ Qhl QYW Qbr Qab Qbj QN Qat Qaz QaT Qc9 Qjf Qae QcU Q3n QR6 Qlu Qdl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Y9O {F}(s t:state 64 F)child tab key:mapped s ->Ya s(strlit "contract_address")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->evaluate(YsG,s)=(None,t) ->exists YOk fin rv,Yj YOk=Yj s/\Yj t=Yj fin/\locals t=locals s/\ Ya YOk(strlit "t")tab/\Ya YOk(strlit "key")key/\ Ya YOk(strlit "value")(n2w 1) /\ evaluate(Yh guestFn_htab_set,YOk)=(Some(panSem.Return rv),fin).
Proof.
intros M K Ev(D&Slot)Run.
destruct(Ydh s t None _ _ Run)as(b&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(YaG warm_mark _ entry z ret eq_refl Call)as(mid&Write&End).
assert(EndFrame:Yj z=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh entry mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval entry)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(panSem.code entry)with(panSem.code s)in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(YOk:=st)in*end.
exists YOk,fin,rv.
split;[reflexivity|split;[now rewrite Outer,EndFrame,Inner|split;[exact Names|]]].
exact(conj eq_refl(conj eq_refl(conj eq_refl SetCall))).
Qed.
Theorem YZV {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ca:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Yl s msg 152 ->YjZ s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YsG,s)=(None,t) ->locals t=locals s/\Yci t bs tx msg fence first ca/\ Yd5 t bs pl rows n bo arr tx log builder msg fence first/\ Yfz s t bs tx msg fence first.
Proof.
intros M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
destruct(Y9O s t ev(Yo r)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en msg 152=Word(Yo r))by(rewrite(f_equal(fun x=>Yl x msg 152)Entry:Yl en msg 152=Yl s msg 152);exact Slot).
assert(H:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
pose proof(Yh6 s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(Yi5V en bs tx msg fence first ca hp r Ce SlotE H(proj1 Re))as Query.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Pass:Yfz s t bs tx msg fence first).
{ intros X Old.
set(Both:=fun b len=>O b len \/X b len).
pose proof(Yi6 en bs tx msg fence first O X Rm(Ya0 s en _ _ _ _ _ Entry X Old))as Joined.
exists Both;split;[|intros;now right].
refine(YhE fin t bs tx msg fence first Both Exit _).
refine(proj1(Yi5W en fin bs tx msg fence first r hp ca(n2w 1)rv Both _ _ _ Me Joined(or_introl SlotE)Re H Query Tab Key V SetCall)).
- left;left;left;left;split;reflexivity.
- left;left;right;split;reflexivity.
- left;right;split;reflexivity. }
split;[exact Names|split;[exact(YTV s t bs tx msg fence first ca Pass Created)|]].
split;[|exact Pass].
destruct(Pass O(proj1 I))as(Y&Rt&Inc).
refine(Yfg fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit(conj _(conj _ _))).
+exact(YeA fin bs tx msg fence first O Y(YhE t fin bs tx msg fence first Y(eq_sym Exit)Rt)Inc).
+exact(YdaI en fin bs pl rows n bo arr tx log builder msg fence first(YE bs)warm_fields(Build_record_table 152 20 24 4) (Yo r)ca(n2w 1)rv Rm Cache(or_introl eq_refl)eq_refl SlotE Me Tab Key V SetCall).
+exact(YddJ en fin bs pl rows n bo arr tx log builder msg fence first(Yo r)ca(n2w 1)rv Rm Idx SlotE Me Tab Key V SetCall).
Qed.
End Q7n.
Module Q4t.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QRV QaD Qbt QaB QZ QT QU Qkq Qco Qap Qbl QbOQ Qj7 Qs4 Qsl QQ Qbr Qkm Qaq Qab Qbv Qfz Qbj QDU QjJ QaJ QN Qkc Qat SiteTracker QaT Qc9 Qjf Qae QbE Q3n Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
  Theorem Yi5X {F}(s t o:state 64 F)ev rec r hp addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yo r) ->Ybl s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yo r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(load_table(memory s)ev 168))by apply Ybx.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s ev 168(load_table(memory s)ev 168)Ev D(Ybx s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YOh en fin hp r addr(n2w 1)rv(Yv5 s en hp r eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(YXd en fin _(proj1 Men)SetCall)as G.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
destruct(YDV o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf&Pf).
exact(Yho o fin t ev rec FrT(conj Bf Pf)).
Qed.
Definition Yi5Y(s:S)ev:=exists hp r,Yl s ev 168=Word(Yo r) /\ Ybl s hp r/\ Yn s hp/\ w2n hp<=w2n Yy.
Lemma Yi5Z(s:S)ev bs pl rows n bo arr tx log builder msg fence first:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 168=Yl s msg 152 ->Yi5Y s ev.
Proof.
intros(hp&old&fresh&warm&Hp&_&Lim&_&_&_&_&_&_&_&_&_&Warm&Group&_)Link.
destruct(Ybv s msg message_access_rows warm(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&r&post& -> & (_&Cell) &_).
exists hp,r;split;[rewrite Link;exact Cell|].
split;[|exact(conj Hp Lim)].
refine(proj1(proj1 Group r _));apply in_or_app;right;apply in_or_app;right;now left.
Qed.
Definition YSu:=match before_mark gc_m2 Ygg with Seq _ b=>b|_=>panLang.Skip end.
Lemma Yi5a(s o:S)ev rec site args:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi5Y s ev ->YJ site(strlit "warm_address")args ->Yhc(before_mark gc_m2 Ygg)s(qbb o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap(hp&row&Cell&Ready&Hp&Lim)Here x p ls rt r z Route Ix Enter Body Fl.
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address") [Var Local(strlit "contract_address")])YSu)s site x)in Route.
assert(E:x=s).
{ destruct(YdW _ _ _ _ _ Route)as[[_ E]|[L|(u&_&L)]];[exact E| |].
- destruct(YeOY _ _ _ _ _ _ L)as[[_ E]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[exact E|discriminate Eq].
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs&_&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
set(en:=set_locals ls(dec_clock s))in*.
pose proof(proj1(proj1 Ix))as Ex.
destruct(Yft s ev rec Ex)as(sp&_&Low&High).
assert(HL:w2n Yy<=w2n rec)by(change(w2n Yy)with scratchStart;lia).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi5X en z o ev rec row hp addr rv Fe Gap HL M(proj1(proj1 Ex))Cell(Yv5 s en hp row eq_refl Ready)Hp Lim Addr(YqP o s en ev rec eq_refl Ix)Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2F en z ex(proj1 M)Body).
Qed.
End Q4t.
Module Q75.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbt QSI QfZ QbZ QZ QT QU Qkq QcM2 QcLl Q7n Q4t Qko Qan Qco Qap Qbl QaG Qf8 QrE Qsl QQ Qac QQH Qbr Qkm QJ Qab Qbv QjJ QN SiteTracker Qaz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qba Qdl.
Definition Yi5b(s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca,YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Yl s ev 168=Yl s msg 152/\YjZ s msg 152/\ Ya s(strlit "contract_address")ca/\Yci s bs tx msg fence first ca/\ Yd5 s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yaj bs tx/\ exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Ycp bs tx msg fence first s sender.
Definition Yi5c(t:S):=exists bs pl rows n bo arr tx log builder msg fence first ca,w2n YG<=w2n bs/\Yd5 t bs pl rows n bo arr tx log builder msg fence first/\ Yci t bs tx msg fence first ca/\Ya t(strlit "contract_address")ca/\ w2n bs<=w2n(YE bs) /\exists ev,YH ev/\YF t ev.
Lemma Yi5d(s t:S)ev:mapped s ->Yi5b s ev ->evaluate(YsG,s)=(None,t) ->Yi5c t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&_)Run.
destruct(YZV s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)as(Names&KeyT&It&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj It(conj KeyT(conj _(conj _ _)))));[unfold Ya;rewrite Names;exact K|pose proof(proj1 Order);lia|].
exists ev;split;[exact Fr|].
destruct(Y9O s t ev(load_table(memory s)ev 168)ca M K Ev(conj(Ycr s ev 168 M Fr ltac:(lia)eq_refl)(Ybx s ev 168))Run)as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals t=globals fin), (YXd en fin _(proj1 Me)Call _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
Qed.
Lemma Yi5e(s:S)f p ls rt expected:mapped s ->Yi5c s ->FLOOKUP Yi f=Some([(strlit "addr",One)],(expected,One)) ->QJ.entry_call s f QSI.YnJ p ls rt ->Yi5S(set_locals ls(dec_clock s)).
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Floor&Ix&Created&K&_)Fn(vs&Args&Look&_).
rewrite(proj1 M)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr&_).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s)).
destruct(Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ eq_refl)Created)as(Al&_&X&R&Own).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,X.
exact(conj Floor(conj(Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (conj R(conj Own(conj Al Addr))))).
Qed.
Definition Y6V:=match YSu with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Yi5f(s:S)ev:mapped s ->Yi5b s ev ->YW1(before_mark gc_m2 Ygg)s(strlit "is_account_alive")Yi4O.
Proof.
intros M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Route))as Mx.
change(lreach(Seq YsG YSu)s site x)in Route.
destruct(YdW _ _ _ _ _ Route)as[[->_]|[L|(u&Warm&L)]].
- contradiction.
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QSI.YnJ Y6V)u site x)in L.
destruct(Yfy _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&z&_&_&_&_&Rest)].
+pose proof(proj2 Here)as Eq;subst args.
apply Yi5U;apply Yi5T.
exact(Yi5e u(strlit "is_account_alive")p ls rt(Yh guestFn_is_account_alive)Mx(Yi5d s u ev M Seed Warm)ltac:(vm_compute;reflexivity)Enter).
+exfalso;exact(Yfj _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)).
Qed.
End Q75.
Module QcM4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QN Qap QaJ Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QFc.
Import SourceSemantics.
Import QJ Qab QbF QbYl.
Import Qqq QbOO Qb2 Qbv Qaa Qco QZ QkB Qko Qat Qg7.
Lemma Yi5g {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:Ygs s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YjZ s msg 152/\YjZ s msg 160.
Proof.
intros(_&_&_& (L&H) &a&b&RM& (floor&Rows) &_).
split;intros hp Ptr;destruct(YyC s bs tx hp msg fence first _ ev floor a b RM Ptr Rows L H)as(A&B&_&_&Ra&Rb&_).
- exists a;split;[rewrite A,L;apply Ybx|exact Ra].
- exists b;split;[rewrite B,H;apply Ybx|exact Rb].
Qed.
Lemma Yi5h {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:YH ev ->w2n rec<=w2n ev ->Ygs s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YZ t -> (forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) -> (forall off,off=152 \/off=160 ->Yl t msg off=Yl s msg off) ->Yak t bs pl rows n bo arr tx log builder msg fence first ->YbO t msg 152 ->YbO t msg 160 ->Ygs t ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fe Gap(_& (fp&sp&Fp&Sp&Bound) &St& (L&H) &_)Arena Keys Hi Slots RM W1 W2.
assert(Links:Ybi t ev msg).
{ pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
unfold Ybi,load_table in*;unfold Yl in Slots.
split;rewrite Hi by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);rewrite Slots by auto;assumption. }
split;[exact Arena|split].
- exists fp,sp;rewrite !Keys by(cbn;tauto);auto.
- exact(conj(YfxX s t ev rec(w2n rec)Fe Gap Keys Hi St) (conj Links(Yf6s t ev bs pl rows n bo arr tx log builder msg fence first RM Fe Links W1 W2))).
Qed.
End QcM4.
Module QcM5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qaz QT QN QQ Qap Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QQX Qajk.
Import SourceSemantics.
Import QcLX QG Qai Qba Qah Qac QJ Qab QbF QbYl.
Import Qqq Qbv Qaa Qco QZ Qat Qf8.
Import QcM4 Qajp QbHM Q4V.
Local Abbreviation gc:=(Yh guestFn_get_code).
Theorem Yi5i input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ev rec ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start gc en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(gc,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec<=w2n ev ->Yaj bs tx ->Ygs en ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(YE bs)) ->Ygs z ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Fe Gap(Lo&Hi)Live(RM&Cache&Ix)Sk.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Men.
pose proof Live as(Arena& (fp&sp&Fp&Sp&_&SpRec) &_&Links&a&b&_& (floor&Rows) &_).
pose proof Arena as(hp&f&top& (_&_&Top) &_&_&Bot&Bound&_).
rewrite Sp in Top;injection Top as<-.
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory en addr).
{ intros q H;apply(YdcM en z bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi Men Sk Run).
change(scratchStart<=w2n q);lia. }
assert(Slots:forall off,off=152 \/off=160 ->Yl z msg off=Yl en msg off).
{ pose proof RM as(h&old&fresh&warm&_&_&Limit&_&_&Fence&End&First&_).
intros off I;unfold Yl;apply(YfdR en z bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi Men Sk Run);rewrite Yq by(change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in Limit;lia);lia. }
destruct(Ydce en z bs pl rows n bo arr tx log builder msg fence first ret floor ev a b Men RM Sk Lo Hi Fe Rows Links Run)as(next&A&B&_&_&Ra&Rb&_).
pose proof(proj1(YdaU en z bs pl rows n bo arr tx log builder msg fence first ret RM Cache Lo Hi Men Sk Run))as Rz.
refine(Yi5h en z ev rec bs pl rows n bo arr tx log builder msg fence first Fe Gap Live(YgAD input ctxt s0 k lower en z gc _ D U P At Yi3u Yi3v Run Logic.I Low Arena) (Yi3s en z _(proj1 Men)Run)High Slots Rz _ _).
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
- exists next,a;split;[|exact Ra].
rewrite Slots by auto;rewrite A,Ybx,<- (proj1 Links);unfold load_table;rewrite High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
- pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
exists next,b;split;[|exact Rb].
rewrite Slots by auto;rewrite B,Ybx,<- (proj2 Links);unfold load_table;rewrite High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
Qed.
End QcM5.
Module QcM6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QN QQ Qap Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QQX QFc.
Import SourceSemantics.
Import QG Qai Qan QU Qah Qac QJ Qab Qjr QbF QbYl.
Import Qqq Qat Qf8.
Import QcM4 Qbrn QP6 QbrR.
Local Abbreviation ga:=(Yh guestFn_get_account).
Theorem Yi5j input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ev rec ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start ga en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(ga,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec<=w2n ev ->w2n YG<=w2n bs ->Ygs en ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")key ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->Ygs z ev rec ev bs pl rows n bo arr tx log builder msg fence first/\ Yd5 z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Fe Gap Floor Live(RM&Cache&Ix)Ka HighKey Fit.
pose proof Live as(Arena& (fp&sp&Fp&Sp&_&SpRec) &_).
pose proof Arena as(hp&f&top& (_&_&Top) &_&_&Lo&Bound&_).
rewrite Sp in Top;injection Top as<-.
assert(SpLo:scratchStart<=w2n sp)by lia.
pose proof(Ygo en bs tx key Ix(or_introl(conj HighKey Fit)))as(Kp&_).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)by(intros a A;exact(Y7G input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yua en z _(proj1 Men)Run _(or_introl eq_refl)).
+exact(Yua en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+exact(Yua en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yua en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YK9 en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
assert(Pin:Ypz en en bs tx msg).
{ split;[exact(conj Cache(conj Ix(Yi5g en ev rec bs pl rows n bo arr tx log builder msg fence first Live)))|auto]. }
destruct(Yh5c en input ctxt s0 k en z key lower bs pl rows n bo arr tx log builder msg fence first ret D At U P RM Ka(or_introl(or_intror(conj HighKey Fit)))Floor Run Low Pin)as(Rz& (Cz&Iz&A&B) &Slots).
split;[|exact(conj Rz(conj Cz Iz))].
refine(Yi5h en z ev rec bs pl rows n bo arr tx log builder msg fence first Fe Gap Live(YgAD input ctxt s0 k lower en z ga _ D U P At YgAB YgAC Run Logic.I Low Arena)Gk High Slots Rz _ _).
all:destruct Rz as(h&old&fresh&warm&Ptr&_);exists h;auto.
Qed.
End QcM6.
Module QcM7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QN QQ Qap Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Import QG Qai Qan Qba QU Qf8 Qah Qac QY QJ QiD Qab QbF QbYl Qak QbIP Qic.
Import QcM5 QcM6 QrE Qqq Qaj.
Theorem Yi5k input ctxt s0 k ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec<=w2n ev ->Ygs ex ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd5 ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Ygs ef ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Time Sponge Fe Gap Ix Ready Order Addr High Fit Run.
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
let T:=constr:(fun u:state 64 HostMemory.HostMemory=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first)in assert(Same:forall x y,Yj y=Yj x ->T x ->T y)by(intros x y E;exact(Ype x y ev rec ev bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E))).
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(Yi5j input ctxt s0 k en z ev rec v1 lower bs pl rows n bo arr tx log builder msg fence first target D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Fe Gap Sponge(Same ex en eq_refl Ix) (Yfg ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)eq_refl High Fit)as(Iz&Rz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Same last1 ef Ft1).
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
pose proof(Yfg z en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as Ready2.
pose proof(proj1 Ready2)as RM2.
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ In2 Run0 Body2)as Tz2.
pose proof(Yi5i input ctxt s0 k en2 z2 ev rec v2 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In2)U P Body2 ltac:(lia)Fe Gap Order(Same z en2 eq_refl Iz)Ready2 Sk)as Iz2.
apply(Same last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
exact(Same u2 last2(Ykz _ _ _ _ Tail2)(Same z2 u2 eq_refl Iz2)).
Qed.
End QcM7.
Module QcM8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qap QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT QjM Qab QcLW QCO QbG1 QbdS.
Example price_setup_route op:(op=244 \/op=250) ->route_to price_site price_leaf Y6a(Yo5 op)=Some(Ygay op).
Proof. intros[->| ->];reflexivity. Qed.
End QcM8.
Module QcM9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT Qav QQ QbSU Qaq QJ QN QCO QbST.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import Qac QU QIP ReachKey Q1c QjM Qqq QLg Qaj Qab Qap Qaf.
Import QbG1 Qbf Qady QKr.
Definition Yi5l f:=bool_decide(strlit "charge_gas"=f) ||bool_decide(strlit "extend_memory_cost2"=f) ||arithmetic_reader 12 f.
Definition Yi5m f:=Yi5l f||bool_decide(f=strlit "calculate_delegation_cost").
Example early_warm_check op:(op=244 \/op=250) ->rrk_check wcall wcx(wlf op)Yi5m(YhS op)(Yo5 op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Example early_price_check op:(op=244 \/op=250) ->rrk_check QbG1.price_site QbG1.Yfa5(wlf op)Yi5m(YhS op)(Yo5 op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Theorem Yi5n {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in forall site f args,Yi5l f=true ->YJ site f args ->YdEL(Yo5 op)s P site f args.
Proof.
intros M Fr Root Sep P site f args Check Here;unfold Yi5l in Check;apply orb_true_iff in Check as[Effect|Pure].
+apply orb_true_iff in Effect as[X|X];apply bool_decide_spec in X;intros x b ls rt rv t At Px Enter Run;eapply(YdEY op s ev rec root bs pl rows n bo arr tx log builder msg fence first site f args M Fr Root Sep ltac:(intuition congruence)x b ls rt(Some(panSem.Return rv))t At Px Enter Run Logic.I);intuition congruence.
+intros x p ls rt rv t At Px Enter Run;destruct Enter as(vs&A&Look&_);pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(Yb3 12 f Pure vs p ls rt Look(set_locals ls(dec_clock x))t _ C Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(Ype x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.
Theorem Yi5o {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in(forall site args,YJ site(strlit "calculate_delegation_cost")args ->YdFD(Yo5 op)s P(YhS op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args) ->P s ->Ya s(YhS op)(ev+n2w 240)%w ->forall mark allow,forallb(YaD mark allow)(functions guestAst)=true ->rrk_check mark allow(wlf op)Yi5m(YhS op)(Yo5 op)=true ->forall site t,reached(Yo5 op)s site t ->mark site=true ->P t/\Ya t(YhS op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Root Geo P CD Ps Key mark allow Closed Check site t R Mk.
assert(Tr:forall x y:state 64 F,Yj y=Yj x ->P x ->P y).
{ intros x y E;apply(Ype x y ev rec root bs pl rows n bo arr tx log builder msg fence first); [exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Yi5n op s ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Geo)as Call.
assert(Leaves:forall q,wlf op q=true ->forall x y,reached(Yo5 op)s q x ->P x ->Ya x(YhS op)(ev+n2w 240)%w ->evaluate(q,x)=(None,y) ->P y).
{ intros q L x y Rq Px Kx E;unfold wlf in L;apply orb_true_iff in L as[L|L].
- exact(YdFH op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Geo L x y Rq Px E).
- apply YgAJ in L;subst q.
exact(YdFe x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M Rq)Fr Root Px Kx E). }
assert(Calls:forall site' f args,Yi5m f=true ->YJ site' f args ->YdFD(Yo5 op)s P(YhS op)(ev+n2w 240)%w site' f args).
{ intros site' f args A Here;unfold Yi5m in A;apply orb_true_iff in A as[A|A].
- intros x b ls' rt' rv y Rx Px _ En E;exact(Call site' f args A Here x b ls' rt' rv y Rx Px En E).
- apply bool_decide_spec in A;subst f;exact(CD site' args Here). }
destruct(YgAG mark allow(wlf op)Yi5m(YhS op)(Yo5 op)s P(ev+n2w 240)%w Tr Leaves Calls Closed(Yo5 op)Check s site t(proj1 M)(reached_root _ _)Ps Key R Mk)as(Pt&Kt).
exact(conj Pt Kt).
Qed.
End QcM9.
Module QIF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf QIP Qas QT QU Q0X QDc Qap Qf8 Qbs QDV QQ Q34 Q8t Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qac QjM Qab Qaj QcLW Qak Qqq QCO QbdS.
Import Qad Qai Qan Qba QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY.
Import QKi Qaa QaI.
Import Q1c.
  Definition YsM {F} main(start:state 64 F)(P:state 64 F->Prop):=forall site x args ls rt,reached main start site x ->YJ site(strlit "calculate_delegation_cost")args ->QJ.entry_call x(strlit "calculate_delegation_cost")args YjG ls rt ->let en:=set_locals ls(dec_clock x)in P en ->forall pc l sh v y,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),y) ->P y.
Lemma Yi5p {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in YsM(Yo5 op)s P ->forall site args,YJ site(strlit "calculate_delegation_cost")args ->YdFD(Yo5 op)s P(YhS op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args.
Proof.
intros M Ev Root P Code site args Here x p ls rt rv t R Px _ Entry Run.
pose proof(path_mapped _ _ _ _ M R)as Mx.
set(en:=set_locals ls(dec_clock x))in*.
assert(Pen:P en)by(exact(Ype x en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Px)).
pose proof Entry as(vs&_&L&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fd L)as ->.
apply(YdFR en t ev rec root bs pl rows n bo arr tx log builder msg fence first rv Mx Ev Root Pen Run).
exact(Code site x args ls rt R Here Entry Pen).
Qed.
Lemma Yi5q op main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->mapped start ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in YsM main start P ->reached main start(price_and_warm name(YdFf op))s ->P s ->reached(price_and_warm name(YdFf op))s delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*.
- destruct(Ygb3 _ _ _ _(proj1(Ygb4 op Op)) (Ms:mapped en)Tail eq_refl)as(Bad&_);discriminate Bad.
- match goal with R:evaluate(YjG,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x0 y E;apply(Ype x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>pose proof(YdFY en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed;lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi3r op mid x rv ev Op(YI _ _ _ _ Call Ms)(YZb z mid ev rv eq_refl Placed)_ Tail)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yi5r input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=244 \/op=250) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in P s ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Ya s(YhS op)(ev+n2w 240)%w ->YsM(Yo5 op)z P ->reached(Yo5 op)z(Ygay op)s -> (forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(YhS op)]YjG ls rt ->reached QG.entry_call start YjG(set_locals ls(dec_clock s))) ->reached(Ygay op)s site x ->lower<=clock x ->YJ site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->YIq(set_locals ls0(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya3 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold Ygay,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(YiX s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Ygb3 _ _ _ _(proj1(Ygb4 op Op)) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
exact(Yi4A en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(YjG,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x0 y E;apply(Ype x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(Yas _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdFY en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdFR en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi48 input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi4C op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0 Op(YI _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py) (YiX y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl) (YZb y mid ev rv eq_refl Placed)(YddB y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here Ex)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QIF.
Module QUq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT QU QDc Qav Qap QzY Qf8 QQ Qaq QJ QN QcM7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qac QY Qab Qaj QcLW Qak Qqq QCO QbG1 QbdS.
Import Qad Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY.
Import QKi Qaa.
Import QcLZ QbSV QzY Qli.
Import QcLa QaF QIk Qb1 Qar Qb2 Qg7 QbF.
Import QcM8 Qpf QIF QbSU Qsl ReachKey Q1c.
Import QbdV QuM QzG Qft.
Example paid_shapes op:(op=241 \/op=242) ->forallb(YaD(Yi4D op)outside_price)(functions guestAst)=true/\ excludes_site(Yi4D op)outside_price(YeM op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
Lemma YTd input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P site x args ls rt At Here Enter en Pen pc l sh v y Ex Body.
subst f0.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
destruct(paid_shapes op Op)as(Closed&Scan).
pose proof(YaR _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YhS op)]).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi4D]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(YgbH op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YLW x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached Yz a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
set(inner:=set_locals l(dec_clock en))in*.
exact(Yi5k input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia) (Ype en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen) (YiX x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
End QUq.
Module QcMA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT QU Q0X QDc Qbg Qav Qap QzY Qf8 Qbs QDV QQ Q34 Q8t Q8Y Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qac Qab Qaj QcLW Qak Qqq QCO QbG1 QbdS.
Import Qad Qai Qan Qba QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY.
Import QKi Qaa QaI.
Import QcLZ QbSV QzY Qli.
Import QcLa QbF.
Import QcM8 Qpf QIF QbSU Qsl ReachKey Q1c.
Import QbdV QuM QzG Qft QUq QbdU.
Definition Yi5s bs pl rows n bo arr tx log builder msg fence first(en:S):=Yd5 en bs pl rows n bo arr tx log builder msg fence first/\ exists key,Ya en(strlit "addr")key/\Yet en bs tx key.
Lemma Yi5t(x:S)bs pl rows n bo arr tx log builder msg fence first name key p ls rt:mapped x ->w2n YG<=w2n bs ->Yaj bs tx ->Yd5 x bs pl rows n bo arr tx log builder msg fence first ->Ya x name key ->Yet x bs tx key ->QJ.entry_call x(strlit "ext_code_of")[Var Local name]p ls rt ->Yi5s bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros M Floor Order Ix Word Key(vs&Args&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
match goal with|-Yi5s _ _ _ _ _ _ _ _ _ _ _ _ ?en=>split;[exact(YiX x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)|];exists key;exact(conj eq_refl(YC6 x en _ _ _ Key eq_refl eq_refl eq_refl))end.
Qed.
Lemma Yi5u op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt: (op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->Ygs mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd5 mid bs pl rows n bo arr tx log builder msg fence first ->YdFX mid ev val ->YddA mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid site x ->YJ site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->Yi5s bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS. }
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaR _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YW0,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YI _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Ygb3 _ _ _ _(proj1(proj2(YgbB op Op)))Mu R Mark)as(-> & ->).
destruct(YddM g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl) (Ype mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (YiX mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) (YddB mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YZb mid g _ _ eq_refl Placed)Dl(Project 1)Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
destruct(proj2(proj2(YgbB op Op)))as(rest&Eq);rewrite Eq in Here;destruct Here as(_& <-).
refine(Yi5t u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma Yi5v input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in P s ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Ya s(YhS op)(ev+n2w 240)%w ->YsM(YeM op)z P ->reached(YeM op)z(YgbA op)s -> (forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(YhS op)]YjG ls rt ->reached QG.entry_call start YjG(set_locals ls(dec_clock s))) ->reached(YgbA op)s site x ->lower<=clock x ->YJ site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->Yi5s bs pl rows n bo arr tx log builder msg fence first(set_locals ls0(dec_clock x)).
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya3 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YgbA,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(YiX s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Ygb3 _ _ _ _(proj1(Ygb4 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
exact(Yi5t en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(YjG,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x0 y E;apply(Ype x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(Yas _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdFY en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdFR en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi48 input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi5u op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0 Op(YI _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py) (YiX y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl) (YZb y mid ev rv eq_refl Placed)(YddB y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here Ex)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yi5w input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->reached QG.entry_call start(Yh(Yax op))e ->reached(YeM op)e site x ->lower<=clock x ->YJ site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->Yi5s bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Here En.
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ygaw price_site price_leaf Y6a price_leaf_closed _ _(proj1(YgbB op Op))e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(YgbH op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
refine(Yi5v input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(Yg4 Yb8 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(YhS op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YLW s a _ _ _ l ty Call Enter)).
Qed.
End QcMA.
Module QWL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qap Qf8 QQ QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qab QcLW Qak QCO QbdS.
Import QrE QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY.
Import QKi Qaa.
Import QcLZ QbSV.
Import QcLa Qcf QbF.
Import QcM8 Qpf QIF QbSU ReachKey Q1c.
Import QUq.
Import QcMA.
Import Qae Qdu Qbh Qaku QaK QaO QV1 Q3r Qadx QbI QcI QKr.
Definition Yi5x {F}(x:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\ Yd5 x bs pl rows n bo arr tx log builder msg fence first.
Section Sender.
Context {F:Type}(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:=(fun x:state 64 F=>Yi5x x ev bs pl rows n bo arr tx log builder msg fence first).
Lemma Yi5y(x y:state 64 F):Yj y=Yj x ->P x ->P y.
Proof.
intros E(V&I);split;[rewrite(f_equal(@globals _ _)E:globals y=globals x);exact V|exact(Yfg x y _ _ _ _ _ _ _ _ _ _ _ _ E I)].
Qed.
Lemma YFQ(s t:state 64 F):P s -> (forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros(V&Rt&Cache&Idx)Keys Ev D B Keep.
split;[now rewrite Ev|].
pose proof Rt as(hp&_&_&_&H&Al&Lim&_&_&_&Top&End&_).
assert(Hp:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;auto);exact H).
assert(W:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Keep;change(w2n hp<=scratchStart)in Lim;lia).
split;[apply(YXQ s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt H Hp Al(conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(Ydei s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply W]].
Qed.
Hypothesis Fe:YH ev.
Lemma Yi5z a i:w2n a+8<=scratchStart ->i<=280 ->a<>(ev+n2w i)%w.
Proof.
intros L H ->;pose proof Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq in L by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yi60 x y a e:YwN[72;184]a e=true ->P x ->evaluate(panLang.Store a e,x)=(None,y) ->P y.
Proof.
intros Sq I Run;pose proof(proj1 I)as Ev.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YFQ x y I);try assumption;try solve[rewrite(proj2(Ybr _ _ _ _ Run));auto].
intros addr Low.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E.
destruct(YB8 _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run))).
apply(Yi5z addr i Low);cbn in In;intuition lia.
Qed.
Lemma Yi61 x y f args p ls rt rv: (f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->mapped x ->P x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->P y.
Proof.
intros K M I Enter Run;pose proof(proj1 I)as Ev;pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(en:=set_locals ls(dec_clock x))in*.
destruct K as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
pose proof(YdEX en y _ _(or_intror eq_refl)(proj1 M)Run)as G.
apply(YFQ x y I);try solve[exact D|exact B|rewrite G;auto].
intros addr Low.
assert(Safe:YfJ(Yh guestFn_charge_gas)en addr).
{ apply(YDT(Yh guestFn_charge_gas)en ev(Ydz[]) [64;184]addr(proj1 M)Ev(YA1[]0 eq_refl) (Yx9[]_ eq_refl)eq_refl).
intros i In;apply(Yi5z addr i Low);cbn in In;intuition lia. }
exact(Yh0(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ y Run).
- pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)QV1.charge_lookup Found)as ->.
pose proof(YfYJ en y _(proj1 M)Run)as G.
apply(YFQ x y I);try solve[exact D|exact B|rewrite G;auto].
intros addr Low;destruct state_charge_writes_checked as(A&K&W).
apply(YHt en y ev _ _ _(proj1 M)Ev A K W charge_cw Run addr).
intros i In;apply(Yi5z addr i Low);cbn in In;intuition lia.
Qed.
End Sender.
End QWL.
Module Qw7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qoa Qlu QbX9 QZ QT Qaa Qap QaO QaK Qcf QbI QV1 QQ QWL Q3r QJ Qaj QaJ Qnc QaR QN Qadx Qdu Qae Qak Qa0 QcI Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
  Definition Yi62 {F}(s t:state 64 F) (ev:word 64):=memaddrs t=memaddrs s/\be t=be s/\ (forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ (forall a,w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->memory t a=memory s a).
Lemma YNf {F}(s t:state 64 F)ev:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yi62 s t ev.
Proof.
intros E D B;refine(conj D(conj B(conj _ _))).
- intros;now rewrite(f_equal snd E:globals t=globals s).
- intros;now rewrite(f_equal fst E:memory t=memory s).
Qed.
Lemma Y0p {F}(s t u:state 64 F)ev:Yi62 s t ev ->Yi62 t u ev ->Yi62 s u ev.
Proof.
intros(D&B&K&W)(D' &B' &K' &W').
refine(conj(eq_trans D' D)(conj(eq_trans B' B)(conj _ _))).
- intros k In;exact(eq_trans(K' k In)(K k In)).
- intros k In;exact(eq_trans(W' k In)(W k In)).
Qed.
Theorem Yi63 {F}(s t:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(hp&old&fresh&warm&Hp&Al&Lim&O1&O2&O3&O4&O5&Bs&Ts&Rb&Rt&Rm&G&Nd&Own)Dom Be Keys Keep.
assert(SS:w2n Yy=scratchStart)by(reflexivity).
assert(KeepH:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Keep;lia).
pose proof(w2n_lt hp)as Hd.
exists hp,old,fresh,warm;split;[unfold Yn;rewrite Keys by(cbn;auto);exact Hp|].
split;[exact Al|split;[exact Lim|split;[exact O1|split;[exact O2|split;[exact O3|split;[exact O4|split;[exact O5|]]]]]]].
split;[rewrite Keys by(cbn;auto);exact Bs|split;[rewrite Keys by(cbn;auto);exact Ts|]].
split;[|split;[|split;[|split;[exact(Yf10 s t hp owns _ G Dom Be KeepH)|split;[exact Nd|exact Own]]]]].
- apply(Yf11 s t bs _ _ 80);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rb].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Yf11 s t tx _ _ 72);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rt].
intros row In;unfold tx_rows in In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Yf11 s t msg _ _ 176);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rm].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
Qed.
Lemma YCl(s t:S)ev bs pl rows n bo arr tx log builder msg fence first:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yi62 s t ev ->YmS s t ev msg/\Yfz s t bs tx msg fence first.
Proof.
intros(hp&_&_&_&_&_&Hi&_&_&_&Msg&Fit&_)(D&B&K&W).
split.
- split;[unfold Yl;apply W;left|intros a A;exact(W a(or_intror A))].
refine(N.le_trans _ _ _ _ Hi);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros owns R;exists owns;split;[exact(Yi63 s t bs tx msg fence first owns R D B K(fun a A=>W a(or_introl A)))|auto].
Qed.
Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:YH ev.
Lemma Yi64 a i:w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->i<280 ->a<>(ev+n2w i)%w.
Proof. intros[L|H]Fit;[apply(Yi5z ev Fe a i L);lia|exact(YdE0 ev a i H Fit)]. Qed.
Lemma Yi65(x y:state 64 F)a e:YwN[72;184]a e=true ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->evaluate(panLang.Store a e,x)=(None,y) ->Yi62 x y ev.
Proof.
intros Sq Ev Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj D(conj B(conj _ _)));try assumption;try solve[rewrite(proj2(Ybr _ _ _ _ Run));auto].
intros addr Low.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E.
destruct(YB8 _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run))).
apply(Yi64 addr i Low);cbn in In;intuition lia.
Qed.
Lemma Yi66(x y:state 64 F)f args p ls rt rv: (f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->Yi62 x y ev.
Proof.
intros K M Ev Enter Run;pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(en:=set_locals ls(dec_clock x))in*.
destruct K as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
pose proof(YdEX en y _ _(or_intror eq_refl)(proj1 M)Run)as G.
refine(conj D(conj B(conj _ _)));try solve[exact D|exact B|rewrite G;auto].
intros addr Low.
assert(Safe:YfJ(Yh guestFn_charge_gas)en addr).
{ apply(YDT(Yh guestFn_charge_gas)en ev(Ydz[]) [64;184]addr(proj1 M)Ev(YA1[]0 eq_refl) (Yx9[]_ eq_refl)eq_refl).
intros i In;apply(Yi64 addr i Low);cbn in In;intuition lia. }
exact(Yh0(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ y Run).
- pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)QV1.charge_lookup Found)as ->.
pose proof(YfYJ en y _(proj1 M)Run)as G.
refine(conj D(conj B(conj _ _)));try solve[exact D|exact B|rewrite G;auto].
intros addr Low;destruct state_charge_writes_checked as(A&K&W).
apply(YHt en y ev _ _ _(proj1 M)Ev A K W charge_cw Run addr).
intros i In;apply(Yi64 addr i Low);cbn in In;intuition lia.
Qed.
End Writes.
End Qw7.
Module QcMB.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLj Qbt QFf QSI QfZ QFY QbZ QT QU QcLx Q75 Qaa QaG QrE QQ Qw7 QWL Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma Yi67 input ctxt s0 k lower(s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi5c s ->QJ.entry_call s(strlit "is_account_alive")QSI.YnJ b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->Yi5c(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Floor&Ix&Created&K&Order&ev&Fr&Ev) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi5K input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor Order(Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&_).
pose proof(Yca en z bs tx msg fence first ca Pass(Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj(Yfg z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post) (conj(Yca z q bs tx msg fence first ca(Ya0 z q _ _ _ _ _ eq_refl)Cz) (conj _(conj Order _))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- exists ev;split;[exact Fr|].
change(YF z ev);unfold YF.
rewrite(Yi4b en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
Qed.
Lemma Yi68(s t:S)ev:Yi5c s ->YF s ev ->gas_step s t ev ->YYV s t ->Yi5c t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Floor&Ix&Created&K&Order&child&Fr&Ev)Act(G&D&B&W)Names.
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Yi62 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YCl s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj _(conj(YTV s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first s t(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- exists ev;split;[exact Fr|unfold YF;rewrite G;exact Act].
Qed.
End QcMB.
Module QcMC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFf QSI QFY Q75 QaG QQ Qbc Qkm Qaq QjJ QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Definition Yi69 ev(p:prog 64):=forall(s x:S)site args,mapped s ->YF s ev ->lreach p s site x ->YJ site(strlit "account_deployable")args ->gas_step s x ev/\YYV s x/\args=QSI.YnJ.
Lemma Yi6A ev k sh e q:~YgZS k ->Yi69 ev q ->Yi69 ev(Dec k sh e q).
Proof.
intros Ne Q s x site args M Act Route Here.
destruct(Ymr _ _ _ _ _ _ _ Route)as[[->_]|(v&_&_&Rest)];[contradiction|].
destruct(Q(set_var k v s)x site args M Act Rest Here)as(G&L&A).
split;[exact G|split;[|exact A]].
intros name I;rewrite L by exact I;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.
Lemma Yi6B ev p q:YgZV ev p ->hasc(strlit "account_deployable")p=false ->Yi69 ev q ->Yi69 ev(Seq p q).
Proof.
intros Gas Free Q s x site args M Act Route Here.
destruct(YdW _ _ _ _ _ Route)as[[->_]|[L|(u&Run&Rest)]];[contradiction| |].
- exfalso;exact(Yfj _ _ _ _ _ _ L Here Free).
- destruct(Gas s u None M Act(or_introl eq_refl)Run)as(G&Loc).
assert(Au:YF u ev)by(unfold YF;rewrite(proj1 G);exact Act).
destruct(Q u x site args(YI _ _ _ _ Run M)Au Rest Here)as(H&L&E).
exact(conj(YgZU _ _ _ ev G H)(conj(fun k I=>eq_trans(L k I)(Loc eq_refl k I))E)).
Qed.
Theorem Yi6C ev:Yi69 ev Y6V.
Proof.
apply Yi6A;[unfold YgZS;intros[H|H];discriminate H|].
apply Yi6B.
- apply gas_if,YgZZ;[apply YgZX;unfold YgZS;intros[H|H];discriminate H|apply YgZW].
- vm_compute;reflexivity.
- apply Yi6A;[unfold YgZS;intros[H|H];discriminate H|].
apply Yi6A;[unfold YgZS;intros[H|H];discriminate H|].
apply Yi6B;[apply YgZY;vm_compute;reflexivity|vm_compute;reflexivity|].
change(Yi69 ev(DecCall(strlit "deployable")One(strlit "account_deployable")QSI.YnJ panLang.Skip)).
intros s x site args M Act Route Here.
destruct(Yfy _ _ _ _ _ _ _ _ Route)as[(-> & ->)|(b&l&ty&val&z&_&_&_&_&Rest)].
+split;[split;[reflexivity|split;[reflexivity|split;[reflexivity|auto]]]|split;[unfold YYV;intros;reflexivity|exact(eq_sym(proj2 Here))]].
+exfalso;exact(Yfj _ _ _ _ _ _ Rest Here eq_refl).
Qed.
End QcMC.
Module QcMD.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbcb QSI QT QcMB Qkq QcM1 QcM2 QcLl QcMC Q75 Q4t QaF Qbl QQ QbF Qac Qai Qkm QJ QjJ QY QN SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma Yi6D input ctxt s0 k lower(a u s:S)ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Ygg s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->Yi5b s ev ->YW1(before_mark gc_m2 Ygg)s(strlit "account_deployable")deploy_seed.
Proof.
intros D start U P Site Rd DRun Low M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Route))as Mx.
change(lreach(Seq YsG YSu)s site x)in Route.
destruct(YdW _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QSI.YnJ Y6V)w site x)in L.
destruct(Yfy _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&z&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgYy,YgZ2 in Rd.
pose proof(reached_child _ _ _ _ _ _ Rd(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(Yi67 input ctxt s0 k lower w z b l ty val D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M) (Yi5d s w ev M Seed Warm)E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)z))in*.
pose proof Post as(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &_&_&_&_&_&child&_&Active).
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi6C child q x site args Mq Active Rest Here)as(G&Names& ->).
apply Yi5T.
exact(Yi5e x(strlit "account_deployable")p ls rt(Yh guestFn_account_deployable)Mx(Yi68 q x child Post Active G Names)ltac:(vm_compute;reflexivity)Enter).
Qed.
End QcMD.
Module QSU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qoa QaD QZK QuM Q3c QbX9 QbOl Qdl QbcR QbcS QKv QWA Qbm QZ QT QU Qaa Qap QaG Qf8 QaL Qsl QQ QeU Qbi Qac QQH QbO Qaq QJ Qab Qaj QcF Q4V QajJ QaJ QN Qat QaT Qae QbE Qa0 QcU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi6E {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yd5 s bs pl rows n bo arr tx log builder msg fence first ->w2n key+27<=w2n bs+80 ->Yet s bs tx key.
Proof.
intros((hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds) &_& (ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Low.
unfold Yn in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold YbE;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaU s base)specs items ->List.In spec specs ->Yan s base(record_offset spec)(Yo q) ->YaT s hp q ->Yaw q=20 ->Ydal hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybv s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Yba s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaL])old YaL b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Lemma lookup_handles_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yff s bs pl rows n bo arr tx log builder msg fence first ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(I&O)E D B;exact(conj(YiX s t bs pl rows n bo arr tx log builder msg fence first I E D B)(Yddu s t bs msg E O)).
Qed.
Lemma Yi6F(s:S):ga_rt s ->Yi4O s.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&R&K&A).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key;exact(conj R(conj(or_introl K)A)).
Qed.
Lemma YLy op(s h pre:S)ev bs pl rows n bo arr tx log buf msg fence first:YH ev ->Yj h=Yj s ->Yak s bs pl rows n bo arr tx log buf msg fence first ->YcA bs tx msg fence first s ev ->(op=241 ->YmS s pre ev msg) -> (forall pm addr,Yl s ev 112=panSem.Word pm ->Yl s pm 32=panSem.Word addr ->Ycp bs tx msg fence first s addr ->Ycp bs tx msg fence first pre addr) ->exists pm addr,Yl h ev 112=panSem.Word pm/\ Yfyv ev(pm+n2w 32)%w/\ Yl h pm 32=panSem.Word addr/\ (op=241 ->Yl pre pm 32=panSem.Word addr) /\ Ycp bs tx msg fence first pre addr.
Proof.
intros(Lo&Hi&_)E Tables(pm&addr&Ptr&Field&Key&Loc)Cells Pass.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
assert(Cell:op=241 ->Yl pre pm 32=Yl s pm 32).
{ intro Call;destruct(Cells Call)as(Low&High);destruct Loc as[->|Top];[exact Low|apply High;exact Top]. }
exists pm,addr;unfold Yl in*;rewrite(f_equal memory E:memory h=memory s).
refine(conj Ptr(conj _(conj Field(conj(fun E=>eq_trans(Cell E)Field) (Pass pm addr Ptr Field Key))))).
destruct Loc as[->|Top].
- pose proof(Tables)as(hp&_&_&_&_&_&Hp&_&_&_&Msg&Fit&_).
change(w2n hp<=scratchStart)in Hp.
assert(Slot:w2n(msg+n2w 32)%w=w2n msg+32)by(apply Yq;pose proof(w2n_lt hp);lia).
split;[|left;lia];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite Slot,Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[apply YdE0;lia|right;lia].
Qed.
Lemma Yi6G op(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt: (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeM op)h site x ->sender_site site=true ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yd5 x bs pl rows n bo arr tx log builder msg fence first -> (exists pm addr,Yl h ev 112=panSem.Word pm/\ Yfyv ev(pm+n2w 32)%w/\ Yl h pm 32=panSem.Word addr/\ (op=241 ->Yl x pm 32=panSem.Word addr) /\ Ycp bs tx msg fence first x addr) ->exists addr,Ycp bs tx msg fence first x addr/\Ya(set_locals ls(dec_clock x))(strlit "addr")addr.
Proof.
intros Op M Fr Ev At Site Here(vs&Av&Look&_)Ix(pm&addr&Ptr&Safe&Old&New&Key).
pose proof(binding_spine_path sender_site YgSL sender_closed _(proj1(sender_check op Op))h x site(proj1 M)At Site)as Path.
destruct(YgYL h x ev op site Op M Fr Ev Path)as(pm' &to&Ptr' &Msg&To&Mode).
rewrite Ptr in Ptr';injection Ptr' as<-.
assert(Args:binding_args sender_site(YeM op)=Some args).
{ rewrite(YgYQ _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_& <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[YVL]=Some args)in Args;injection Args as<-.
cbn[extra.OPT_MMAP]in Av;unfold YVL in Av;cbn[eval]in Av;rewrite(Ybj _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
specialize(New eq_refl);unfold Yl in New;rewrite New in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as<-.
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as<-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs.
exists addr;split;[exact Key|].
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
Lemma Yi6H op(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt: (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeM op)h site x ->sender_site site=true ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yd5 x bs pl rows n bo arr tx log builder msg fence first -> (exists pm addr,Yl h ev 112=panSem.Word pm/\ Yfyv ev(pm+n2w 32)%w/\ Yl h pm 32=panSem.Word addr/\ (op=241 ->Yl x pm 32=panSem.Word addr) /\ Ycp bs tx msg fence first x addr) ->Yi4O(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi6G op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
assert(Phase:YH4 true x tx addr).
{ destruct(YwL bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygo x bs tx addr(proj2(proj2 Ix))(Yi6E x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YTt x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Arg.
Qed.
End QSU.
Module QcME.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZ QT QD2 Qaa Qap Qcf QbI QaG QgJ QaV QQ Qw7 Q4e Qmy QJ QN Qfh QcI.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Definition creation_cells {F}(x z:state 64 F)ev:=Yi62 x z ev/\Yl z ev 112=Yl x ev 112.
Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:YH ev.
Lemma Yi6I i:i<280 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w.
Proof.
intros A B E;apply(f_equal(@w2n 64))in E.
pose proof(proj1(proj2 Fe))as High;change(w2n ev+280<=2965299200)in High.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma creation_pop(x z:state 64 F)args p ls rt rr:mapped x ->YF x ev ->QJ.entry_call x(strlit "stack_pop")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yah rr ->creation_cells x z ev.
Proof.
intros M E Enter Body Fl.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter QD2.YeW4)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
- destruct(YEV en ev 16 M Fe E ltac:(lia)eq_refl)as(sp&Read).
destruct(YGT en z ev sp v E Read Body)as(G&_&W).
split;[refine(conj D(conj B(conj _ _)))|unfold Yl;apply W;apply Yi6I;lia].
+rewrite G;auto.
+intros a Low;apply W;apply(Yi64 ev Fe a 16 Low);lia.
- pose proof(YR8 en z tag ex(proj1 M)Body)as Eq.
split;[exact(YNf x z ev Eq D B)|unfold Yl;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
Qed.
Lemma creation_charge(x z:state 64 F)args p ls rt rr:mapped x ->YF x ev ->QJ.entry_call x(strlit "charge_gas")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yah rr ->creation_cells x z ev.
Proof.
intros M Ev Enter Body Fl.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
pose proof(YbNo(set_locals ls(dec_clock x))z tag ex(proj1 M)Body)as Eq.
split;[exact(YNf x z ev Eq D B)|unfold Yl;rewrite(f_equal fst Eq:memory z=memory(set_locals ls(dec_clock x)));reflexivity]. }
split;[exact(Yi66 ev Fe x z _ args p ls rt v(or_introl eq_refl)M Ev Enter Body)|].
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
set(en:=set_locals ls(dec_clock x))in*.
unfold Yl;set(addr:=(ev+n2w 112)%w).
assert(Safe:YfJ(Yh guestFn_charge_gas)en addr).
{ apply(YDT(Yh guestFn_charge_gas)en ev(Ydz[]) [64;184]addr(proj1 M)Ev(YA1[]0 eq_refl) (Yx9[]_ eq_refl)eq_refl).
intros i In;apply Yi6I;cbn in In;intuition lia. }
exact(Yh0(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Body).
Qed.
End Writes.
End QcME.
Module QcMF.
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
Import SourceSemantics.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qoa QBv QbcT Qbv3 QcA QWA QrV QO8 QBV QZ QT QcME Qli Qi9 Qaa Qap Qbl QaG QAb QUd QaV Q6b Qql QAB QQ Qfx Qhq Qac Qw7 Qaq QJ Qaj QN QG Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma Yi6J {F}(start x z o:state 64 F)site ev rec args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->creation_cells x z ev.
Proof.
intros Cs Root Here Mx Fe Gap((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&High&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
- refine(conj D(conj B(conj _ _))).
+intros k In;apply Keys;cbn in In|-*;tauto.
+intros a[L|H];[exact(Low a L)|].
apply High;[lia|apply YdE0;lia|apply YdE0;lia].
- unfold Yl;apply High;try(apply(Yi6I ev Fe);lia).
pose proof(proj1(proj2 Fe))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yi6K {F}(x y z:state 64 F)ev:creation_cells x y ev ->creation_cells y z ev ->creation_cells x z ev.
Proof. intros(A&B)(C&D);exact(conj(Y0p x y z ev A C)(eq_trans D B)). Qed.
Definition Yi6L f:=YhCV f||bool_decide(f=strlit "extend_memory").
Definition Yi6M:=before_mark account_mark(creation_prefix false).
Example account_initial_checked:Yjk(fun _=>false)(effect_function Yi6L 5)Yi6M=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi6N {F}(start e y:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->rjbL e ev rec e ->evaluate(Yi6M,e)=(None,y) ->creation_cells e y ev/\rjbL e ev rec y.
Proof.
intros Cs Root M Fe Gap Ie Run.
set(o:=e).
set(Q:=fun x=>rjbL e ev rec x/\creation_cells e x ev).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E D B(I&L);split;[exact(rjbL_data e x z ev rec E I)|].
apply(Yi6K e x z ev L);split;[exact(YNf x z ev E D B)|unfold Yl;now rewrite(f_equal fst E:memory z=memory x)]. }
assert(I0:Q e)by exact(conj Ie(conj(YNf e e ev eq_refl eq_refl eq_refl)eq_refl)).
enough(Post:Q y)by exact(conj(proj2 Post)(proj1 Post)).
refine(YCA Yi6M e Q T _(Yqm _ _ Q T Yi6L _ M 5)M(fun _=>false)_ _ account_initial_checked e None y(reached_root _ _)I0 Run Logic.I).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(Yg4 account_mark _ _ _ _ _ _ _ _(reached_root(creation_prefix false)e)At Here)as(q&A&Hq).
destruct(Yg4 YjM _ _ _ _ _ _ _ _ Root A Hq)as(w&V&Hw).
split;[exact(YHO start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)|].
exact(Yi6K e x z ev Len(Yi6J start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)). }
unfold YhCV in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(Yi6K e x z ev Len(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(Yi6K e x z ev Len(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros;discriminate.
Qed.
Lemma Yi6O {F}(start e x:state 64 F)ev rec site args:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->rjbL e ev rec e ->reached(creation_prefix false)e site x ->YJ site(strlit "get_account")args ->creation_cells e x ev/\YF x ev.
Proof.
intros C Reach M Fe Gap I At Here.
assert(Site:account_mark site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(QWA.binding_spine_path account_mark YgYT YQl _(proj1 YgYU)e x site(proj1 M)At Site)as Path.
destruct(YfS _ _ _ _ _ Path)as(t&Run&Same).
destruct(Yi6N start e t ev rec C Reach M Fe Gap I Run)as(Fx& ((Sx&_) &_)).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split.
- apply(Yi6K e t x ev Fx);split.
+refine(YNf t x ev(eq_sym Same)_ _).
*rewrite D,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity.
*rewrite B;exact(QUd.reached_byte_order _ _ _ _ At).
+unfold Yl;rewrite(f_equal fst Same:memory t=memory x);reflexivity.
- unfold YF;rewrite<-(f_equal snd Same:globals t=globals x);exact(proj1(proj1 Sx)).
Qed.
End QcMF.
Module QcMG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbX9 Qdl QbcS QWA QT Qap Qf8 QQ QQH Qaq QJ Qab Q4V QN Qat QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QSU QcMF QbgL QBv QWL Qw7 Qql QG.
Lemma Yi6P(start h x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)h ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->rjbL h ev rec h ->Yd5 h bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first h ev ->reached(creation_prefix false)h site x ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yi4O(set_locals ls(dec_clock x)).
Proof.
intros C Reach M Fr Gap I Idx Target At Here Enter.
destruct(Yi6O start h x ev rec site args C Reach M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YCl h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(D&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals h)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys Same D B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YLy 241 h h x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ymd bs tx msg fence first h x addr Pass))as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YgiH h x ev bs tx msg fence first site args p ls rt M V At Here Enter ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
assert(Phase:YH4 true x tx addr).
{ destruct(YwL bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygo x bs tx addr(proj2(proj2 Ix))(Yi6E x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YTt x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Addr.
Qed.
End QcMG.
Module QcMH.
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
Import QZ QT Qaa QeR Qab Qbh QaJ QN Qau Qat QaT Qae QbE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import Qko Qfu QcU QcF Qb9a Qwr Qa9.
Definition Yi6Q {F}(s t:state 64 F)msg:=YjZ s msg 152 ->YjZ t msg 152.
Lemma Y9a {F}(s t:state 64 F)msg:Yj t=Yj s ->Yi6Q s t msg.
Proof.
intros Frame L hp Ptr.
destruct(L hp ltac:(change(Yn(Yj s)hp);rewrite<-Frame;exact Ptr))as(r&Cell&Row).
exists r;split.
- exact(eq_trans(f_equal(fun x=>Yl x msg 152)Frame)Cell).
- exact(Yh6 s t hp r(f_equal memory Frame)(f_equal memaddrs Frame)(f_equal be Frame)Row).
Qed.
  Lemma Yi6R {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yak t bs pl rows n bo arr tx log builder msg fence first ->memaddrs t=memaddrs s ->be t=be s ->Yl t msg 152=Yl s msg 152 -> (forall r b len a,List.In r warm ->YV r b len ->YD b len a ->memory t a=memory s a) ->Yi6Q s t msg.
Proof.
intros(H&_&_&_&_&_&_&_&_&_&_&_&Warm&Gr&_) (top&os&fs&ws&P&_&_&_&_&_&_&_&_&_&_&_&Ws&G&_)D B Field Keep Init h Ptr.
pose proof(Ydo t h top Ptr P)as Eq;subst top.
destruct(Init hp H)as(r&S&Tr).
destruct(Ybv _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pr&q&po&Eq& (_&Slot) &_).
assert(Iq:List.In q warm)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;now right).
change(Yl s msg 152=Word(Yo q))in Slot;rewrite S in Slot;injection Slot as Same.
pose proof(Yba s hp hp r q(proj1 Tr)(proj1(proj1 Gr q I))Same)as Id;subst q.
pose proof(Yfc s t hp r Tr D B(fun b len a=>Keep r b len a Iq))as Post.
destruct(Ybv _ _ _ _(Build_record_table 152 20 24 4)Ws(or_introl eq_refl))as(pre&item&rest&E& (_&Cell) &_).
change(Yl t msg 152=Word(Yo item))in Cell;rewrite Field,S in Cell;injection Cell as Adr.
assert(It:List.In item((os++fs)++ws))by(apply in_or_app;right;rewrite E;apply in_elt).
pose proof(proj1(proj1 G item It))as Ready.
pose proof(Yba t hp h r item(proj1 Post)Ready Adr)as Id;subst item.
exists r;exact(conj(eq_trans Field S)(conj Ready(proj2 Post))).
Qed.
Lemma Yi6S {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yak t bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yi6Q s t msg.
Proof.
intros(h&old&fresh&warm&L)T Ptr D B K.
pose proof(Ydo s hp h Ptr(proj1 L))as Eq;subst h.
refine(Yi6R s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L T D B _ _).
- destruct L as(_&_&_&BT&TF&FM&Top&Fit&_).
unfold Yl;apply K;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r b len a I Seg Cell.
destruct L as(_&_&_&_&_&_&_&_&_&_&_&_&_&G&_).
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
pose proof(Yf32 s bs pl rows n bo arr tx log builder fence first hp _ r b len G Ir Seg)as Low.
destruct(proj1(proj1 G r Ir))as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
unfold YD in Cell;apply K;lia.
Qed.
End QcMH.
Module QcMI.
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
Import QeO QaD Qbm QZ QT QU Qrz Qaa QaL QeR QQ Qab Qs2 Qbh QaJ QN Qau Qat QaT Qae QbE Qa0 QcMH Qb8x Qa9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition Yi6T {F}(s t:state 64 F)(tx msg:word 64):= (forall off,off+8<=176 ->Yl t msg off=Yl s msg off) /\Yi6Q s t msg.
Lemma Yi6U {F}(s t:state 64 F)tx msg:Yj t=Yj s ->Yi6T s t tx msg.
Proof. intros Eq;split;[|exact(Y9a s t msg Eq)]. intros off _;exact(f_equal(fun x=>Yl x msg off)Eq). Qed.
Lemma Yi6V {F}(s u t:state 64 F)tx msg:Yi6T s u tx msg ->Yi6T u t tx msg ->Yi6T s t tx msg.
Proof. intros(A&L)(B&R);split;[|exact(fun H=>R(L H))]. intros off I;exact(eq_trans(B off I)(A off I)). Qed.
Lemma Yi6W {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yak t bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yi6T s t tx msg.
Proof.
intros R0 R1 H0 D B K;split;[revert R0 R1 H0 D B K|exact(Yi6S s t bs pl rows n bo arr tx log builder msg fence first hp R0 R1 H0 D B K)].
intros(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_&_&_&Tx&_&G&_)R Ptr Dom Byte Keep.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
intros off Fit0;unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Yi6X {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yak t bs pl rows n bo arr tx log builder msg fence first -> (List.In item old \/exists spec,List.In spec tx_rows/\(record_offset spec=8 \/record_offset spec=40) /\ List.In item fresh/\Yan s tx(record_offset spec)(Yo item)) ->mapped s ->Yj en=Yj s ->Yj t=Yj fin ->Ya en(strlit "t")(Yo item) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->Yi6T s t tx msg.
Proof.
intro Layout;pose proof Layout as(H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
intros Post Where M Entry Exit T K V Body.
assert(In:List.In item((old++fresh)++warm)).
{ destruct Where as[O|(spec&_&_&I&_)];apply in_or_app;left;apply in_or_app;auto. }
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Re:Ybl en hp item).
{ pose proof(YlZ s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(Ylk en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YD b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(YfV _ _)(proj2(proj1 Group item In))b len Ob)Cell). }
assert(Fields:forall off,off+8<=176 ->Yl t msg off=Yl s msg off).
{ intros off Bound;unfold Yl;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Fields|].
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(Yi6R s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout Post _ _(Fields 152 ltac:(lia))_).
- change(memaddrs(Yj t)=memaddrs(Yj s));rewrite Exit,<-Entry;exact D.
- change(be(Yj t)=be(Yj s));rewrite Exit,<-Entry;exact B.
- intros q b len a Iq Seg Cell.
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;now right).
assert(Ne:Yo item<>Yo q).
{ refine(Yf16(old++fresh)warm item q ND _ Iq).
destruct Where as[Old|(spec&_&_&J&_)];apply in_or_app;auto. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(YfV _ _)Peer b len Seg)Cell).
Qed.
Lemma Yi6Y {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name key:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yak t bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->(record_offset spec=8 \/record_offset spec=40) ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset spec)name,s)=(None,t) ->Yi6T s t tx msg.
Proof.
intros(hp&old&fresh&warm&Lay)Post Member Off M A Run.
pose proof Lay as(_&_&_&_&_&_&_&_&_&TG&_&Tx&_).
destruct(Ybv _ _ _ _ spec Tx Member)as(pre&item&rest&Eq& (Slot&_)).
destruct(Ymj s t _ name tx(Yo item)key(proj1 M)TG Slot A Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
refine(Yi6X s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ ret Lay Post _ M Entry Exit T K V Body).
right;exists spec;refine(conj Member(conj Off(conj _ Slot)));rewrite Eq;apply in_elt.
Qed.
Lemma Yi6Z {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yak t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yi6T s t tx msg.
Proof.
intros(hp&old&fresh&warm&Lay)Post M Run.
pose proof Lay as(_&_&_&_&_&_&_&_&BG&_&Block&_).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&rest&Eq& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
refine(Yi6X s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ rv Lay Post _ M Entry Exit T K V Body).
left;rewrite Eq;apply in_elt.
Qed.
End QcMI.
Module QcMJ.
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
Import Qjr Qx1 QeO QaB QfZ QbYs QEb QbNl Qdl QbZh QD8 QbZ QbiJ Qbcd Q00 Qc7 Qas QT QU QcMI Qan Q8X Qah Q1v Qgo Qf8 QS3 Qul QQ QbF Qba QtJ Qnz QO5 QbA4 Qac Qai Qkt QJ QajW Qec QgY Qab Qnu QY Qbh QaJ QQ6 QN QG Qaz QaT Qae Qby.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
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
Import SourceSemantics Parameters.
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
Import Parameters.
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
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Definition Yi6a(s t:state 64 F):=RM t/\Yi6T s t tx msg.
Lemma Yi6b(s t:state 64 F):RM s ->Yj t=Yj s ->Yi6a s t.
Proof. intros R E;exact(conj(proj1(YfwJ bs pl rows n bo arr tx log builder msg fence first s t R E))(Yi6U s t tx msg E)). Qed.
Lemma Yi6c(s u t:state 64 F):Yi6a s u ->Yi6a u t ->Yi6a s t.
Proof. intros(_&A)(B&C);exact(conj B(Yi6V s u t tx msg A C)). Qed.
Lemma Yi6d(s t:state 64 F)hp:RM s ->RM t ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yi6a s t.
Proof. intros A B H D E Keep;exact(conj B(Yi6W s t bs pl rows n bo arr tx log builder msg fence first hp A B H D E Keep)). Qed.
Lemma Yi6e phase(s t:state 64 F)key:RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->Yi6a s t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(YfwM bs pl rows n bo arr tx log builder msg fence first phase s t key R Phase M A Run)as((T&_) &K).
split;[split;[exact T|]|exact K].
exact(Yi6Y s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key R T(or_introl eq_refl) (or_introl eq_refl)M A Run).
Qed.
Local Abbreviation Q:=Yi6a.
Local Abbreviation Move:=Yi6b.
Local Abbreviation Join:=Yi6c.
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.
Lemma Yi6f(s t:state 64 F)key ret:reached root start block_lookup_tail s ->RM s ->Yfv s bs key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YqK _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(Yi7 s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(YdaK mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write)).
- exact(Ydav mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write). }
pose proof(conj Tz(Yi6Z mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Tz Mm Write))as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness(proj1 B)Read)as End.
exact(Join s mark t Start(Join mark marked t W(Join marked before t B(Join before done_ t End(Move done_ t(proj1 End)Exit))))).
Qed.
Lemma Yi6g(s t:state 64 F)key ret:reached root start(Yh guestFn_get_account_optional)s ->RM s ->account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=Yoe(Yh guestFn_get_account_optional)).
destruct(YaG(Yep 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(Yi6e true s u key Tables Phase Ms Addr Mark)as(A&PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(Y3F s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YFZ s u key Addr Mark)as Au.
destruct(YzX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(Yi6e false mark marked key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(C&_).
pose proof(Y3F mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(Yi7 u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(Yi6f marked last key value AtBlock(proj1 C)BlockZ(YFZ mark marked key AddrM MarkM)Read)as D.
exact(Join u mark t B(Join mark marked t C(Join marked last t D(Move last t(proj1 D)Exit)))).
Qed.
End Account.
Theorem Yi6h input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yi6a bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YMw input ctxt initial k(Yh guestFn_get_account)s s t ret(Yi6a bs pl rows n bo arr tx log builder msg fence first s)D Visit(reached_root _ _)(Yi6b bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(Yi6c bs pl rows n bo arr tx log builder msg fence first s u v A(Yi6b bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YIP u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Yi6c bs pl rows n bo arr tx log builder msg fence first s u v A(Yi6d bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(Yi6c bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(Yi6g bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account)s Ms _ en last key v At(proj1 A) (account_key_phase_frame true s en tx key Fr Kp) (Yi7 s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(Yi6d bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YWi input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
Theorem Yi6i input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yi6a bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=Yi6a bs pl rows n bo arr tx log builder msg fence first).
pose proof(@Yi6c HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(Y8D bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account_optional)s Ms(Q s)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run(Yi6b bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(Yi6b bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
exact(Join s x y I(conj T(Yi6Y x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" addr R T(or_introl eq_refl) (or_introl eq_refl)Mx A Mark))).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(conj T(Yi6Z x y bs pl rows n bo arr tx log builder msg fence first v R T Mx Mark))).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(Yi6d bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YWi input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
Theorem Yi6j input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->w2n YG<=w2n bs ->let buf:=YE bs in Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->Yb0 s bs tx ->Yaj bs tx ->Ya s(strlit "addr")target ->Yci s bs tx msg fence first target ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->Yak t bs pl rows n bo arr tx log builder msg fence first/\Ygz t tx buf/\Yb0 t bs tx/\ Ycb s t bs tx msg fence first/\Yi6T s t tx msg.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr Mode Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Ygz u tx buf/\Yb0 u bs tx/\ Ycb s u bs tx msg fence first/\Yi6T s u tx msg).
change(R t).
refine(YMw input ctxt s0 k(Yh guestFn_get_account)s s t ret R D At(reached_root _ _) (conj Tables(conj C(conj Idx(conj(fun _ V=>V)(Yi6U s s tx msg eq_refl)))))_ _ _ _ Run).
- intros u v E(Ru&Cu&Iu&Own&Rec).
exact(conj(Ycu u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru) (conj(Yj5 u v _ _ E Cu)(conj(Yek u v _ _ E Iu) (conj(fun X H=>Ya0 u v bs tx msg fence first E X(Own X H)) (Yi6V s u v tx msg Rec(Yi6U u v tx msg E)))))).
- intros u(Ru&_&_).
pose proof Ru as(hp&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru&Cu&Iu&Own&Rec)HF.
pose proof Ru as(h0&old&fresh&warm&H0&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold Yn in H0,Hb;rewrite Hb in H0;injection H0 as<-.
split;[exact(YIP u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+exact(YdaN u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia) (table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+split;[exact(Ydc2 u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF)) (table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))|].
split;[intros X H;exact(proj1(Yv4 u v bs tx msg fence first hp next HF X(Own X H)))|].
exact(Yi6V s u v tx msg Rec(Yi6W u v bs pl rows n bo arr tx log builder msg fence first hp Ru(YIP u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)Hb(table_memory_domain _ _ _ _ HF) (table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))).
- intros en last v Reach Eq AddrP(Re&Ce&Ie&Own&Rec)OptRun.
pose proof(Ya7 _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
pose proof(QY.reached_trans _ _ _ _ _ _ At Reach)as Site.
destruct(YlJ en bs tx msg fence first target(Yca s en _ _ _ _ _ _ Own Mode)Ie)as(Tx&Bl).
destruct(Ygo4 input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D Site U P ltac:(lia)Sponge ltac:(unfold Yaj in Order;lia) (conj Re(conj Ce Ie))Tx Bl(AddrP target Addr)OptRun)as(Rl&Cl&Il).
refine(conj Rl(conj Cl(conj Il(conj _ _)))).
+intros X H;exact(YgZG input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P OptRun ltac:(lia)Sponge target Tx Bl(AddrP target Addr)Re X(Own X H)).
+exact(Yi6V s en last tx msg Rec(proj2(Yi6i input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P OptRun ltac:(lia)Sponge target Tx Bl(AddrP target Addr)Re))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi6k input ctxt initial k(c z:S)key lower bs pl rows n bo arr tx log builder msg fence first v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot(Yh guestFn_get_account)c ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->Yd5 c bs pl rows n bo arr tx log builder msg fence first ->Ya c(strlit "addr")key ->Ycp bs tx msg fence first c key ->w2n YG<=w2n bs ->Yaj bs tx ->evaluate(Yh guestFn_get_account,c)=(Some(panSem.Return v),z) ->lower<=clock z ->Ycb c z bs tx msg fence first/\ Yd5 z bs pl rows n bo arr tx log builder msg fence first/\Yi6T c z tx msg.
Proof.
intros D boot Into U P Ic Addr Key Floor Order Call Time.
destruct Key as[Key|Created].
2:{ destruct(Yi6j input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first D Into U P Time Floor(proj1 Ic)(proj1(proj2 Ic))(proj2(proj2 Ic))Order Addr Created Call)as(Post&Cache&Ix&Pass&Records).
exact(conj Pass(conj(conj Post(conj Cache Ix))Records)). }
assert(Mode:Yet c bs tx key).
{ destruct Key as[Low|Hi];[exact(Yp0 c bs pl rows n bo arr tx log builder msg fence first key Ic Low)|now left]. }
destruct Ic as(R&Cache&Ix).
destruct(Ygo c bs tx key Ix Mode)as(Tx0&Bl0).
split.
{ intros owns X;exact(proj1(YgTL input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first D Into U P Call Time Floor key Tx0 Bl0 Addr R owns X)). }
split;[exact(Y7I input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first D Into U P Time Floor R Cache Ix Order Addr Mode Call)|].
exact(proj2(Yi6h input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first D Into U P Call Time Floor key Tx0 Bl0 Addr R)).
Qed.
End QcMJ.
Module QcMK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QTg Qdl QbZ QZ QcME Qwr Qan Qaa Qap QaG Qf8 Qakx QrE Qlb QeR Qw7 QWL Qab QN Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section Live.
Context(ev bs pl rows n bo arr tx log msg fence first:word 64).
Definition Yi6l builder(x:S):=Yd5 x bs pl rows n bo arr tx log builder msg fence first/\ YcA bs tx msg fence first x ev.
Lemma Yi6m builder(x z:S):Yj z=Yj x ->Yi6l builder x ->Yi6l builder z.
Proof.
intros E(I&T).
exact(conj(Yfg x z _ _ _ _ _ _ _ _ _ _ _ _ E I) (Yfh bs tx msg fence first x z ev E T)).
Qed.
Lemma Yi6n builder(x z:S):YF x ev ->YF z ev ->creation_cells x z ev ->Yi6l builder x ->Yi6l builder z.
Proof.
intros Ex Ez(Outer&Slot) (Idx&Target).
destruct(YCl x z ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(D&B&Keys&Writes).
exact(conj(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first x z(conj Ex Idx)Keys(eq_trans Ez(eq_sym Ex))D B(fun a A=>Writes a(or_introl A)))) (Yghw bs tx msg fence first x z ev Pass Cells Slot Target)).
Qed.
Lemma Yi6o builder(x z:S)hp stop:YH ev ->w2n YG<=w2n bs ->fresh_output x z hp stop ->Yi6l builder x ->Yi6l builder z.
Proof.
intros Fr Floor Out((RM&Cache&Idx) &Target).
destruct RM as(h&old&fresh&warm&L).
pose proof(Ydo x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor(YKF x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)) (YuH x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(discriminate))as BG.
pose proof(G(strlit "ts")ltac:(discriminate))as TG.
split.
- split.
+exists stop,old,fresh,warm;exact(Ysg x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
+exact(Ydes x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
- pose proof(Y3x x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Pass.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
refine(Yghw bs tx msg fence first x z ev _ _ _ Target).
+intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ A=>A)).
+split.
*pose proof L as(_&_&_&_&_&_&Top&FH&_).
apply Keep;right;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*intros a Above;apply High;lia.
+unfold Yl;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Live.
End QcMK.
Module QcML.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QBv QfZ QbgL Qdl QbZ QT QU QcMF Qap Qf8 Qql QQ Qw7 QSU QQH QWL Qaq QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi6p(start h x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)h ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->rjbL h ev rec h ->Yd5 h bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first h ev ->reached(creation_prefix false)h site x ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->let c:=set_locals ls(dec_clock x)in exists key,Ya c(strlit "addr")key/\Ycp bs tx msg fence first c key/\YH4 true c tx key.
Proof.
intros C Reach M Fr Gap I Idx Target At Here Enter c.
destruct(Yi6O start h x ev rec site args C Reach M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YCl h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(D&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals h)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys Same D B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YLy 241 h h x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ymd bs tx msg fence first h x addr Pass))as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YgiH h x ev bs tx msg fence first site args p ls rt M V At Here Enter ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
assert(Phase:YH4 true x tx addr).
{ destruct(YwL bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygo x bs tx addr(proj2(proj2 Ix))(Yi6E x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
exists addr;split;[exact Addr|split;[|exact(readable_frame true x c tx addr eq_refl Phase)]].
destruct Key as[A|Created];[left;exact A|right].
exact(Yca x c bs tx msg fence first addr(Ya0 x c bs tx msg fence first eq_refl)Created).
Qed.
End QcML.
Module QcMM.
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
Import alist.
Import extra.
Import Qbdc Qbdd Qbde Qbdh QT QU Qan QaQ Qfe QcB QN QatS Qae Qad.
Import Qbdi QbdI QbdE QBv QbdJ QTg Qql QbOQ QFc QwK Qar Qac Qap Qkc QQ QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb5 x YcZ YcY YG).
Definition Yi6q(fn:decl 64):Prop:=forall(e z:S)hp stop ret,mapped e ->Scratch e ->Yn e stop ->aligned 3 stop ->w2n hp+24<=w2n stop ->w2n stop<=w2n Yy ->Ya e(strlit "out")hp ->evaluate(Yh fn,e)=(Some(panSem.Return ret),z) ->writer_cells e z hp.
Theorem Yi6r:Yi6q guestFn_compute_contract_address.
Proof.
intros e z hp stop ret(C&_)Layout H _ Room Cap Out Run.
set(frame:=Ye84(Y4N hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(Ygbj e z stop hp YcZ YcY YG ret frame C H Cap Layout Out Fit ltac:(intros a A;exact(proj1 A))ltac:(intros a A;change(Y4N hp a)in A;unfold Y4N in A;lia)ltac:(intros a A D;change(Y4N hp a)in A;unfold Y4N in A;unfold Yok in D;lia)ltac:(intros a A;reflexivity)Run)as(Keep&Ptr).
split;[exact(Ygbc e z _ stop _(or_introl eq_refl)C H Ptr Run)|].
change(forall a,Y4N hp a ->memory z a=memory e a)in Keep.
assert(Small:w2n YG<=scratchStart)by(vm_compute;discriminate).
split;intros a;unfold Y4N in Keep;change(w2n Yy)with scratchStart in*;intros;apply Keep;lia.
Qed.
Theorem Yi6s:Yi6q guestFn_compute_create2_contract_address.
Proof.
intros e z hp stop ret(C&_)Layout H _ Room Cap Out Run.
set(frame:=Ye84(Y4N hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(Ygby e z stop hp YcZ YcY YG ret frame C H Cap Layout Out Fit ltac:(intros a A;exact(proj1 A))ltac:(intros a A;change(Y4N hp a)in A;unfold Y4N in A;lia)ltac:(intros a A D;change(Y4N hp a)in A;unfold Y4N in A;unfold Yok in D;lia)ltac:(intros a A;reflexivity)Run)as(Keep&Ptr).
split;[exact(Ygbc e z _ stop _(or_intror eq_refl)C H Ptr Run)|].
change(forall a,Y4N hp a ->memory z a=memory e a)in Keep.
assert(Small:w2n YG<=scratchStart)by(vm_compute;discriminate).
split;intros a;unfold Y4N in Keep;change(w2n Yy)with scratchStart in*;intros;apply Keep;lia.
Qed.
Lemma Yi6t {F}(x y o:state 64 F)ev rec hp stop:YH ev ->w2n rec+104<=w2n ev ->fresh_output x y hp stop ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros Fe Gap HF(Banks&Buffer&fp0&fp&sp& (Hp&Fp&Sp) &L&H&A&B&C&Al&Af&As0).
pose proof(fresh_globals _ _ _ _ HF)as G;pose proof(fresh_high _ _ _ _ HF)as Hi.
pose proof(fresh_old _ _ _ _ HF)as Hb;unfold Yn in Hb;rewrite Hp in Hb;injection Hb as<-.
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k I;apply G;cbn[frame_keys map List.In]in I;repeat destruct I as[<-|I];try discriminate 1;contradiction. }
destruct(Yft x ev rec(proj1 Banks))as(ptr&_&Lo&Hr).
destruct(YDV o x y ev rec Fe Gap Keys(fun a Ha=>Hi a ltac:(lia))Banks Buffer)as(W&Buf).
split;[exact W|split;[exact Buf|]].
exists stop,fp,sp;split.
- split;[exact(fresh_new _ _ _ _ HF)|];rewrite(G(strlit "frame_mem_ptr"))by discriminate 1;rewrite(G(strlit "scratch_ptr"))by discriminate 1;auto.
- pose proof(fresh_span _ _ _ _ HF)as Span;change(w2n Yy)with scratchStart in Span.
unfold YbD;split;[lia|split;[lia|exact(conj A(conj B(conj C(conj(fresh_aligned _ _ _ _ HF)(conj Af As0)))))]].
Qed.
Lemma Yi6u(h:S)ev rec second:mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y3T(creation_prefix second)h(rjbL h ev rec).
Proof.
intros M Layout Fe Gap.
apply Ygai;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yac hp size)).
{ destruct I as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
refine(Yi6t x z h ev rec hp(Yac hp size)Fe Gap _ I).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YgbW h en second _ M Layout Visit)as ScratchE.
destruct(Ygal en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
refine(Ygaj x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn e(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygak e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi6r e z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
- exact(Yi6s e z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
Qed.
End QcMM.
Module QcMN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdD QBv QBV QcMF Qfx QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
  Definition fills_output(k:mlstring) (size:word 64)f(args:list(exp 64)):bool:=match args with|[_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 32) &&bool_decide(f=strlit "u256_to_be32") |[_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_contract_address") |[_;_;_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_create2_contract_address") |_=>false end.
Definition output_pair k size f args tail:prog 64:=DecCall k One(strlit "alloc")[panLang.Const size](Seq(panLang.Call(Some(None,None))f args)tail).
Definition Yi6v(second:bool)f:=Yi6L f||(negb second&&bool_decide(f=strlit "get_account")).
Fixpoint sender_pair second(fuel:nat) (q:prog 64):bool:=match fuel,q with|S n,DecCall k One g[panLang.Const size] (Seq(panLang.Call(Some(None,None))f args)tail)=>bool_decide(g=strlit "alloc") &&fills_output k size f args&&Yjk(sender_pair second n)(effect_function(Yi6v second)5)tail|_,_=>false end.
Lemma Yi6w second n q:sender_pair second n q=true ->exists fuel k size f args tail,n=S fuel/\q=output_pair k size f args tail/\ fills_output k size f args=true/\ Yjk(sender_pair second fuel)(effect_function(Yi6v second)5)tail=true.
Proof.
destruct n as[|n];cbn[sender_pair];intros H;[discriminate H|].
cbn[orb]in H.
repeat match type of H with context[match ?u with _=>_ end]=>destruct u;try discriminate H end.
apply andb_true_iff in H as[Both Check];apply andb_true_iff in Both as[Name Fill].
apply bool_decide_spec in Name;subst.
do 6 eexists;split;[reflexivity|split;[reflexivity|auto]].
Qed.
End QcMN.
Module QcMO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qoa QrV QZ QT Qi9 QD2 Qaa Qap Qcf QbI QaG QAb QgJ QaV Qql QQ Qhq Qw7 Q4e Qmy Qaq QJ QN QG Qfh Qak QcI.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Definition Yi6x {F}(x z:state 64 F)ev:=Yi62 x z ev/\Yl z ev 168=Yl x ev 168.
Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:YH ev.
Lemma Yi6y i:i<280 ->i<>168 ->(ev+n2w 168)%w<>(ev+n2w i)%w.
Proof.
intros A B E;apply(f_equal(@w2n 64))in E.
pose proof(proj1(proj2 Fe))as High;change(w2n ev+280<=2965299200)in High.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yi6z(x z:state 64 F)args p ls rt rr:mapped x ->YF x ev ->QJ.entry_call x(strlit "stack_pop")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yah rr ->Yi6x x z ev.
Proof.
intros M E Enter Body Fl.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter QD2.YeW4)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
- destruct(YEV en ev 16 M Fe E ltac:(lia)eq_refl)as(sp&Read).
destruct(YGT en z ev sp v E Read Body)as(G&_&W).
split;[refine(conj D(conj B(conj _ _)))|unfold Yl;apply W;apply Yi6y;lia].
+rewrite G;auto.
+intros a Low;apply W;apply(Yi64 ev Fe a 16 Low);lia.
- pose proof(YR8 en z tag ex(proj1 M)Body)as Eq.
split;[exact(YNf x z ev Eq D B)|unfold Yl;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
Qed.
Lemma Yi70(x z:state 64 F)args p ls rt rr:mapped x ->YF x ev ->QJ.entry_call x(strlit "charge_gas")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yah rr ->Yi6x x z ev.
Proof.
intros M Ev Enter Body Fl.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
pose proof(YbNo(set_locals ls(dec_clock x))z tag ex(proj1 M)Body)as Eq.
split;[exact(YNf x z ev Eq D B)|unfold Yl;rewrite(f_equal fst Eq:memory z=memory(set_locals ls(dec_clock x)));reflexivity]. }
split;[exact(Yi66 ev Fe x z _ args p ls rt v(or_introl eq_refl)M Ev Enter Body)|].
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
set(en:=set_locals ls(dec_clock x))in*.
unfold Yl;set(addr:=(ev+n2w 168)%w).
assert(Safe:YfJ(Yh guestFn_charge_gas)en addr).
{ apply(YDT(Yh guestFn_charge_gas)en ev(Ydz[]) [64;184]addr(proj1 M)Ev(YA1[]0 eq_refl) (Yx9[]_ eq_refl)eq_refl).
intros i In;apply Yi6y;cbn in In;intuition lia. }
exact(Yh0(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Body).
Qed.
End Writes.
Lemma Yi71 {F}(start x z o:state 64 F)site ev rec args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yi6x x z ev.
Proof.
intros Cs Root Here Mx Fe Gap((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&High&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
- refine(conj D(conj B(conj _ _))).
+intros k In;apply Keys;cbn in In|-*;tauto.
+intros a[L|H];[exact(Low a L)|].
apply High;[lia|apply YdE0;lia|apply YdE0;lia].
- unfold Yl;apply High;try(apply(Yi6y ev Fe);lia).
pose proof(proj1(proj2 Fe))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcMO.
Module QcMP.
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
Import alist.
Import extra.
Import Qbdc QBv Qbv3 QTg QbdJ QbdI QbdE QO8 QBV QZ QT QcME QcMF QcMM QcMK QcMN Qli Qan Qap QcB Q6b Qql QAB QQ Qfx Qac Qw7 Qaq QJ QbK Qaj QN Qaa Qwr QcMO QG Qae Qad QcMH.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Scan.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Definition sender_scan builder(x:S):=rjbL e ev rec x/\Yi6l ev bs pl rows n bo arr tx log msg fence first builder x/\ Yl x ev 168=Yl e ev 168/\Yl x msg 152=Yl e msg 152/\Yi6Q e x msg.
Lemma Yi72 builder(x z:S):sender_scan builder x ->rjbL e ev rec z ->creation_cells x z ev ->Yl z ev 168=Yl x ev 168 ->sender_scan builder z.
Proof.
intros(Ix&L&A&B&Link)Iz C W.
pose proof(Yi6n ev bs pl rows n bo arr tx log msg fence first builder x z(proj1(proj1(proj1(proj1 Ix)))) (proj1(proj1(proj1(proj1 Iz))))C L)as Post.
refine(conj Iz(conj Post(conj(eq_trans W A)(conj _ _)))).
destruct(proj1(proj1 L))as(hp&old&fresh&warm&H&_&Limit&_&_&_&Top&Fit&_).
change(w2n hp<=scratchStart)in Limit.
- refine(eq_trans _ B);unfold Yl;apply(proj2(proj2(proj2(proj1 C))));left.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros Init;destruct(proj1 C)as(D&Byte&_&Writes).
destruct(proj1(proj1 L))as(hp&old&fresh&warm&H&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
refine(Yi6S x z bs pl rows n bo arr tx log builder msg fence first hp(proj1(proj1 L))(proj1(proj1 Post))H D Byte _(Link Init)).
intros q _ U;apply Writes;left;lia.
Qed.
Lemma Yi73 early second p x f args:reached(creation_cut early second)e p x ->YJ p f args ->exists site,reached(creation_prefix second)e site x/\YJ site f args.
Proof.
destruct early;intros At Here.
- exact(Yg4 YOB _ _ _ _ _ _ _ _(reached_root _ _)At Here).
- exists p;exact(conj At Here).
Qed.
Lemma Yi74 builder second early:mapped e ->Yb5 e YcZ YcY YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Y3T(creation_cut early second)e(sender_scan builder).
Proof.
intros M Layout Floor Fe Gap.
apply Ygai;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yac hp size)).
{ destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yac hp size)).
{ destruct I as(Ix&Live&A&B0&Link).
refine(conj(Yi6t x z e ev rec hp _ Fe Gap Out Ix) (conj(Yi6o ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)_)).
destruct(proj1(proj1 Live))as(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_).
pose proof(Ydo x hp h P H)as ->.
refine(conj(eq_trans _ A)(conj(eq_trans _ B0)_)).
3:{ intros Init.
pose proof(Yi6o ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Post.
refine(Yi6S x z bs pl rows n bo arr tx log builder msg fence first hp(proj1(proj1 Live))(proj1(proj1 Post))P(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_(Link Init)).
intros q L U;apply(fresh_low _ _ _ _ Out);lia. }
all:unfold Yl.
- apply(fresh_high _ _ _ _ Out);destruct Fe as(L&R&_).
change(w2n ev+280<=2965299200)in R;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);exact(N.le_trans _ _ _ L(N.le_add_r _ _)).
- apply(fresh_low _ _ _ _ Out);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YgbW e en second _ M Layout(YgaX early second e en f args Visit))as ScratchE.
destruct(Ygal en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(Ygaj x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn entry(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygak entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi6r entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
- exact(Yi6s entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
Qed.
Theorem Yi75 builder(start:S) (second early:bool):panSem.code start=Yi ->reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yb5 e YcZ YcY YG -> (second=false ->forall site args,YJ site(strlit "get_account")args ->YcR(creation_prefix second)e(sender_scan builder)site(strlit "get_account")args) ->Yez(creation_cut early second)e(sender_scan builder)(creation_cut early second).
Proof.
intros Cs Root M Floor Fe Gap Layout Writers.
pose proof(Yi74 builder second early M Layout Floor Fe Gap)as Pair.
set(o:=e).
set(Q:=sender_scan builder).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E D B I;apply(Yi72 builder x z I);[exact(rjbL_data o x z ev rec E(proj1 I))|split;[exact(YNf x z ev E D B)|unfold Yl;now rewrite(f_equal fst E:memory z=memory x)]|unfold Yl;now rewrite(f_equal fst E:memory z=memory x)]).
assert(CheckCut:Yjk(sender_pair second 2)(effect_function(Yi6v second)5)(creation_cut early second)=true)by(destruct early,second;vm_compute;reflexivity).
enough(Scan:forall depth q,Yjk(sender_pair second depth)(effect_function(Yi6v second)5)q=true ->Yez(creation_cut early second)e Q q)by exact(Scan _ _ CheckCut).
intros depth;induction depth using lt_wf_ind.
intros stmt Check.
refine(YCA(creation_cut early second)e Q T _(Yqm _ _ Q T(Yi6v second)_ M 5)M(sender_pair second depth)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ga].
2:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
destruct(Yi73 early second site x _ _ At Here)as(w&V&Hw).
exact(Writers Off w args Hw x p ls rt r0 z V(conj Ix Len)Enter Body Fl). }
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(Yi73 early second site x _ _ At Here)as(orig&Ro&Co).
destruct(Yg4 YjM _ _ _ _ _ _ _ _ Root Ro Co)as(w&V&Hw).
refine(Yi72 builder x z(conj Ix Len) (YHO start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)_ _).
2:exact(proj2(Yi71 start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)).
exact(Yi6J start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl). }
unfold YhCV in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(Yi72 builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi70 ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(Yi72 builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi6z ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros q Sp.
destruct(Yi6w _ _ _ Sp)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End Scan.
End QcMP.
Module QcMQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBv Qdl QZ QT QcMG QcMJ QcMK QcML QcMP QoG Qan QaF Qaa Qap Q6b Qql Qsl QQ Qba Qac QQH Qai Qaq QJ QbK QY QN Qkc QG Qak QcMH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi76 input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->YJ site(strlit "get_account")args ->YcR(creation_prefix false)e(sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Here x p ls rt r z At(Ix&Live)Enter Body Fl.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL e ev rec z).
{ refine(Yi4Q input ctxt s0 k lower a u e e ev rec YjM(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi6P start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt' C Root M Fr Gap Ie Idx Target At' Here Enter'). }
split;[exact Iz|].
destruct(Ysk a u e x z YjM(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi6p start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
destruct Live as(Live&Slot&Msg&Links).
destruct(Yi6m ev bs pl rows n bo arr tx log msg fence first builder x c eq_refl Live)as(Ic&Tc).
destruct(Yi6k input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Ic Addr Key Floor Order Body Time)as(Pass&Post&Cells&Linked).
destruct(Yft x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros q B;exact(YKL input ctxt s0 k c z rv q sp lower bs pl rows n bo arr tx log builder msg fence first D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time). }
split.
2:{ refine(conj(eq_trans _ Slot)(conj(eq_trans(Cells 152 ltac:(lia))Msg)(fun H=>Linked(Y9a x c msg eq_refl(Links H))))).
unfold Yl;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact Post|].
refine(Yghw bs tx msg fence first c z ev _(conj(Cells 32 ltac:(lia))_)_ Tc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ X=>X)).
- intros q Top;apply High;lia.
- unfold Yl;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcMQ.
Module Qyh.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QU Qgr Qcb QdK Qe8 QJ QN QG QmN Qak QbQT.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Definition Yi77 {F}(start b:state 64 F):= (forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yja s ->evaluate(Ygk,s)=(None,t) ->Yg2W QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) /\ (forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yae s ->evaluate(Yae,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell).
End Qyh.
Module QcMR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qap QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT QcLW QCO QbdS.
Import QcM8 QbSV QbSU ReachKey Q1c Qab.
End QcMR.
Module QkK.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr QJ QN QG QmN QT Qab QaF.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qzs QbFM QeU QgA Qpf QaH Qbp QaP Qa3 FrameIterationWork QcE Qay Qao QbS QDh Qcm BBCopy Qam QkJ Qap.
Import ListNotations.
  Definition Yi78(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=244 \/w2n op=250) ->forall bs pl rows n bo arr tx log builder msg fence first,Ym3 bs pl rows n bo arr tx log builder msg fence first(dec_clock x) ->Yff(dec_clock x)bs pl rows n bo arr tx log builder msg fence first.
Lemma Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->Yff a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site Ix.
pose proof(proj1(proj1 Ix))as(hp&old&fresh&warm&_&_&Lim&Fit&Tx&Fence&Msg&First&Bs&Ts&_).
destruct(YQH input ctxt s0 k a D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
exact(conj Floor(conj(YfT input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))Ix)).
Qed.
End QkK.
Module Q0n.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT QU Q0X QDc Qav Qap QzY Qf8 QQ QGG Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qac QY QjM Qab Qaj QcLW Qqq QCO QbG1 QbdS.
Import Qad Qai Qan Qba QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY.
Import QKi Qaa Qsl.
Import QcLZ QAu QlI QbSV QzY Qli.
Definition priced_arg op(args:list(exp 64)):=match args with|[Var Local name]=>bool_decide(name=YhS op) |_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(YhS op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Import QcLa Qql QbK QaF QIk Qb1 Qar Qb2 Qg7 Qcf QbF.
Import QcM8 Qpf QIF QcM9 QbZG QbSU QbST QbSS Qsl ReachKey Q1c.
Lemma YQD input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=244 \/op=250) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydu(Yh(Ygd op)))e(Yo5 op)z ->YsM(Yo5 op)z P) ->reached QG.entry_call start(Yh(Ygd op))e ->reached(Ydu(Yh(Ygd op)))e site x ->lower<=clock x -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YJ site f args ->QJ.entry_call x f args p ls rt ->YIq(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
destruct Kind as[->| ->].
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ygaw price_site price_leaf Y6a price_leaf_closed _ _(price_route op Op)e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(Ygb1 op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
destruct(YgAP price_site outside_price(YhS op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr(or_introl eq_refl)_ _ e s _ false(cut_setup op Op)(proj1(price_scan op Op))M(proj1 J)(fun B=>False_ind _(Bool.diff_false_true B))Price eq_refl)as(z&Rz&Rs&_).
refine(Yi5r input ctxt s0 k lower op z s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig(Cb z Rz)Rs _ Tail Low Here En).
intros l ty Enter.
destruct(Yg4 YgI _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(YhS op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YLW s a _ _ _ l ty Call Enter)).
- destruct(price_shapes op Op)as(Closed&Scan).
pose proof(YaR _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YhS op)]).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi4D]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(Ygb1 op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J At Mark)as((_&Ix&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists(ev+n2w 240)%w.
refine(conj Floor(conj Order(conj _(conj eq_refl(or_introl _))))).
{ lazymatch goal with|-Yd5 ?en _ _ _ _ _ _ _ _ _ _ _ _=>exact(YiX x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)end. }
pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
Import QZ QaV.
Lemma Yi79 input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=244 \/op=250) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydu(Yh(Ygd op)))e(Yo5 op)z ->YsM(Yo5 op)z P) ->reached QG.entry_call start(Yh(Ygd op))e ->reached(Ydu(Yh(Ygd op)))e site x ->lower<=clock x -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YJ site f args ->QJ.entry_call x f args p ls rt ->Yi44(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
exact(Yi49 _ bs pl rows n bo arr tx log builder msg fence first(YQD input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fr Floor Order J Cb Reach At Low Kind Here En)).
Qed.
Lemma Yi7A input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->Ygd op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydu(Yh f0))e(Yo5 op)z ->YsM(Yo5 op)z P) ->Ydz Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->forall x p ls rt r z,reached(Ydu(Yh f0))e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL e ev rec z/\Yl z ev 112=Yl x ev 112.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YJb f W Ne Nw)as Kind.
refine(Yi46 input ctxt s0 k lower a u e e ev rec YgI _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi79 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Lemma Yi7B input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->Ygd op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydu(Yh f0))e(Yo5 op)z ->YsM(Yo5 op)z P) ->Ydz Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->YcR(Ydu(Yh f0))e(rjbL e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl.
exact(proj1(Yi7A input ctxt s0 k lower a u e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl)).
Qed.
Theorem Yi7C(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->Ygd op=f0 ->mapped e ->Yj e=Yj(Ya2 s(n2w op)) ->YH ev ->YaE s ev rec ->YZ s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydu(Yh f0))e(Yo5 op)z ->YsM(Yo5 op)z P) ->forall site x args p ls rt,reached(Ydu(Yh f0))e site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y9b rec(set_locals ls(dec_clock x)).
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YgAm s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgAP wcall wcx(YhS op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(YgAM _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi5p op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi5o op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(YgAM _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr).
{ destruct(wmark(YhS op)site)eqn:Mk.
- apply YgAJ in Mk;subst site;destruct Here as(_& <-).
exists(ev+n2w 240)%w;exact(YdFF x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgS0 op e x site args Op M At Here Mk)as(-> & ->).
destruct(Ygaw price_site price_leaf Y6a price_leaf_closed _ _(price_setup_route op Op)z x delegated_warm(proj1 Mz)Rs eq_refl)as(mid&Price&Tail).
destruct(Yi5o op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz price_site Yfa5 price_spine_checked(early_price_check op Op)_ mid Price eq_refl)as(Pm&_).
destruct(Yi5q op _ z mid x(YhS op)ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)Code Price Pm Tail)as(key&Word).
exists key;exact(YdFF x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr&Addr).
pose proof Px as(_&_& (Ex&_) &_).
exact(YgAI _ ev rec ev bs pl rows n bo arr tx log builder msg fence first addr(Ype x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Ex Addr(YgAH s ev rec Sx)).
Qed.
End Q0n.
Module QcMS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT QU QDc Qav Qap QzY Qf8 QQ Qaq QJ QN QcM7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qac QY QjM Qab Qaj QcLW Qak Qqq QCO QbG1 QbdS.
Import Qad Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY.
Import QKi Qaa Qsl.
Import QcLZ QAu QlI QbSV QzY Qli.
Definition priced_arg op(args:list(exp 64)):=match args with|[Var Local name]=>bool_decide(name=YhS op) |_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(YhS op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Import QcLa QaF QIk Qb1 Qar Qb2 Qg7 QbF.
Import QcM8 Qpf QIF QbSU Qsl ReachKey Q1c.
Lemma Y7T input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->Ygd op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in forall z,reached(Ydu(Yh f0))e(Yo5 op)z ->YsM(Yo5 op)z P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P z Rz site x args ls rt R Here Enter en Pen pc l sh v y Ex Body.
subst f0.
pose proof(reached_trans _ _ _ _ _ _ Rz R)as At.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
destruct(price_shapes op Op)as(Closed&Scan).
pose proof(YaR _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YhS op)]).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi4D]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(Ygb1 op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YLW x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached Yz a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
set(inner:=set_locals l(dec_clock en))in*.
exact(Yi5k input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia) (Ype en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen) (YiX x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
End QcMS.
Module QqY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QbSZ Qgd Qgr QaI Qai QJ QN QG QmN Qcf Qaq QT Qab QnU QbSW Qnp QQX Qql QbK QaF QAu QbSR Qah QjM QlI QQ Qac Qq7.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QTa QaH Qbp QaP Qa3 FrameIterationWork QcE Qay Qao QbS QDh Qcm BBCopy Qam QkJ Qb1 Qap.
Import ListNotations.
Import QkK Q0n QbSb Qcj.
Import QcMS.
Import QbD Qj7 Qar Qb1 Qap.
  Definition Yi7D(start:state 64 HostMemory.HostMemory)lower(code:N->Prop) (success:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->N->Prop):=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) ->YZ(dec_clock x) ->code(w2n op) -> ~(exists z,success a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->qbb a ev rec u.
Theorem Yi7E input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi78 start lower ->Ynp start lower ->Yi7D start lower(fun v=>v=244 \/v=250) (YgA9).
Proof.
intros D start U P B AWH.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Lop NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YKi bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YWT x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Lop bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YNW(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(Ya2 a(n2w(w2n op))) ->forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Ygd op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yj e=Yj(Ya2 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7T input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi7B input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2 Cbk Wm Ne Nw Here). }
apply(YgAE input ctxt s0 k lower a u e e ev rec YgI(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi7C a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x0 args p ls rt At0 Here En0). }
destruct(YgAj start a u ev rec(w2n op)Lop(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e f0 Kind Rl Re Fe=>WWcb e f0 Kind Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;exact(NLz Bad)].
Qed.
Theorem Yi7F input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi78 start lower ->Ynp start lower ->YgAQ start lower ->YgA4 start lower.
Proof.
intros D start U P B AWH Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch P2 Arena.
destruct(classic(w2n op=244 \/w2n op=250))as[Lop|NLop].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(fun H=>False_ind _(NLop H))P2 Arena). }
destruct(classic(exists z,YgA9 a z(w2n op) /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(fun _=>Lz)P2 Arena). }
apply(Yg5y start x y u pc Bx Run Ey P2).
exact(Yi7E input ctxt s0 k lower D U P B AWH head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Lop NLz).
Qed.
End QqY.
Module QOk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT QU Q0X QDc Qbg Qav Qap QzY Qf8 Qbs QDV QQ Q34 Q8t Q8Y Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qac QY QjM Qab Qaj QcLW Qak Qqq QCO QbG1 QbdS.
Import Qad Qai Qan Qba QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY.
Import QKi Qaa QaI.
Import QcLZ QbSV QzY Qli.
Import QcLa Qql QbK QaF QIk Qb1 Qar Qb2 Qg7 Qcf QbF.
Import QcM8 Qpf QIF QbSU Qsl ReachKey Q1c.
Import QbdV QuM QzG Qft Qbl QUq QbdU.
Lemma Yi7G op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt: (op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->Ygs mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd5 mid bs pl rows n bo arr tx log builder msg fence first ->YdFX mid ev val ->YddA mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid site x ->YJ site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->YIq(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS. }
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaR _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YW0,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YI _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Ygb3 _ _ _ _(proj1(proj2(YgbB op Op)))Mu R Mark)as(-> & ->).
destruct(YddM g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl) (Ype mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (YiX mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) (YddB mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YZb mid g _ _ eq_refl Placed)Dl(Project 1)Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
destruct(proj2(proj2(YgbB op Op)))as(rest&Eq);rewrite Eq in Here;destruct Here as(_& <-).
refine(Yi4A u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma Yi7H input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in P s ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Ya s(YhS op)(ev+n2w 240)%w ->YsM(YeM op)z P ->reached(YeM op)z(YgbA op)s -> (forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(YhS op)]YjG ls rt ->reached QG.entry_call start YjG(set_locals ls(dec_clock s))) ->reached(YgbA op)s site x ->lower<=clock x ->YJ site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->YIq(set_locals ls0(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya3 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YgbA,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(YiX s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Ygb3 _ _ _ _(proj1(Ygb4 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
exact(Yi4A en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(YjG,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x0 y E;apply(Ype x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(Yas _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdFY en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdFR en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi48 input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi7G op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0 Op(YI _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py) (YiX y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl) (YZb y mid ev rv eq_refl Placed)(YddB y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here Ex)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YT8 input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->reached QG.entry_call start(Yh(Yax op))e ->reached(YeM op)e site x ->lower<=clock x -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YJ site f args ->QJ.entry_call x f args p ls rt ->YIq(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
destruct Kind as[->| ->].
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ygaw price_site price_leaf Y6a price_leaf_closed _ _(proj1(YgbB op Op))e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(YgbH op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
refine(Yi7H input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(Yg4 Yb8 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(YhS op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YLW s a _ _ _ l ty Call Enter)).
- destruct(paid_shapes op Op)as(Closed&Scan).
pose proof(YaR _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YhS op)]).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi4D]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(YgbH op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J At Mark)as((_&Ix&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists(ev+n2w 240)%w.
refine(conj Floor(conj Order(conj _(conj eq_refl(or_introl _))))).
{ lazymatch goal with|-Yd5 ?en _ _ _ _ _ _ _ _ _ _ _ _=>exact(YiX x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)end. }
pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma Yi7I input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->reached QG.entry_call start(Yh(Yax op))e ->reached(YeM op)e site x ->lower<=clock x -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YJ site f args ->QJ.entry_call x f args p ls rt ->Yi44(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
exact(Yi49 _ bs pl rows n bo arr tx log builder msg fence first(YT8 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fr Floor Order J Cb Reach At Low Kind Here En)).
Qed.
Lemma Yi7J input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->Ydz Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->YcR(before_mark Yb8(Yh f0))e(rjbL e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YJb f W Ne Nw)as Kind.
refine(Yi47 input ctxt s0 k lower a u e e ev rec Yb8 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi7I input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QOk.
Module QqQ.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QbSZ Qgd QbSa Qgr QaI Qai QJ QN QG QmN Qaq QT Qab Qnp QQX Qql QbK QaF Qah QQ Qac Qq7.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QTa QeU QgA QaH Qbp QaP Qa3 FrameIterationWork QcE Qay Qao QbS QDh Qcm BBCopy Qam QkJ Qb1 Qap.
Import ListNotations.
Import QkK QbSb Qcj.
Import QbSX BBCall Qbl QzG QUq QOk.
Definition Yi7K(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->forall bs pl rows n bo arr tx log builder msg fence first,Ym3 bs pl rows n bo arr tx log builder msg fence first(dec_clock x) ->Yff(dec_clock x)bs pl rows n bo arr tx log builder msg fence first.
Lemma Yi7L start lower:Yi7K start lower ->Yi78 start lower.
Proof.
intros B head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Lop.
exact(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_intror Lop))).
Qed.
Definition Yi7M {F}(start:state 64 F)lower:=forall s u e ev rec,reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(Ya2 s(n2w 241)) ->YaE s ev rec ->YH ev ->w2n rec+104<=w2n ev ->forall site f args,f=strlit "is_account_alive" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_call))e(rjbL e ev rec)site f args.
Theorem paid_call input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi7K start lower ->Ynp start lower ->bb_ww_callWS start lower ->bb_ww_callGS start lower ->Yi7M start lower ->YgAY start lower ->YgAU start lower.
Proof.
intros D start U P B AWH WS GS Alive Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(N.eq_dec(w2n op)241)as[E241|N241].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun H=>False_ind _(N241 H))P2 Arena). }
destruct(classic(exists z,YgAV a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun _=>Lz)P2 Arena). }
apply(Yg5y start x y u pc Bx Run Ey P2).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yar=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YKi bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YWT x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_introl E241)bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YNW(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match YgAl start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ Body with or_introl ok=>ok|or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgAE input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>WS a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap z p ls rt site args R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YgAF input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>GS a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap z p ls rt site args R Here En)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;exact(Alive a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap site f args Al Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
assert(Op:241=241 \/241=242)by auto.
pose proof(YTd input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
exact(Yi7J input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.
End QqQ.
