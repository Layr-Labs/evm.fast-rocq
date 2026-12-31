From Candidate Require Import ProofBatch0006 ProofBatch0057 ProofBatch0081 ProofBatch0108 ProofBatch0100 ProofBatch0037 ProofBatch0000 ProofBatch0002 ProofBatch0007 ProofBatch0054 ProofBatch0035 ProofBatch0036 ProofBatch0046 ProofBatch0022 ProofBatch0085 ProofBatch0095 ProofBatch0101 ProofBatch0021 ProofBatch0063 ProofBatch0084 ProofBatch0067 ProofBatch0011 ProofBatch0097 ProofBatch0090 ProofBatch0082 ProofBatch0055 ProofBatch0089 ProofBatch0086 ProofBatch0080 ProofBatch0004 ProofBatch0092 ProofBatch0091 ProofBatch0058 ProofBatch0019 ProofBatch0040 ProofBatch0047 ProofBatch0102 ProofBatch0003 ProofBatch0103 ProofBatch0010 ProofBatch0023 ProofBatch0056 ProofBatch0062 ProofBatch0032 ProofBatch0098 ProofBatch0077 ProofBatch0044 ProofBatch0106 ProofBatch0078 ProofBatch0026 ProofBatch0034 ProofBatch0039 ProofBatch0075 ProofBatch0096 ProofBatch0009 ProofBatch0018 ProofBatch0014 ProofBatch0066 ProofBatch0024 ProofBatch0013 ProofBatch0052 ProofBatch0042 ProofBatch0053 ProofBatch0020 ProofBatch0051 ProofBatch0071 ProofBatch0001 ProofBatch0060 ProofBatch0050 ProofBatch0028 ProofBatch0012 ProofBatch0073 ProofBatch0093 ProofBatch0038 ProofBatch0025 ProofBatch0064 ProofBatch0041 ProofBatch0072 ProofBatch0065 ProofBatch0043 ProofBatch0045 ProofBatch0070 ProofBatch0083 ProofBatch0105 ProofBatch0099 ProofBatch0087 ProofBatch0088 ProofBatch0069 ProofBatch0049 ProofBatch0094 ProofBatch0079 ProofBatch0107 ProofBatch0104 ProofBatch0076 ProofBatch0029 ProofBatch0059.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
Module Qbxg.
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
Import QZ QeR QX2 QbxV Q9c QgT QT Qaa Qao QaG QaU QaY QQ QdO Qef Qcp QJ QB8 Qmn QN Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhGx(s t:S)ev rec l r:mapped s ->YH ev ->YE s ev ->Yg1 s ev ->w2n rec+104<=w2n ev ->YlW s ev rec ->YDI t ev rec l -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall p,YhGe ev rec l p ->memory t p=memory s p.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Rest)Bound(Fit&Side)Bank Width Run Flow p Small.
unfold YhGe in Small.
specialize(Side base cap B Cap);unfold YiV,Ybk in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- assert(Same:forall i,i=8 \/i=232 ->Yj t ev i=Yj s ev i).
{ intros i I;unfold Yj;apply(Y0f s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
- destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
unfold Ymu;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
specialize(Bank base cap);rewrite !Same in Bank by auto;specialize(Bank B Cap).
apply(Y0f s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
+unfold Ymu;lia.
+intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YQ9 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq).
now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma YhGy(s t:S)args ev rec l r:mapped s ->YH ev ->Ya6 s ev rec ->w2n rec+104<=w2n ev ->YlW s ev rec ->YDI t ev rec l ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall p,YhGe ev rec l p ->memory t p=memory s p.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bound Bank Place Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YEa s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(YhGx en z ev rec l _ M Fr Ev Stack Bound Bank Place Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(YhGx en z ev rec l _ M Fr Ev Stack Bound Bank Place Width Body eq_refl).
Qed.
End Qbxg.
Module Qbxh.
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
Import QX2 QcC QbWZ QbxV Qbxf QbxU Qbxg Q9c Qbiu QbWW Qat QZ QA9 Qa2 Q7x QC0 Qye Qaa Qao Qql QaE QaY Qbm QQ QWP Qzs Quz QbEC QN QKH Qae QR9 QbxQ QbxT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhGz(s t:S)p ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:let builder:=BuilderKeyBuffer buf in let Good:=fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (p=YA1 \/p=YuQ) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YlW s ev rec ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->return_view t ev rec -> (exists ws item,Yaz s ws item) ->Good s ->Good t.
Proof.
intros builder Good Before After Q M Fr Low Gap Bank Ix Zero Run Flow(z&l&Pz&Slot&Place&Post)Old G.
assert(Shape:p=Seq Ypv(Yz6 p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqs Ypv(Yz6 p)s t r ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(YhGw s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp&top&Step&Saved).
pose proof(YfRB s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as Scratch.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bu:YlW u ev rec).
{ apply(YAb s u ev rec);[|exact Bank].
intros i I;unfold Yj;apply Scratch.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(Yder s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt1(Yz6 p)u t ev rec 1 r(Ydea p Q)Mu Fr(proj1 Iu)Push Flow')as((Et&Ct&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(PlaceT:YDI t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->Yj z ev i=Yj t ev i).
{ intros i I;unfold Yj;apply Post;unfold YhGT;right.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-!K by auto;apply Place. }
assert(High:forall a,YhGe ev rec l a ->memory t a=memory s a).
{ intros a Small;transitivity(memory u a).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YZL 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YZL 1],u)=(r,t))in Push];exact(YhGy u t _ ev rec l r Mu Fr(proj1 Iu)Gap Bu PlaceT Push Flow a Small).
- unfold YhGe in Small;apply Scratch;[lia|].
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;refine(YbP k _(YbL k 8)(Yz6 p)_ u t _(proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
refine(YhGd bs pl rows n bo arr tx log buf address msg fence first lo s t ev hp top Before After(proj1(proj1 Ix))Et _ _ Old(YhGf s t z ev rec l Fr Pz Slot(fun a W=>Post a(or_introl W))High)G).
- destruct Step as[Ptr Hb Al Span BG TG Du Bu0 W].
constructor;[exact Ptr|unfold Yn;rewrite K by(cbn;tauto);exact Hb|exact Al|exact Span|rewrite K by(cbn;tauto);exact BG|rewrite K by(cbn;tauto);exact TG|congruence|congruence|].
intros a A;rewrite Keep;[now apply W|change(w2n hp<=w2n top<=scratchStart)in Span;lia].
- intros k I;rewrite K;[now apply Saved|destruct I as[<-|I];[now left|right;apply in_or_app;now right]].
Qed.
End Qbxh.
Module Qbxi.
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
Import QbWY QbbZ QbWX QC8 QbbU QbbX Q95 Qat Qi5 Qb1 QU QC0 Ql8 Qao QfI QaG Qql QaE Qn2 QQ Quz QXV QeK QN QcI.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Section Result.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis BL:w2n bs+80<=w2n log.
Hypothesis LT:w2n log+YP<=w2n tx.
Lemma YhH0(s u a c:state 64 F)child parent:Yfh bs pl rows n bo arr tx log builder msg fence first s ->YE s child ->mapped u ->Ya u(strlit "child")child ->YH parent ->YE c parent -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->Layout u ->evaluate(Yir,u)=(None,a) ->evaluate(YoL,a)=(None,c) ->Layout a/\Layout c.
Proof.
intros Joint Ch M Name Fr Ac View Cu Roll Account.
injection View as Mem Dom Be.
pose proof(YI _ _ _ _ Roll M)as Ma.
assert(Act:YE a parent).
{ unfold YE;rewrite<-(Y9I a c None _(proj1 Ma)Account);exact Ac. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YE in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:Yfp u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfp;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yid s u bound x Mem Dom Be Ra)(conj(Yid s u bound y Mem Dom Be Rb)Sep)))))). }
pose proof(YgVb start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT u a child bound x y M Name Fc Ru(Yoq s u child msg Mem Links)Roll Cu)as Ca.
pose proof(YgVc start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT a c parent Ma Act Fr Account Ca)as Cc.
exact(conj Ca Cc).
Qed.
Lemma YhH1(u c:state 64 F)child parent previous:mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx u bs tx msg fence first[(parent,previous)] ->YcC u parent previous ->YJV u parent bs pl rows n bo arr tx log builder msg fence first ->Yvf u parent fence ->active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo ->Layout u ->evaluate(Ydl,u)=(None,c) ->Layout c \/YgKr u parent msg.
Proof.
intros M Fr Above Ch Ix Chain Pk Logs Floor(Ready&Safe)Lu Succ.
destruct(classic(YgKr u parent msg))as[Bad|Clear];[now right|left].
pose proof(proj1(proj1 Ix))as A.
refine(YgVh start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb M Fr Above Ch Ix Chain Pk Logs Floor LT _ Succ).
refine(YgVi start u parent bs pl rows n bo arr tx log buf address msg fence first lo kb Lu(Safe parent A)_).
intros ws item Placed Loc Prefix b len q k Alloc Seg;apply NNPP;intro Bad;apply Clear.
assert(High:w2n msg+176<=w2n b).
{ destruct Chain as(owns&_&Del).
destruct Alloc as[D|V];[exact(proj2(Del parent previous(or_introl eq_refl)b len D))|].
destruct V as(l&cap&Slot&Data&Size&Small&Heap&_).
exact(proj1(Ready parent A l b cap Slot Data Size Small Heap)). }
exists ws,item,b,len,q,k;refine(conj(proj1 Prefix)(conj Alloc(conj Seg(conj High(conj _ Bad))))).
destruct(Loc q k Seg)as[(_&End)|OK];[|exact OK].
pose proof Prefix as(_&_&_&hp&os&fs&wm& (_&_&_&BT&TF&FM&_) &_).
exfalso;apply Bad;right;lia.
Qed.
End Result.
End Qbxi.
Module Qbxj.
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
Import QbbT Qmq QcC QFe Qjn QFt QC8 Qat Qi5 Qb1 QHU QT Qa2 QU Qxm Qvk Qao QaE QQ Quz QbDq QaA QN Qap Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Storage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma YhH2(s t:state 64 F)child bound account storage ws item L:let Rows:=fun x=>YbK x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in mapped s ->Ya s(strlit "child")child ->YH child ->Yfp s bound child account storage ->Ybi s child msg ->evaluate(Yir,s)=(None,t) ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Rows s ->Yaz t ws item/\Rows t.
Proof.
intros Rows M Ch Fr Access Links Call C R0.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YXs s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Entry:YbQ en ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ exact(YcT s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C). }
pose proof(YiU s en bound child account storage eq_refl Access)as Ra.
assert(R1:Rows en)by exact(YcW s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl R0).
split.
2:{ refine(YcW last(set_locals(locals s)last)bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl _).
exact(YgVZ en last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L child bound account storage ret M After R1 Name Fr Ra Links Body). }
apply(YpV last(set_locals(locals s)last)ws item);try reflexivity.
pose(O:=Ynh ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YFS en ws item kb bs pl rows n bo arr tx log builder msg fence first Entry)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YaD YF(Yh guestFn_rollback_child_access)en)as(k&Debit).
destruct(YfQJ en last bs tx msg fence first O child bound account storage ret k M Name Fr Ra Links Tables BsR TxR MsgR Body Debit)as(_&Own&Keep&_).
assert(Keys:forall key,FLOOKUP(globals last)key=FLOOKUP(globals en)key).
{ intro key;refine(YbP key _(YbL key 12)_ _ en last _(proj1 M)Body);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(proj1 Entry)as(hp&H&A&Cap&Low&R).
exists hp;split;[unfold Yn;rewrite Keys;exact H|].
refine(conj A(conj Cap(conj Low(YiR en last hp hp ws item R(N.le_refl _) (Keys _)D B _)))).
intros b len a Seg;exact(Keep b len a(or_intror Seg)).
Qed.
End Storage.
End Qbxj.
Module Qbxk.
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
Import Qfk QbWZ QbxV QbxP QbSK QbxU Qbxj Qbiw QC8 Qat Qi5 Qb1 QU QC0 QbQy Qaa Qao QfI QaG Qql QaE QQ Qi0 Quz QN Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Section Result.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis BL:w2n bs+80<=w2n log.
Hypothesis LT:w2n log+YP<=w2n tx.
Let Good:=fun s:state 64 F=>YfW s bs pl rows n bo arr tx log buf address msg fence first lo.
Lemma YhH3(u a c:state 64 F)parent previous:YH parent ->scratchStart<=w2n previous ->YcC u parent previous -> (forall p,scratchStart<=w2n p ->memory a p=memory u p) ->mapped a ->YE a parent ->evaluate(YoL,a)=(None,c) ->Layout a ->Good a ->Good c.
Proof.
intros Fr Low Full High M A Account(ws&item&L&_&_&_&_& (Cache&_) &_)Ga.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Full as(_&_&_&_&_&_&_&_&_&_& (l&_&_&_&Slot&_) &_).
assert(K:forall p,YQz parent previous p ->memory c p=memory a p).
{ intros p W;apply(YNn a c parent None(proj1 M)A Account).
intros i I E;unfold YQz in W;apply(f_equal w2n)in E;cbn in I;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Head:YhGc a c parent).
{ refine(YhGf a c u parent previous l Fr Full Slot _ _).
- intros p W;rewrite K by exact W;rewrite High by(unfold YQz in W;lia);reflexivity.
- intros p W;apply K;unfold YhGe in W;unfold YQz;lia. }
pose proof Cache as(hp&H&Al&Max&_).
pose proof(Y9I a c None)as Key.
assert(Keys:forall k,FLOOKUP(globals c)k=FLOOKUP(globals a)k)by(intro k;exact(Key k(proj1 M)Account)).
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
refine(YhGd bs pl rows n bo arr tx log buf address msg fence first lo a c parent hp hp BL LT A _ _(fun k _=>Keys k) (ex_intro _ ws(ex_intro _ item Cache))Head Ga).
- unfold YE;rewrite Keys;exact A.
- constructor;[exact H|unfold Yn;rewrite Keys;exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys|apply Keys|exact D|exact B|].
intros p Bound;apply(YNn a c parent None(proj1 M)A Account).
intros i I;apply YqX;[exact Fr|cbn in I;lia|change(w2n hp<=scratchStart)in Max;lia].
Qed.
Lemma YhH4(u a:state 64 F)child parent previous bound x y:YH parent ->scratchStart<=w2n previous ->YcC u parent previous -> (forall p,scratchStart<=w2n p ->memory a p=memory u p) ->mapped u ->Ya u(strlit "child")child ->YH child ->Yfp u bound child x y ->Ybi u child msg ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->YE a parent ->evaluate(Yir,u)=(None,a) ->Layout u ->Good u ->Good a.
Proof.
intros Fr Low Full High M Name Fc Ru Links Iu Aa Roll(ws&item&L&_&_&_&_&C&_) ((Logs&Active) &Clear&Capacity).
pose proof(proj1(proj1 Iu))as A.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Full as(_&_&_&_&_&_&_&_&_&_& (l&_&_&_&Slot&_) &_).
assert(Head:YhGc u a parent).
{ refine(YhGf u a u parent previous l Fr Full Slot _ _).
- intros p W;symmetry;apply High;unfold YQz in W;lia.
- intros p W;apply High;unfold YhGe in W;lia. }
destruct Head as(Alloc&Header).
destruct(Ygp2 u a bs pl rows n bo arr tx log builder msg fence first child bound x y M Name Fc Ru Links Roll(proj1(proj1(proj2 Iu))))as(Pres&_).
destruct(YMC u u parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Active parent A))as(R&Rows&Sep).
destruct(YhH2 bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT u a child bound x y ws item R M Name Fc Ru Links Roll C Rows)as(Cache&RowsA).
assert(Id:forall e,YE a e ->e=parent).
{ intros e Ae;unfold YE in Ae,Aa;rewrite Aa in Ae;now injection Ae. }
split;[split|split];intros e Ae;rewrite(Id e Ae).
- intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1&H2&H3).
destruct(Logs parent A v d c H1 H2 H3 Small Heap)as(Floor&owns&Rt&O).
exact(conj Floor(ex_intro _ owns(conj(Pres owns Rt)O))).
- refine(Y5U a parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo R RowsA _).
intros r I b len c k Hit;exact(Sep r I b len c k(Alloc b len Hit)).
- intros(w&q&b&len&c&k&Other&Hit&Rest).
destruct(live_cache_unique a ws item w q Cache Other)as(-> & ->).
apply(Clear parent A);exists ws,item,b,len,c,k;exact(conj(proj1 C)(conj(Alloc b len Hit)Rest)).
- intros v d S0 Data Size;destruct(Header v d 1 S0 Data Size)as(H1&H2&H3).
exact(Capacity parent A v d H1 H2 H3).
Qed.
End Result.
End Qbxk.
Module Qbxl.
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
Import QbWZ Qbxk QC8 Qat Qi5 Qb1 QZ QU QC0 Qao QfI QaG QbI Qql QaE Qn2 QQ Quz QaA QN Qap QUV QcI.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Section Result.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis BL:w2n bs+80<=w2n log.
Hypothesis LT:w2n log+YP<=w2n tx.
Let Good:=fun s:state 64 F=>YfW s bs pl rows n bo arr tx log buf address msg fence first lo.
Lemma YhH5(s u a c:state 64 F)child parent previous:Yfh bs pl rows n bo arr tx log builder msg fence first s ->YE s child ->mapped u ->Ya u(strlit "child")child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Yj u parent 216=Word(n2w 0) ->YcC u parent previous -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->Layout u ->Layout a ->evaluate(Yir,u)=(None,a) ->evaluate(YoL,a)=(None,c) ->Good u ->Good c.
Proof.
intros Joint Ch M Name Fr Low Gap Parent Iu Buf Zero Full View Cu Ca Roll Account Gu.
destruct(YaD YF Yir u)as(k&W).
destruct(Yf5w s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Iu Buf(or_introl Zero)View Roll W)as(_&_&Ia&_&High&_).
injection View as Mem Dom Be.
assert(Keep:forall p,scratchStart<=w2n p ->memory a p=memory u p)by(intros;rewrite Mem;now apply High).
refine(YhH3 start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT u a c parent previous Fr Low Full Keep(YI _ _ _ _ Roll M) (proj1(proj1 Ia))Account Ca _).
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YE in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:Yfp u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfp;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yid s u bound x Mem Dom Be Ra)(conj(Yid s u bound y Mem Dom Be Rb)Sep)))))). }
exact(YhH4 start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT u a child parent previous bound x y Fr Low Full Keep M Name Fc Ru(Yoq s u child msg Mem Links)Iu(proj1(proj1 Ia))Roll Cu Gu).
Qed.
End Result.
End Qbxl.
Module Qbxm.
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
Import QcC Qfk QbSK QbWX QbbX Q95 QbbW Qat QZ Qa2 QU Ql8 QbQy Qnn Qao QfI Qql QaE Qm4 Qey QQ QXV QeK Qbi QN Qar Qau QbAE Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YhH6 {F}(s t:state 64 F)parent:Prop:=forall hp,Yn s hp ->forall b len,YcK t parent b len ->YcK s parent b len \/w2n hp<=w2n b.
Theorem YhH7 {F}(start s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Yer s parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx s bs tx msg fence first[(parent,previous)] ->YcC s parent previous ->YJV s parent bs pl rows n bo arr tx log builder msg fence first ->Yvf s parent fence ->w2n log+YP<=w2n tx ->YgVg start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb ->evaluate(Ydl,s)=(None,t) ->YhH6 s t parent ->packet_live t t parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\ ~YgKr t parent msg.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After(ws&item&L&Work&PW&Placed&Loc&Prefix&Gap&Rows&ItemAway&RowAway)E Growth.
pose proof Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
pose proof(YgVe s t child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor hp old fresh warm(conj Lay(proj2 Ix))E)as Keep.
destruct(Yf66 s t hp M H A Max E)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Keys:forall k,List.In k[strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(YbP k _(YbL k 12)_ _ s t _(proj1 M)E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,Yau(YcK s parent)r ->forall b len a,YV r b len ->YA b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold YA in Cell;split;[lia|].
intros p k Alloc;pose proof(Away p k b len Alloc Seg)as Clear;unfold YU in Clear;lia. }
split.
- refine(Y5U t parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ _).
2:{ intros r Inner b len q k Hit Seg.
destruct(Growth hp H b len Hit)as[Old|New];[exact(RowAway r Inner b len q k Old Seg)|].
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base&Width&Wide&Rep) &_).
right;pose proof(proj2(proj2(YcF s hp _ _ _ _ Rep Base Wide q k Seg)));lia. }
refine(YgVf s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L Rows Lay After Dom Byte _(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))_ Pt Al Span).
+intros k I;apply Keys;cbn in I|-*;tauto.
+intros a[[B|[T|[Msg|(r&b&len&I&S&W)]]]|J].
*apply Early;unfold YA in B;lia.
*apply Early;unfold YA in T;lia.
*apply LK;right;right;now left.
*apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base&Width&Wide&Rep) &_).
exact(Protected r(RowAway r Inner)b len a S W(proj2(proj2(YcF s hp _ _ _ _ Rep Base Wide b len S)))).
*apply Early;unfold YA in J;lia.
- intros(w&q&base0&len0&c&k&Other&Alloc&Seg0&_&_&Bad).
pose proof Cache as(h&H0&_&_&Low&C0).
assert(h=hp)by(unfold Yn in H,H0;rewrite H in H0;injection H0;auto);subst h.
assert(NewCache:Yaz t ws item).
{
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(YiR s t hp top ws item C0(proj1 Span) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
*pose proof Placed as(_&_&_&tab&_&_&_&_&Id&End&_).
pose proof C0 as(_& (_&Slot) &_&Earlier&_).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
apply Early;unfold YA in Cell;lia.
*exact(Protected item ItemAway b len a Seg Cell(proj2(proj2(YlB s hp ws item Low C0 b len(or_intror Seg))))).
}
destruct(live_cache_unique t ws item w q NewCache Other)as(-> & ->).
apply Bad;destruct(Growth hp H base0 len0 Alloc)as[Old|New];[exact(ItemAway base0 len0 c k Old Seg0)|].
right;pose proof(proj2(proj2(YlB s hp ws item Low C0 c k(or_intror Seg0))));lia.
Qed.
End Qbxm.
Module Qbxn.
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
Import QblJ QbWZ QbbZ Qbxm Qbiz QC8 QbbX Q95 Qat QU Ql8 Qao QfI QaG Qql QaE QQ QXV QeK QN Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhH8(start u c:S)child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in let Good:=fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx u bs tx msg fence first[(parent,previous)] ->YcC u parent previous ->YJV u parent bs pl rows n bo arr tx log builder msg fence first ->Yvf u parent fence ->storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->evaluate(Ydl,u)=(None,c) ->YE c parent ->Good u ->~Good c ->exists hp,Yn u hp/\~Ygss u c bs tx msg fence first parent hp.
Proof.
intros builder Good BL LT M Fr Above Ch Ix Chain Pk Logs Floor Lu Succ Et Old Lost.
pose proof(proj1(proj1 Ix))as A.
pose proof Old as((Ready&Safe) &Away&Capacity).
pose proof(Away parent A)as Clear.
assert(Layout:YgVg start u parent bs pl rows n bo arr tx log buf address msg fence first lo kb).
{
refine(YgVi start u parent bs pl rows n bo arr tx log buf address msg fence first lo kb Lu(Safe parent A)_).
intros ws item Placed Loc Prefix b len q k Alloc Seg;apply NNPP;intro Bad;apply Clear.
assert(High:w2n msg+176<=w2n b).
{ destruct Chain as(owns&_&Del).
destruct Alloc as[D|V];[exact(proj2(Del parent previous(or_introl eq_refl)b len D))|].
destruct V as(l&cap&Slot&Data&Size&Small&Heap&_).
exact(proj1(Ready parent A l b cap Slot Data Size Small Heap)). }
exists ws,item,b,len,q,k;refine(conj(proj1 Prefix)(conj Alloc(conj Seg(conj High(conj _ Bad))))).
destruct(Loc q k Seg)as[(_&End)|OK];[|exact OK].
pose proof Prefix as(_&_&_&hp&os&fs&wm& (_&_&_&BT&TF&FM&_) &_).
exfalso;apply Bad;right;lia.
}
pose proof Lu as(_&_&_&_&_&_&_& (_&_&_&hp&_&_&_& (H&_&_&_&_&_&MF&FH&_) &_) &_).
exists hp;split;[exact H|].
intros(Del&Vector);apply Lost.
assert(Growth:YhH6 u c parent).
{ intros h Ptr b len Alloc.
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct Alloc as[D|(l&cap&S0&Data&Size&Small&Heap&Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Vector l b cap S0 Data Size Small)as[(P&B&C)|(New&_)];[left;right;exists l,cap;auto 8|now right]. }
destruct(YhH7 start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb M Fr Above Ch Ix Chain Pk Logs Floor LT Layout Succ Growth)as(Live&Clean).
pose proof(proj1(Ygp6 u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor Succ))as Pres.
assert(Id:forall e,YE c e ->e=parent).
{ intros e Ae;unfold YE in Ae,Et;rewrite Et in Ae;now injection Ae. }
split;[split|split];intros e Ae;rewrite(Id e Ae);[|exact Live|exact Clean|].
- intros l data cap Slot Data Size Small Heap.
destruct(Vector l data cap Slot Data Size Small)as[(A0&B&C)|(New&_&Own)].
+destruct(Ready parent A l data cap A0 B C Small Heap)as(Fit&owns&T&O).
split;[exact Fit|exists owns;exact(conj(Pres owns T)O)].
+split;[lia|exact Own].
- intros l data Slot Data Tiny.
destruct(Vector l data 1 Slot Data Tiny ltac:(change(dimword 64)with 18446744073709551616;lia))as[(A0&B&C)|(_&Impossible&_)];[exact(Capacity parent A l data A0 B C)|lia].
Qed.
End Qbxn.
Module Qbxo.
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
Import QX2 QbxV QbxP QbxU Qbxg Q9c Qbiu QbWW Qat QZ QA9 QC0 Qye Qaa Qao QfI Qql QaY QQ QWP Qzs Quz QbEC QN Qae QR9 QbxQ QbxT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbxV QbxP QbxU Qbxj Qat QU QC0 Qaa Qao QfI QaG Qql QQ Quz QN Qae QbxS Qbxa QbxR Ql8 QbAE Qad.
Import alignment.
Lemma YhH9(u a c:S)parent previous:YH parent ->scratchStart<=w2n previous ->YcC u parent previous -> (forall p,scratchStart<=w2n p ->memory a p=memory u p) ->mapped a ->YE a parent ->evaluate(YoL,a)=(None,c) ->YhGc u c parent.
Proof.
intros Fr Low Full High M A Account.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Full as(_&_&_&_&_&_&_&_&_&_& (l&_&_&_&Slot&_) &_).
assert(K:forall p,YQz parent previous p ->memory c p=memory a p).
{ intros p W;apply(YNn a c parent None(proj1 M)A Account).
intros i I E;unfold YQz in W;apply(f_equal w2n)in E;cbn in I;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YhGf u c u parent previous l Fr Full Slot _ _).
- intros p W;rewrite K by exact W;rewrite High by(unfold YQz in W;lia);reflexivity.
- intros p W;assert(B:YQz parent previous p)by(unfold YhGe in W;unfold YQz;lia).
rewrite K by exact B;apply High;unfold YQz in B;lia.
Qed.
Theorem YhHA(s t:S)p ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in(p=YA1 \/p=YuQ) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YlW s ev rec ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->return_view t ev rec ->YhGc s t ev.
Proof.
intros builder Q M Fr Low Gap Bank Ix Zero Run Flow(z&l&Pz&Slot&Place&Post).
assert(Shape:p=Seq Ypv(Yz6 p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqs Ypv(Yz6 p)s t r ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
pose proof(YfRB s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as Scratch.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bu:YlW u ev rec).
{ apply(YAb s u ev rec);[|exact Bank].
intros i I;unfold Yj;apply Scratch.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(Yder s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(PlaceT:YDI t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->Yj z ev i=Yj t ev i).
{ intros i I;unfold Yj;apply Post;unfold YhGT;right.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-!K by auto;apply Place. }
assert(High:forall a,YhGe ev rec l a ->memory t a=memory s a).
{ intros a Small;transitivity(memory u a).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YZL 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YZL 1],u)=(r,t))in Push];exact(YhGy u t _ ev rec l r Mu Fr(proj1 Iu)Gap Bu PlaceT Push Flow a Small).
- unfold YhGe in Small;apply Scratch;[lia|].
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YhGf s t z ev rec l Fr Pz Slot(fun a W=>Post a(or_introl W))High).
Qed.
Lemma YhHB(s t:S)parent prec hp0 child:mapped s ->YH parent ->w2n child+280<=w2n parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->Yn s hp0 ->w2n hp0<=w2n Yy ->aligned 3 hp0 ->YcC s parent prec ->evaluate(Ydl,s)=(None,t) ->YhGX s t parent hp0.
Proof.
intros M Fr Gap E Ch H Lim Al Full Run.
destruct(Yf66 s t hp0 M H Al Lim Run)as(top&P&_).
exact(YhGY s t parent hp0 top P(YhGl s t parent prec hp0 child M Fr Gap E Ch H Lim Al Full Run)).
Qed.
End Qbxo.
Module Qbxp.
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
Import Qbm7 Qzw QbRd Qt4 Qbxh QbmL QbxT Q9c Q95 QbW Qye Qc1 QbR QK4 QP5 Qzs QXV Qab QrL Qds QdY Qbxi QbWW Qbxl Qbxn QbxR Qbxa Qae Qbm8 QbWZ Qbxk Qat QZ QU Qao QfI QaG QbI Qql QaE Qn2 QQ Quz QN QUV QbxS Qbxo Qnn QlS QeK QaA Qap QbxU Qbxc Qbiv Qbxb.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhHC(u s:S)parent b len:memory s=memory u ->YcK u parent b len ->YcK s parent b len.
Proof. unfold YcK,YeP,Yj;intros E;now rewrite E. Qed.
Theorem YhHD(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop hp:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBB bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaI x child rec((parent,previous)::rest) ->YkO x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg7s bs pl rows n bo arr tx log buf msg fence first s ->YE s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjd s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yl u=Yl(YfL s parent previous) ->Ya u(strlit "child")child -> (p=Yke \/p=YlQ) ->evaluate(p,u)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->Yn s hp ->YhGp s v parent hp bs tx msg fence first.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Which Arm Flow ViewEnd Hp.
pose proof Stack as(Ev&Rc&_);unfold YE in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yaf true::Yi7) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yi7,YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YvS;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yer u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YRH s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(Yjm s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous));unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGM;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcC u parent previous).
{ apply(Yoi s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvf u parent fence)by(unfold Yvf,Yj;rewrite Mem;exact Floor).
pose proof(Ygv8 start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- destruct(Ygv9 s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
intros b len Alloc.
pose proof(proj1(YhHA c v YA1 parent previous o bs pl rows n bo arr tx log buf msg fence first(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd)b len Alloc)as AtC.
destruct(YaD YF Yir u)as(k&W).
destruct(Yf5w s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_&_&Ia&_&High&_).
assert(Keep:forall p,scratchStart<=w2n p ->memory a p=memory u p)by(intros;rewrite Mem;now apply High).
left;apply(YhHC u s parent b len(eq_sym Mem)).
exact(proj1(YhH9 u a c parent previous Fr Low Pu Keep(YI _ _ _ _ Roll Mu) (proj1(proj1 Ia))Account)b len AtC).
- destruct(YgvA head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
intros b len Alloc.
pose proof(proj1(YhHA c v YuQ parent previous o bs pl rows n bo arr tx log buf msg fence first(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd)b len Alloc)as AtC.
destruct(proj1(proj1(proj2 Iu)))as(h&_&_&_&Ptr&Al&Max&_).
assert(Hu:Yn u hp)by(unfold Yn;rewrite Keys by(right;now left);exact Hp).
unfold Yn in Ptr,Hu;rewrite Hu in Ptr;injection Ptr as<-.
assert(R:YhGp u c parent hp bs tx msg fence first).
{ apply YhGq.
- exact(YhHB u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch Hu Max Al Pu Succ).
- exact(YhGo u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ). }
destruct(Ygp0 bs pl rows n bo arr tx log builder msg fence first c v YuQ parent previous o(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow)as(_&_&_&Pass&_).
destruct(YhGr u c v parent hp bs tx msg fence first R Pass b len AtC)as[Old|New];[left|now right].
exact(YhHC u s parent b len(eq_sym Mem)Old).
Qed.
End Return.
End Qbxp.
Module Qbxq.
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
Import QcC Qbm7 Qbj4 Q3W QbOZ Qfk Qzw QbWX Qbge QbQw Q7c QJN Qt4 QbmL Qbgd Q9c Qbiu QXe Qbj7 QbgL Q95 Qbm9 QbW Qat QZ Qaa QfI QaG Qql QQ QK4 QP5 QXV Qab QaS QrL QeK QaQ QN Qds Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YhHE(x en mid u:S)child rec parent previous message rest msg:Ysr x en child rec parent previous(n2w 2)message rest ->YxN x msg ->YkO x en -> (forall a,w2n rec<=w2n a ->Ygjl child a ->memory mid a=memory en a) ->Yl u=Yl(YfL mid parent previous) -> (exists ws item,Yaz x ws item/\Yaz mid ws item) ->YE u parent ->YcC u parent previous -> ~YgKr u parent msg/\Yfyb u.
Proof.
intros(Chain&_&_&Child&Base&R&Gap& (Floor&Roof&_) &Top&_)Clear(Keep&_)Deposit Frame(ws&item&Old&New)Active(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_).
enough(Safe:(YgKr u parent msg \/ ~Yfyb u) ->False).
{ split;[intro O;apply Safe;now left|apply NNPP;intro N;apply Safe;now right]. }
intros Bad;refine(Clear rec parent _ _).
{ exists child,rec,((parent,previous)::rest);split;[exact Chain|now left]. }
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yj u p i=Yj x p i).
{ intros p i H Bound;unfold Yj;rewrite(f_equal(@memory _ _)Frame:memory u=memory mid).
assert(BoundA:w2n previous<=w2n(p+n2w i)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Deposit by(first[apply YMJ;[exact Child|right;lia]|lia]).
apply Keep;change(w2n Yy)with scratchStart;lia. }
assert(Slot:Yj x parent 88=panSem.Word l)by(rewrite<-High by lia;exact L).
destruct Bad as[(w&q&b&len&c&j&Live&Alloc&Rest)|Tiny].
- left;pose proof(YgKq mid mid u parent previous ws item w q eq_refl Frame New Live)as Eq;subst q.
exists ws,item,b,len,c,j;split;[exact Old|split;[|exact Rest]].
destruct Alloc as[T|(l' &z&P&Data&Cap&Small&Heap& ->)].
+left;refine(YC2 x u parent tab b len(eq_trans(eq_sym(High parent 136 ltac:(lia)ltac:(lia)))Tab)_ _ T).
*apply(High parent 136);lia.
*intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
+rewrite L in P;injection P as<-.
right;exists l,z;rewrite<-High by lia;rewrite<-High by lia;rewrite<-High by lia;auto 8.
- right;exists l;split;[exact Slot|].
rewrite<-High by lia;apply NNPP;intro Wide;apply Tiny.
intros e Ev g d P Data;unfold YE in Active,Ev;rewrite Active in Ev;injection Ev as<-.
rewrite L in P;injection P as<-;exact Wide.
Qed.
Definition YhHF(head x:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent prev:Prop:=let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in G x/\Yer x parent prev bs pl rows n bo arr tx log builder msg fence first/\ YlW x parent prev/\Ycx x bs tx msg fence first[(parent,prev)] /\ YcC x parent prev/\YJV x parent bs pl rows n bo arr tx log builder msg fence first/\ Yvf x parent fence/\Ykp x bs tx msg fence first parent/\ ~YgKr x parent msg/\Yfyb x.
Lemma YhHG(start before s mid x:S)head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in YBB bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->YkO before s ->YxN before msg -> (exists ws item,Yaz before ws item/\Yaz s ws item) -> (exists ws item,Yaz s ws item/\Yaz mid ws item) ->mapped s ->mapped mid ->G mid ->YCz mid child rec bs tx msg ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev(n2w 2)message rest -> (forall a,w2n rec<=w2n a ->Ygjl child a ->memory mid a=memory s a) ->YFz s mid bs tx msg fence first -> (forall low,YaK low(globals s) ->YaK low(globals mid)) ->Yl x=Yl(YfL mid parent prev) ->YJm s x parent prev bs tx msg fence first ->YhHF head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent prev.
Proof.
intros G builder Bx Prot Safe(ws&item&Old&New) (w&q&Now&Post)M Mid Gm(St&Bm&Links&Reads)Parked Return High LowCells Grow X Ix0.
destruct(live_cache_unique s ws item w q New Now)as(-> & ->).
pose proof Return as Target.
pose proof(Ygv8 start before s s child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Bx(proj1 Return)Prot eq_refl(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Return)))))))))as Bank.
assert(Domain:memaddrs mid=memaddrs s)by now rewrite(proj2 M),(proj2 Mid).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YE in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YMJ child a Fc(or_intror L)))).
pose proof(Yqa mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg5L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YV5 mid parent).
{ apply(YdeW s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YRH mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yer x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:YlW x parent prev).
{ apply(YAb s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yaf true::Yi7) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfL mid parent prev)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yi7,YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply YvS;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
assert(GrowX:forall low,YaK low(globals s) ->YaK low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(YgpC s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&warm&_&_&Lim&_&_&FM&MF&FH&_).
change(w2n h<=scratchStart)in Lim.
destruct(YfyX x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
refine(conj Gx(conj Ix(conj Rx(conj Cx(conj Px(conj Own(conj Fl(conj Lx _)))))))).
exact(YhHE before s mid x child rec parent prev message rest msg Target Safe Prot High X(ex_intro _ ws(ex_intro _ item(conj Old Post))) (proj1 Ix0)Px).
Qed.
End Qbxq.
Module Qbxr.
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
Import QX2 Qbc9 Qbxq QbxV QbxS QbxQ Qbxo QbxU Qbxg QbxT Q9c Qbiu QbOW Q95 Qat QZ QA9 QU QC0 QXn Ql8 Qaa Qao QaG Qql QQ Qcp QN Q84 Qbc8 Qae QeK QXV Qzw QfI Qbxc Qbxb Qbj2 Qbbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhHH(s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YlW s ev rec ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJG,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->return_view t ev rec ->YhGc s t ev.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow(v&l&Pz&Slot&Place&Post).
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgXd s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yo in Eq by lia;lia. }
pose proof(YAb s x ev rec Slots Bank)as Bk.
assert(Sx:Ya6 x ev rec).
{ split;[unfold YE;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(PlaceT:YDI t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->Yj v ev i=Yj t ev i).
{ intros i I;unfold Yj;apply Post;unfold YhGT;right.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-!K by auto;apply Place. }
assert(High:forall a,YhGe ev rec l a ->memory t a=memory s a).
{ intros a Small;rewrite(f_equal(@memory _ _)End:memory t=memory z).
transitivity(memory x a).
- refine(YhGy x z[Var Local(strlit "av")]ev rec l r Mx Fr Sx Gap Bk _ Push Flow a Small).
unfold YDI in*;unfold Yj in*;rewrite<-(f_equal(@memory _ _)End:memory t=memory z);exact PlaceT.
- apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;unfold YhGe in Small;rewrite Yo in Eq by lia;lia. }
exact(YhGf s t v ev rec l Fr Pz Slot(fun a Q=>Post a(or_introl Q))High).
Qed.
Theorem YhHI(head u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop hp:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->YlW u parent previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycx u bs tx msg fence first[(parent,previous)] ->YcC u parent previous ->YJV u parent bs pl rows n bo arr tx log builder msg fence first ->Yvf u parent fence ->evaluate(YAi,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->Yn u hp ->YhGp u v parent hp bs tx msg fence first.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok ViewEnd Hhp.
pose proof(Y9e u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqs Ydl YJG _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(YfyU head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:YlW c parent previous).
{ apply(YAb u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YBe;cbn in Hit|- *;tauto. }
pose proof(YI _ _ _ _ Succ Mu)as Mc.
destruct(proj1(proj1(proj2 Iu)))as(h&_&_&_&Ptr&Al&Max&_).
unfold Yn in Hhp,Ptr;rewrite Hhp in Ptr;injection Ptr as<-.
intros b len Alloc.
destruct(creation_result c v parent previous o bs tx msg fence first Mc Fr(proj1 Ic)Low Gap Bc(YgVy bs pl rows n bo arr tx log builder msg fence first c(proj1(proj1(proj2 Ic))))Tail Ok)as(((_&_&_&Pass&_) &_) &_).
refine(YhGr u c v parent hp bs tx msg fence first _ Pass b len _).
- apply YhGq.
+exact(YhHB u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch Hhp Max Al Pu Succ).
+exact(YhGo u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu Succ).
- exact(proj1(YhHH c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok ViewEnd)b len Alloc).
Qed.
End Qbxr.
Module Qbxs.
Import QcR QdV.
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
Import HostMemory.
Import asm.
Import extra.
Import Qtn Qbj4 Qbgk QoD Qbsa Qbse Qzw Qbge QbQw QdU Q7c QJN Qbgd Q9c Qbiu QXe QbW Qat QZ QT Qcw Qan Qaa QaG Qql QaE QQ QK4 QP5 Qa9 Qai QJ Qab QaS QrL QaQ QN Qds QG Qa3 Qd2 QbxT Qbxe Qbxp QbxP Qae Qao Qr6 Qad Qbxr Qbxc Qb3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhHJ input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->YcD bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->Yu8 s child rec ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev(n2w 2)message rest ->YRD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->YlW s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->return_view z parent prev ->forall hp,Yn s hp ->w2n hp<=w2n Yy ->YhGp s z parent hp bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow.
destruct(Yh71 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)as(mid&u&last&ChildPay&_&LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YE in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YMJ child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yqa mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg5L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YV5 mid parent).
{ apply(YdeW s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YRH mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfL mid parent prev)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Zero. }
intros LastView hp Hp Cap0.
assert(Vlast:return_view last parent prev).
{ refine(YhGa last z parent prev _ LastView).
intros;rewrite(f_equal memory End:memory last=memory z);reflexivity. }
intros base0 length0 Alloc0.
refine(YhGr s last z parent hp bs tx msg fence first _(Ya3 last z _ _ _ _ _(eq_sym End))base0 length0(YhHC z last parent base0 length0(f_equal memory End)Alloc0)).
refine(YhGv s u last s result parent prev child ew hp bs tx msg fence first Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch Vlast _).
intros p0 x y o Eq Name Which Seen Arm Ok V.
destruct Which as[(Ne&_)|(_& ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yer x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:YlW x parent prev).
{ apply(YAb s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yaf true::Yi7) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfL mid parent prev)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yi7,YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply YvS;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(YgjT s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaK low(globals s) ->YaK low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(YgpC s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&FM&_).
destruct(YfyX x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
destruct(GrowX(w2n hp)(ex_intro _ hp(conj Hp(conj(N.le_refl _)Cap0))))as(h0&Ptr&Bound&_).
intros b len Alloc.
destruct(YhHI head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h0 Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok V Ptr b len Alloc)as[Old|(New&Safe)];[left|right;split;[lia|exact Safe]].
refine(proj1(YhGS s x parent prev Fr Px _)b len Old).
intros a W;rewrite MemX;apply Hi;unfold YQz in W;lia.
Qed.
End Qbxs.
Module Qbxt.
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
Import QbsK Q9c Qbiu Qat Qb1 QZ QT QA9 QVa QU QC0 Qaa Qao QaG QbI Qql Qn2 QQ Quz QaA QN Qap Qa3 QPw QUV QR9 Qbxo QbxT QbxP QbxV QfI QbxU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Theorem YhHK(s u t pre:state 64 HostMemory.HostMemory)child parent previous r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in Yfh bs pl rows n bo arr tx log builder msg fence first s ->YE s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->YlW u parent previous ->Yj u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Yke,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->w2n child+280<=w2n parent ->YcC pre parent previous -> (forall a,YQz parent previous a ->memory u a=memory pre a) ->return_view t parent previous ->YhGc pre t parent.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow Above Full Prev EndView.
assert(Valid:Yy8 u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Yqs Yir _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaD YF Yir u)as(k&W).
destruct(Yf5w s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqs YWw _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqs Yqy _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoL,a)=(None,c)).
{ unfold YoL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydec a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf5e a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yj c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YNn a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YE in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Word:forall q,scratchStart<=w2n q ->YBX parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(YNn a c parent None(proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bc:YlW c parent previous).
{ apply(YAb u c parent previous);[|exact Bank].
intros i J;unfold Yj;apply Word.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
pose proof(YhHA c t YA1 parent previous r bs pl rows n bo arr tx log buf msg fence first(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC End Flow EndView)as(Alloc&Cells).
assert(H:forall p,YQz parent previous p ->memory c p=memory pre p).
{ intros p Band;rewrite Word,Prev by(unfold YQz in Band|-*;try lia;try exact Band;intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
pose proof Full as(_&_&_&_&_&_&_&_&_&_& (l&_&_&_&Slot&_) &_).
destruct(YhGf pre c pre parent previous l Fr Full Slot(fun p Band=>eq_sym(H p Band))ltac:(intros p Band;apply H;unfold YhGe in Band;unfold YQz;lia))as(A0&C0).
split;[intros base0 len I;exact(A0 base0 len(Alloc base0 len I))|].
intros v d cap T1 T2 T3;destruct(Cells v d cap T1 T2 T3)as(E1&E2&E3);exact(C0 v d cap E1 E2 E3).
Qed.
End Qbxt.
Module Qbxu.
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
Import Qbix Qbgk QbsN QbsU Qbge QbQw Q7c Qt4 Qbgd Q9c Qbiu QXe Qat QZ Qaa QaG QbI Qql Qn2 QQ QK4 QP5 Qcp Qab QaQ QN Qa3 QdY QbxS QbxT Qbxe Qbxp QbxP Qae Qao Qr6 Qad Qbxt Qbxc Qb3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhHL(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest:mapped s ->YlW s parent prev ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev(n2w 2)message rest -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Yh6m head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result -> ~YRD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->return_view z parent prev ->forall hp,Yn s hp ->w2n hp<=w2n Yy ->YhGp s z parent hp bs tx msg fence first.
Proof.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&_&Pk&_) (_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YE in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(ChildPay&Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
pose proof(Ygk4 s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YMJ child a Fc(or_intror L)))).
assert(St:Ya6 mid child rec).
{ split;[unfold YE;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygk6 s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YAO s en mid bs tx msg(YzK s en bs tx msg Frame)Replay(YRv s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:Yfh bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqa mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg5L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YE in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YE in E;rewrite A in E;injection E as<-.
exact(Ygk7 s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Ygk7 s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YI _ _ _ _ Pre ltac:(change(mapped(Yl en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YV5 mid parent).
{ apply(YdeW s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YRH mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfL mid parent prev)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160<>panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Flag. }
intros LastView hp Hp Cap0.
assert(Vlast:return_view last parent prev).
{ refine(YhGa last z parent prev _ LastView).
intros;rewrite(f_equal memory End:memory last=memory z);reflexivity. }
intros base0 length0 Alloc0.
refine(YhGr s last z parent hp bs tx msg fence first _(Ya3 last z _ _ _ _ _(eq_sym End))base0 length0(YhHC z last parent base0 length0(f_equal memory End)Alloc0)).
refine(YhGv s u last s result parent prev child ew hp bs tx msg fence first Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch Vlast _).
intros p0 x y o Eq Name Which Seen Arm Ok V.
destruct Which as[(_& ->)|(Ze&_)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yer x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yad x parent).
{ apply(Yjm mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfL mid parent prev));unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:YlW x parent prev).
{ apply(YAb s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yj x parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
assert(H:forall a,YQz parent prev a ->memory x a=memory s a).
{ intros a Band;rewrite MemX;apply Hi;unfold YQz in Band;lia. }
intros b len Alloc;left.
exact(proj1(YhHK mid x y s child parent prev o bs pl rows n bo arr tx log buf msg fence first Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Above Pk H V)b len Alloc).
Qed.
End Qbxu.
Module Qbxv.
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
Import QbxP QbxQ Qye Qaa Qao Qcd Qbz QaG QQ QJ QN QSd Qco.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Example release_writes_checked:Yqk Yjx=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhHM {F}(x s t:state 64 F) (ev rec:word 64)r:mapped x ->YH ev ->YE s ev ->w2n rec+104<=w2n ev ->YxJ x scratchStart(w2n rec) ->evaluate(Ys8,x)=(None,s) ->evaluate(Yjx,s)=(r,t) ->forall p,YhGT ev rec p ->memory t p=memory x p.
Proof.
intros Mx Fe Ev Gap Range Copy Run.
pose proof(YI _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yddk x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yfs Yjx s a).
{ destruct Yax7 as(Calls&Glob&Body).
apply(YCR _ _ _ _ _ _(proj1 M)Ev(YzP _ _ Glob)(Yw9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhB Yjx s a(proj1 M)Safe(Yjx,s)(reached_root _ _)release_writes_checked r t Run). }
intros p H;unfold YhGT,YQz in H;rewrite HK by lia;apply K;right;lia.
Qed.
End Qbxv.
Module Qbxw.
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
Import QbxV QbxS QbxP Qbxv QbxU QbxT QA9 Qag QU Qcl Qcw Qr6 Qye Ql8 Qao QaG QKU QQ Qzs Quz QJ QN QBl QSd QcE Qbxc Qb3 Qbxd.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhHN(en s last origin:S)result parent prev kind hp bs tx msg fence first:mapped s ->YE s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached Qcw.finish_body en Yef s ->YH parent ->w2n prev+104<=w2n parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yef,s)=(Some result,last) ->return_view last parent prev -> (forall p v,(p=Yke \/p=YlQ) ->evaluate(p,s)=(None,v) ->YxJ v scratchStart(w2n prev)) -> (forall p v o,(p=Yke \/p=YlQ) ->evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent prev ->YhGp origin v parent hp bs tx msg fence first) ->YhGp origin last parent hp bs tx msg fence first.
Proof.
intros M A Cur K NC At Fr Gap Result Dispatch View Range Account.
assert(Split:exists t r,evaluate(Yjz,s)=(r,t) /\ ((r=None/\evaluate(Yjx,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yjz Yjx,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yjz,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiI Yjz eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Yni Yjx ltac:(unfold Ym5;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yjz in Run;apply(Yawy _ _ _ _ _ _ G)in Run.
pose proof(YbNZ _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists p,(p=Yke \/p=YlQ) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Yke;now split;[left|].
- exists YlQ;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Arm).
exact(Account p u _ Which Arm Flow View).
- destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(Yni Ys8 ltac:(unfold Ym5;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_&Release&rv& ->)|(E&_)];[|discriminate E].
assert(Ev:YE t parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(Yjz,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
pose proof(YhHM u t last parent prev _(YI _ _ _ _ Pick M)Fr Ev Gap(Range p u Which Arm)Run Release)as Keep.
pose proof(Account p u None Which Arm(or_introl eq_refl) (YhGa u last parent prev Keep View))as O.
destruct View as(z&l&Pz&Slot&Place&Post).
assert(B:YhGc u last parent).
{ refine(YhGf u last z parent prev l Fr Pz Slot(fun a W=>Post a(or_introl W))_).
intros a W;apply Keep;left;unfold YhGe in W;unfold YQz;lia. }
intros b len Alloc.
refine(YhGr origin u last parent hp bs tx msg fence first O _ b len(proj1 B b len Alloc)).
refine(Yfa u t last _ _ _ _ _ _(YhGu _ _ _ _ _ t last parent _(YI _ _ _ _ Prefix M)Fr Ev Release)).
refine(YhGt _ _ _ _ _ u t parent prev Gap Fr(YI _ _ _ _ Pick M)_(Range p u Which Arm)Run).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qbxw.
Module Qbxx.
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
Import Qbm7 QbxC Qbxw Qbxp QbxS Qzw QbRd Qt4 QbxT QXe Qcw QaE QQ QbRh QN Qae Qbxc Qb3.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YhHO(start head x en z:S)child rec parent prev kind message rest result cell dir floor packet stop hp:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBB bs pl rows n bo arr tx log buf address msg fence first lo start x ->Ysr x en child rec parent prev kind message rest ->YkO x en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped en ->G en ->Yg7s bs pl rows n bo arr tx log buf msg fence first en ->kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(Qcw.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->return_view z parent prev ->Yn en hp ->YhGp en z parent hp bs tx msg fence first.
Proof.
intros G Bx(Chain&Link&NZ&Child&Low&Gap&Ahead&Fr&Room&Act&Cur&LinkEn)H Before After M Ge Entry Other Pl Bo Run Flow View Hp.
assert(Ok:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg83 en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)as(u&last&Site&Ev&Rc&Ch&K&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Vlast:return_view last parent prev).
{ refine(YhGa last z parent prev _ View).
intros;rewrite(f_equal memory End:memory last=memory z);reflexivity. }
assert(Orig:YhGp en last parent hp bs tx msg fence first).
{ refine(YhHN en u last en result parent prev kind hp bs tx msg fence first Mu Ev Rc K Other Site Fr Room Flow Dispatch Vlast _ _).
- intros p v Which Arm.
exact(YhG0 head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm ViewArm.
exact(YhHD bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop hp Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm ViewArm Hp). }
intros b len Alloc;refine(YhGr en last z parent hp bs tx msg fence first Orig(Ya3 last z _ _ _ _ _(eq_sym End))b len _);exact(YhHC z last parent b len(f_equal memory End)Alloc).
Qed.
End Return.
End Qbxx.
Module Qbxy.
Import QcR QdV.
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
Import HostMemory.
Import asm.
Import extra.
Import QbsI QbsU QLn Qbgk QoD Qzw Qbge QdU Qt4 Q9c QXe QcM QZ QT Qcw Qan Qaa QaG QaE QQ Qa9 Qai QJ QN QG Qd2 Qad Qbxs Qbxu Qbxx Qbm7 QbRd QbxT Qae Qbxc Qb3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhHP input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->YbX start before ->YkO before s ->YfV before s tx msg ->Ycc before s bs tx msg fence first ->YcD bs tx msg fence first before child ->Yj before child 112=panSem.Word message ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev(n2w 2)message rest ->YRD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->YlW s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->return_view z parent prev ->forall hp,Yn s hp ->w2n hp<=w2n Yy ->YhGp s z parent hp bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow LastView hp Hp Cap.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YE in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yj s child i=Yj before child i).
{ intros i Small;unfold Yj;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia. }
assert(LocS:YcD bs tx msg fence first s child).
{ refine(Yggx bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
refine(YhHJ input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow LastView hp Hp Cap).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
Theorem YhHQ input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->YbX start before ->YkO before s ->YfV before s tx msg ->Ycc before s bs tx msg fence first -> (kind=n2w 2 ->YcD bs tx msg fence first before child/\Yj before child 112=panSem.Word message) ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev kind message rest ->mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->evaluate(finish_body,s)=(Some result,z) ->YlW s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YBB bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->return_view z parent prev ->forall hp,Yn s hp ->w2n hp<=w2n Yy ->YhGp s z parent hp bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow Boundary View hp Hp Cap.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ refine(YhHO bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head before s z child rec parent prev kind message rest result cell dir floor packet stop hp Boundary Return Protection Before After M Gs _ Other Pl Bo Run Flow View Hp).
destruct Parked as(J&e&r&p&pr&tag&m&Stack&Link&Fields).
pose proof Return as(_&_&_&_&_&_&_&_&_&A&R&EnLink).
pose proof Stack as(Ev&Cur&_);unfold YE in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite R in Cur;injection Cur as<-.
pose proof Link as(_&_&P16&_);rewrite(proj1(proj2(proj2 EnLink)))in P16;injection P16 as<-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))]. }
destruct(classic(YRD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target&Msg).
exact(YhHP input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Target Msg Parked Return Normal Room Pl Bo Flow View hp Hp Cap).
- pose proof Return as(Chain&_&_&_&Lo&_).
destruct(Yh6L start before s child rec _ Bank Chain Lo Protection)as(Cs&Geo).
refine(YhHL before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest M Room Parked Return Flow _ Fail View hp Hp Cap).
exact(Yh6n head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End Qbxy.
Module Qbxz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbYm QbxS Qt4 QXe Qbd Q3U QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma YhHR(start x en z:S)child rec parent prev kind message rest bs tx msg fence first hp:Yv6 start x bs tx msg fence first ->Ysr x en child rec parent prev kind message rest ->YkO x en ->Yn x hp ->w2n hp<=w2n Yy -> (forall h,Yn en h ->YhGX en z parent h) ->YhGX x z parent hp.
Proof.
intros((_&X) &_) (Chain&_&_&_&_&_&_&Fr&_) (High&_&_&Floor)H Bound Origin.
destruct(X child rec _ Chain)as((l&_& (_&Tail&_) &_) &_).
destruct(Floor(w2n hp) (ex_intro _ hp(conj H(conj(N.le_refl _)Bound))))as(h&Ptr&Le&_).
intros b len Alloc;destruct(Origin h Ptr b len Alloc)as[Old|New];[left|right;lia].
refine(YgQl x en parent prev Fr(Tail parent prev(or_introl eq_refl))_ b len Old).
intros p _ W;exact(High p W).
Qed.
End Qbxz.
Module Qby0.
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
Import Qbs3 QbY3 QoD Qzw Qt4 Qbgd QXe QcM QgB Qcw Ql3 Qcn FrameIterationWork Qa5 QaE QaR QQ QbF QJ Qab QN.
Import Qge Qbm7 QbxT QbxS QbsE Qbvr Qbfw Q3U Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhHS(x y:S)hp j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbX start x ->Yv6 start x bs tx msg fence first ->YBB bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start y ->YeW bs tx msg fence first x ->Ysp x ->Yn x hp ->Yh68 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->YbE(dec_clock x)y j -> (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq mid Yf8 ep ->Yl en=Yl ep ->reached Yf8 ep Qcw.finish_body en ->mapped en ->G en ->YkO x en ->Ysr x en child rec p r kind m tail ->evaluate(Qcw.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->return_view z p r ->YhGX x z p hp) ->Ysp y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Old Heap Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YyH bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf17 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(Yps x mid en(Ynk x mid Eq) (Yps mid ep en Prot(Ynk ep en Same)))as Protection.
destruct(Y0n start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcw.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (Yl y=Yl z \/exists h u,Yl h=Yl z/\ evaluate(YxA,h)=(None,u) /\Yl y=Yl u) ->Ysp y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
assert(View:return_view z p r).
{ refine(YhGb start y z bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Next _ p r(proj1 Exit) (proj1(proj2 Exit))).
destruct Suffix as[EndZ|(h&u&H&Catch&U)];[now left|right].
exists h,u;refine(conj _(conj H(conj Catch U))).
change(mapped(Yl h));rewrite H;exact(YI _ _ _ _ Call Me). }
exact(YhGZ start x en z y child rec p r tail bs tx msg fence first hp Full(proj1(proj1 Next)) (proj1 Parent)Protection Read Old Heap Small(YI _ _ _ _ Call Me)Suffix Exit(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow View)). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qby0.
Module Qby1.
Import QcR QdV.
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
Import HostMemory.
Import asm.
Import extra.
Import QLn Qbm7 QbsE Qbbq Qbjw Qbsi QoD Qzw Qbfw Qt4 QT Qan FrameIterationWork QaE QQ Qa9 Qac Qai QJ QY QN QG Qd2.
Import Qbsj Qbxy Qbxz Qby0 Qbvr Qcn Qa5 QaR Qae Qbxc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhHT input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YBB bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->YeW bs tx msg fence first pre ->w2n msg+176<=scratchStart ->Ysp pre ->YBB bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start post ->evaluate(YR,dec_clock pre)=(None,post) ->Yan Yaq post=true ->YbE(dec_clock pre)post j ->Ysp post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Old Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh76 input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
destruct(proj1(proj1(proj1 Joint)))as(hp&o&f&w&Ptr&_&Cap&_).
refine(YhHS start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post hp j Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Next Ready Old Ptr Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow View.
refine(YhHR start pre en z child rec parent prev kind message rest bs tx msg fence first hp(proj1 Sep)Return Protection Ptr Cap _).
intros h H.
destruct(Yh75 bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop child rec parent prev kind message rest Mp(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(YgqQ bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site) (YyH bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(Yhg pre mid en tx msg(YgP pre mid tx msg X) (Yhg mid ep en tx msg Restore(YgP ep en tx msg Same)))as Calls.
apply(YhGs en z parent h bs tx msg fence first).
refine(YhHQ input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind D Map Base Sys(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary View h H _).
2:{ destruct(proj1(proj1(proj1(proj1 Entry))))as(h0&_&_&_&H0&_&Limit&_);unfold Yn in H,H0;rewrite H in H0;injection H0 as<-;exact Limit. }
intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgWV pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qby1.
Module Qby2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qg7 QaD QaHI QAM QaXQ Qb2 Qc8 Qb7 QbX QZ QT Qag QU QaNK QaVD QaVK Qby Qaw Qan Qaa Qah QafT QaJ Qa8 Qb1w QaVJ QaUn Qb1q QaXB Qbg Qbo QaHf QaHi QaUs QdV QaUx Qcm QaX QbE Qkj QaUp QaUo QQ Qac Qai Qec Qb6A QaZ Qaf QaZA QaHk QJ QaS QaYt Qj3 QN QaWB QaVL QaYu QaWC QaVs QaVt QaWD QgC QG Qae QaI1 QhV Qaz Q8I Qas Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Definition Y3s {F}(start:state 64 F)(si:word 64):=exists d hp,reached QG.entry_call start YgX d/\Yn d hp/\w2n hp<=w2n si.
Local Lemma setup_key_workspace input ctxt s0 k d c p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgX d ->evaluate(YgX,d)=(None,c) ->reached Yom c p u ->Yd7 p=true ->exists si pl fin key b,Y3s start si/\reached attempt_body b p u/\mapped b/\YaK(w2n fin)(globals b) /\ Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\ FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\Ycvs(memory b)pl/\Yche b pl fin/\Y7 b/\Yb5 b Yc2 Yc1 YG/\ (exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\ (exists n m,Yj b si 48=Word(n2w n) /\n<1073741824/\Yj b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ychx input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
destruct(YcgO input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yn in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaK(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Yci4 c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaj _ _ Post Yom c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YcgR h t si root(Yac root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac root(n2w 32)));lia)ltac:(rewrite Mem;apply(YcgP _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3N input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaK(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YcgT h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yab _ _ _ D).
destruct(Ycgh start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc39 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yo in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAJ si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yac si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YyN _ _ _ _ Hash));exact Sih).
pose proof(YI _ _ _ _ Hash Mh)as Mt.
destruct(YciK _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split.
{ exists d,base;split;[exact At|split;[exact Hp|lia]]. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YcgT h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(Ycvu input ctxt s0 k d c base D At Dec Hp)as Slice;apply(Ycvv(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yo by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(Ychf c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y7,YaH in*;rewrite Gb;exact AtArena|split;[unfold Yb5 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcEy start d YgX M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(YgX,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yaj _ _(proj1 mpt_scratch_checks)Yom c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+destruct(Ycgu input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ycgu input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yj in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yo;pose proof(w2n_lt fin);lia);auto.
Qed.
Local Lemma initialized_setup_key_workspace input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB u ->exists si pl(fin bs:word 64),Y3s start si/\Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\ w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n fin/\YaK(w2n fin)(globals u) /\Ycvs(memory u)pl/\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yd7 YeB=true)by reflexivity.
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Yci3 HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(setup_key_workspace input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(YckQ b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Yse v(w2n fin)Yc2 Yc1 out)by(unfold Yse;change(Yse b(w2n fin)Yc2 Yc1 out);unfold Yse;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YckS v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycl4 h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yo by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yo by lia;lia).
destruct(Ycl5 db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycvy z u _ Mz Fz Rz)as(bs&Bstate&Bfloor).
destruct(Ycl6 z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Ycl7 last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(Ycvv(memory b)(memory u)pl Slice);intros off[->| ->];apply Keep;rewrite Yo by lia;lia.
Qed.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import extra.
Import SourceSemantics.
Local Lemma prior_input_slot {F} (start:state 64 F)ds mark base goal t si:unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=Yi ->reached QG.entry_call start goal t ->Ya t(strlit "si")si ->exists b,reached QG.entry_call start base b/\Ya b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(YeO _ _ _ _ _ _ U C Hit)as(b&R&Steps).
exists b;split;[exact R|];unfold Ya in Si|-*;rewrite<- (YmY _ _ _ _ _ _ _ U Frame(YJ _ _ C _ _ R)Steps);exact Si.
Qed.
Theorem YhHU input ctxt s0 k s si:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yno s ->Ya s(strlit "si")si ->Y3s start si.
Proof.
intros D start R S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1(proj2 count_validation_path))eq_refl C R S)as(v&V&Sv).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1 allocated_hash_route)eq_refl C V Sv)as(a&A&Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h&H&Sh).
destruct(YeO _ _ _ _ _ _(proj1 header_scan_checked)C H)as(st&Reach&Route).
destruct(Yco1 input ctxt s0 k st D Reach)as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YJ _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&_&_&_&_&Loc).
destruct(initialized_setup_key_workspace input ctxt s0 k st D Reach)as(ptr&pl&last&bs&Digit&Ptr&Rest).
unfold Ya in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as<-;exact Digit.
Qed.
Local Lemma execute_si_key_order input ctxt s0 k t si:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yzg t ->Ya t(strlit "si")si ->Y3s start si.
Proof.
intros D start Root S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_&U&Ch&SlotCheck).
destruct(YeO _ _ _ _ _ _ U C Root)as(s&Site&Path).
assert(MsCode:code s=Yi)by exact(YJ _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y4N)Yox s Yzg t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(Yaum,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y4N(YkW "execute_block")Yaul Yzg)by(exact(proj2(proj2 U))).
rewrite(YmY _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode)Rest0),(Yauj _ _ _ _ _ Alloc);reflexivity. }
unfold Ya in S;rewrite SiT in S.
destruct(YeO _ _ _ _ _ _(proj1 count_validation_path)C Site)as(v&At&q&endp& [= <-] &Edge&_& <-).
assert(Normal:evaluate(YIN,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(YbM _ _ _ _ _ Normal Logic.I)as(_&_&_&_&_&mid&_&_&_&_& ->).
exact(YhHU input ctxt s0 k v si D At S).
Qed.
Theorem YhHV input ctxt s0 k lower out pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->lower<=clock out ->Ya out(strlit "pl")pl ->w2n YG<=w2n pl/\Y3s start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeO _ _ _ _ _ _(proj1 count_read_path) (proj1 M)Root)as(en&Entry&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
assert(Path:reached Yi5 en Yas v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(YehN input ctxt s0 k en lower D U P ltac:(pose proof(Yay _ _ _ _ Path);lia)Entry)as(si&p&bs&_&_&Si&Sponge&Gap&Obj&_).
destruct(ProofBatch0075.Qb1w.timed_execute_caller start en M Entry)as(c&Call&Time&G&Mem&Slots&Same).
destruct(YeO _ _ _ _ start c(proj1 execute_from_setup)(proj1 M)Call)as(z&Z&q&endp& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:Ya c(strlit "si")si)by(unfold Ya in Si|-*;rewrite<-Same;exact Si).
pose proof(execute_si_key_order input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yhi _ _ _ V)as(w& ->);destruct(YMu en(strlit "si")0 w V)as(ptr&B&W);unfold Ya in B;rewrite Si in B;injection B as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
unfold Ya in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as<-.
split;[lia|].
destruct Digit as(d&hp&AtD&Hp&Le);exists d,hp;split;[exact AtD|split;[exact Hp|lia]].
Qed.
Local Opaque evaluate Yi guestAst.
Theorem YhHW input ctxt s0 k b lower pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->w2n YG<=w2n pl/\Y3s start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct beacon_payload_route as(Route&Slot).
destruct(YeO _ _ _ _ start b Route(proj1 M)At)as(out&Visit&Path).
pose proof(YLO _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(YhHV input ctxt s0 k lower out pl D U P Visit).
- pose proof(Yay _ _ _ _(YdG _ _ _ _ _ Path));lia.
- unfold Ya in*;rewrite<-Keep;exact Pl.
Qed.
End Qby2.
Module Qby3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QbdZ Q4j QT Qag QQT Qao QQ QbF Qab QN Qld QbW Qew.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf true;Yaf false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") ||bool_decide(key=strlit "ts")then YeWe else YhK.
Local Example stable_keys:forallb(fun key=>forallb(Qag.entry_ok key(allowed key))(functions guestAst) &&keeps_key key(allowed key)Ybm)stable=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhHX(s t:S)r:mapped s ->evaluate(Ybm,s)=(r,t) ->forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf true;Yaf false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Run key I.
pose proof(proj1(forallb_forall _ _)stable_keys key I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yap _ _ Closed(Ybm,s)(proj1 M)Checked _ _ Run).
Qed.
End Qby3.
Module Qby4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZY QbWV Qat QT QU QbFB QaF QfE QaU QbF8 QQ Qbd QaA QJ Qab QgM QN Qap Qzw Qt4 Qjv QbHP QbHn.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhHY(s u:S)op bs pl rows n bo arr tx log builder msg fence first:let Q:=Yuv bs pl rows n bo arr tx log builder msg fence first in mapped s -> ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) -> (forall h t r,reached Yz s(Yh(Yax op))h ->Yl h=Yl s ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t) ->Q u.
Proof.
intros Q M K Fetch Call Step.
destruct(YaD YF Yz s)as(j&W).
pose proof(Yix _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgS s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfXi _ s _ z op rv C Cen Hop DL Run)|exact(YfXQ _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(Y39 bs pl rows n bo arr tx log builder msg fence first t(set_locals(locals s)z)Fin(Step h t _ At En Hr I(fun _ _=>Fin))).
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfXj _ s _ z op exn C Cen Hop DL Run)|exact(YfXR _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
pose proof(Y39 bs pl rows n bo arr tx log builder msg fence first t z Fin(Step h t _ At En Hr eq_refl ltac:(intros;discriminate)))as(Ix&Warm).
pose proof(YI _(YaY s(n2w op))_ _ Run M)as Mz.
split;[|exact(YfdU s z u exn bs pl rows n bo arr tx log builder msg fence first Mz Warm Handler)].
destruct Warm as(ev&rec&a&b&Fr&Lo&Gap&St&_).
refine(proj1(Yfcz s z u exn bs pl rows n bo arr tx log builder msg fence first Mz(conj Ix _)Handler)).
exists ev,rec;auto.
Qed.
End Qby4.
Module Qby5.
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
Import alignment.
Import list.
Import extra.
Import Parameters.
Import Qbq Qb8V QoF QxO Qag Qav QbGt QaxP Qbo QQ Qaq QJ QaS QaxO Qj3 QN QG Qlq QuT Qas.
Open Scope N_scope.
Local Example header_kept:keeps_key header_key(sallow header_key)YE7=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YhHZ {F}(s t u:state 64 F)p:mapped s ->Y7 s ->evaluate(YSt,s)=(None,t) ->reached YE7 t p u ->YSm p=true ->exists hdr,FLOOKUP(globals u)header_key=Some(ValWord hdr) /\YaK(w2n hdr+96)(globals u).
Proof.
intros M A Run At Mark;destruct(YfcJ s t M A Run)as(key&hp&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;split.
- rewrite(proj2(Yaj _ _(YHy header_key 96(or_intror(or_intror(or_introl eq_refl))))_ _ _ _ Ct header_kept At));exact K.
- refine(YnV YE7 t(w2n key+96)Ct _ YSm(proj2 input_key_marks)Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaS _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Lemma YhHa {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YSm Y3y a&&arena_check YzW a)xs=true ->mapped e ->Y7 e ->YSm p=true ->reached(YRz xs)e p u ->exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaK(w2n key+96)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(Yeze YSt YE7 e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
exact(YhHZ e t u p M A Run R Mark).
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(Yeze a(YRz rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
exact(IH mid Rest(YI _ _ _ _ Run M)(YvQ YzW YJD _ Good e mid None M A Run Logic.I)Mark R).
Qed.
Theorem YhHb {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YSm p=true ->reached QG.entry_call start p u ->exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaK(w2n key+96)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq Ygu(YRz Y94))en p u)in Tail.
destruct(Yeze Ygu _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
exact(YhHa Y94 mid u p ltac:(vm_compute;reflexivity)(YI _ _ _ _ Mem M)(YyQ en mid M Base Mem)Mark Rest).
Qed.
End Qby5.
Module Qby6.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb8V QtD QoF QT Qag QbG8 Qav Qan Qcg QbH Qke QbGA QQ Qfa Qfm Qut QaZ Qaf Qaq QJ QaS QlJ QN Qlq QuT Qgj Qae.
Open Scope N_scope.
Import panLang.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import alignment.
Local Definition before_ripe:=fst(split_sequence 6 YE8).
Local Definition from_ripe:=snd(split_sequence 6 YE8).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "ripemd160_init")|_=>false end.
Local Example late_checks:forallb(YaG YSm YRo)(functions guestAst)=true/\ init_spine YSm YRo 6 YE8=true/\ init_spine YSm YRo 2 from_ripe=true/\ forallb(YaG ripe_mark writer_family)(functions guestAst)=true/\ forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)YYn=true/\ excludes_site YmN YmT after_blake=true/\ check_marks[]after_blake=true/\Yg2 after_blake=true/\ forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 Yp4)) && (snd gc<=?w2n YG))YYn=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Theorem YhHc {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase -> (forall key span,In(key,span)YYn ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->YSm p=true ->reached Yp4 s p u ->exists hp,Yn u hp/\YHS u(w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed&First&Next&Ripe&Keeps&NoInit&Marks&Pure&Old).
change(reached(Yh guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(Yeze Ygu _ s u p(proj1 M)eq_refl Mark Path)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M)as Ma.
destruct(Yeze Yne _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(Yeze YnI _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwq s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(YI _ _ _ _ Sponge Mb))as Cc.
destruct(Ybd1 _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d&Before&T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(YcRV 6 YE8 c d Before)as ToD.
pose proof(YJ _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem&Early&Mk&Wr).
assert(Heap:YaK(w2n YG)(globals d)).
{ refine(YnV YE8 c(w2n YG)Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(YaS _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex. }
destruct Heap as(hd&Ptr&Low&High).
assert(Members:forall key span,In(key,span)YYn ->In(key,span)statT).
{ unfold YYn,statT;cbn[In];tauto. }
assert(Initial:YHS d(w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K&Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 Yp4),s)=(None,d))by exact(join_none _ _ _ _ _ Mem(join_none _ _ _ _ _ Sha(join_none _ _ _ _ _ Sponge Before))).
rewrite(Yap _ _(YHy _ _(Members _ _ I)) (fst(split_sequence 9 Yp4),s) (proj1 M)K _ _ Run)in G;cbn[snd]in G;rewrite(Zero _ _ I)in G.
injection G as<-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(Ybd1 _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e&Both&Tail).
change(evaluate(Seq Yfa5(Seq Yfa6 panLang.Skip),d)=(None,e))in Both.
destruct(Ya1 _ _ _ _ Both)as(mid&R&Rest).
destruct(Ya1 _ _ _ _ Rest)as(last&B&Stop).
rewrite evaluate_eqn in Stop;injection Stop as<-.
destruct(Yfa9 d mid last hd CodeD Ptr High Initial R B)as(he&Pe& (_&Max) &Rooms).
pose proof(YJ from_ripe d CodeD _ _(YcRV 2 from_ripe d last Both))as Ce.
assert(End:YaK(w2n he)(globals u)).
{ refine(YnV after_blake last(w2n he)Ce _ YSm(proj2 input_key_marks)Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(YaS _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp&Q&Le&_);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(Yaj _ _(YHy _ _(Members _ _ I))after_blake last p u Ce(proj1(forallb_forall _ _)Keeps(key,span)I)Tail))in G.
exact(N.le_trans _ _ _(Rooms key span v I G)Le).
Qed.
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
Import alignment.
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import Qkj QT Qag QbG8 Qaw Qah Qbo Qlh Qrl QbGA QQ Qaf QJ QN QG QuT Qae.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YhHd input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YgX u ->exists hp,Yn u hp/\YHS u(w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in*.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(Yab _ _ _ D).
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)YYn ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold YYn in I;unfold statT;cbn[List.In]in*;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(Ybeg key(n2w 0)guestAst _ _ false(fun Bad=>False_rect _(Bool.diff_false_true Bad))D(proj1(proj1(andb_true_iff _ _)Check))). }
destruct(YhHc entry u YgX M Base Zero eq_refl Tail)as(q&Hq&Room).
exists q;auto.
Qed.
End Qby6.
Module Qby7.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import words.
Import panProps.
Import Qav QaI QG.
Import asm.
Import QbJ QhK QaN QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaI QG.
Import asm.
Import QbJ QhK QaN QbE Qav Qdt QaX Qbo.
Import QKQ Qb8V Qkj.
Definition sys_bad:=[strlit "main"].
Definition sys_allowed f:=negb(existsb(fun g=>bool_decide(f=g))sys_bad).
Example sys_closed:forallb(YaG YSm sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Strategy opaque[sys_allowed].
Fixpoint rel_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with|[],panLang.Call(Some(_,Some(_,(_,q))))f _=>YSm p&&sys_allowed f&&excludes_site YSm sys_allowed q|seq_first::r,Seq a b=>negb(YSm p) &&excludes_site YSm sys_allowed b&&rel_check r a|seq_second::r,Seq a b=>negb(YSm p) &&excludes_site YSm sys_allowed a&&rel_check r b|declaration_tail::r,Dec _ _ _ b=>negb(YSm p) &&rel_check r b|binding_tail::r,DecCall _ _ f _ b=>negb(YSm p) &&sys_allowed f&&rel_check r b|_,_=>false end.
Theorem rel_sound {F} ds:forall p(s w:state 64 F)q,rel_check ds p=true ->code s=Yi ->reached p s q w ->YSm q=true ->follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[rel_check]in Chk;try discriminate Chk.
repeat match type of Chk with context[match ?v with _=>_ end]=>is_var v;destruct v;try discriminate Chk end.
repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end.
destruct(Ya4 _ _ _ _ R)as[(-> & ->)|(a&t&Step&More)];[split;reflexivity|exfalso].
pose proof(YfB _ _ _ _ C Step)as Ct.
inversion Step;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(YaS _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence.
+match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaS _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(Ya4 _ _ _ _ R)as[(<- & <-)|(a&t&Step&More)].
{ exfalso;destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];repeat match type of Chk with(_&&_)%bool=true=>apply andb_true_iff in Chk as[Chk _]end;apply negb_true_iff in Chk;congruence. }
pose proof(YfB _ _ _ _ C Step)as Ct.
destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end;inversion Step;subst;try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;pose proof(YaS _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence end);try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaS _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Definition sys_route_edges:=List.app(spine_route(fun p=>match p with Seq a _=>YSm a|_=>false end)(Yh guestFn_main)) [seq_first].
Example sys_route_checked:rel_check sys_route_edges(Yh guestFn_main)=true/\ route_distinct sys_route_edges(Yh guestFn_main)=true/\YSm YgX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem YhHe {F}(sys w1 w2:state 64 F):code sys=Yi ->reached(Yh guestFn_main)sys YgX w1 ->reached(Yh guestFn_main)sys YgX w2 ->w1=w2.
Proof.
intros C R1 R2;destruct sys_route_checked as(Chk&Dst&Mk).
exact(Yecg _ _ _ _ _ _ C Dst(rel_sound _ _ _ _ _ Chk C R1 Mk)(rel_sound _ _ _ _ _ Chk C R2 Mk)).
Qed.
Lemma YhHf {F}(s t:state 64 F):code s=Yi ->reached QG.entry_call s YgX t ->reached(Yh guestFn_main)(set_locals FEMPTY(dec_clock s))YgX t.
Proof.
intros M Path;destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite M,entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
exact Tail.
Qed.
End Qby7.
Module Qby8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import QT Qag Qtb QbG8 Qaw Qah QbGt Qa8 Qbo Qlh QQ Qaf QJ QN QG QuT Qae Qel Qby5 Qby6 Qby2 Qby7 QaVK QaVo Qkj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example input_globals:root_keeps YgX=true/\root_keeps Yom=true/\ keeps_key Yh2(sallow Yh2)YgX=true/\keeps_key Yh2(sallow Yh2)Yom=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhHg input ctxt s0 k st pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB st ->Y3s start pl ->exists digits hdr,FLOOKUP(globals st)(strlit "u256_ws")=Some(ValWord digits) /\w2n digits+640<=w2n pl/\ FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n pl/\YHS st(w2n pl).
Proof.
intros D start Site(d0&hp&Entry&Ptr&Bound).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab guestAst _ s0 D)as Base.
pose proof(YhHf _ _(proj1 M)Entry)as Main.
destruct(Ya4 _ _ _ _ Site)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Path:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(Yci3 HostMemory _ start _ st _ M Path Tail eq_refl)as(d&c&At&Run&Suffix).
pose proof(YhHf _ _(proj1 M)At)as Main2.
pose proof(YhHe _ _ _(proj1 M:code(set_locals FEMPTY(dec_clock start))=Yi)Main Main2)as ->.
destruct(YckN start d YgX M Base(YG6 _ _ D)eq_refl At)as(dg&_&GD&base&H&DigitBound&_).
destruct(YhHb start d YgX M Base eq_refl At)as(hdr&GH&base2&H2&Bound2&_).
destruct(YhHd input ctxt s0 k d D At)as(base3&H3&Rooms).
unfold Yn in Ptr,H3;rewrite Ptr in H,H2,H3;injection H as<-;injection H2 as<-;injection H3 as<-.
destruct input_globals as(G1&G2&D1&D2).
pose proof(YJ _ _(proj1 M)_ _ At)as CodeD.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)CodeD)as Cc.
assert(Keep:forall key span,List.In(key,span)statT ->FLOOKUP(globals st)key=FLOOKUP(globals d)key).
{ intros key span Member.
unfold root_keeps in G1,G2;rewrite forallb_forall in G1,G2.
rewrite(proj2(Yaj _ _(YHy _ _ Member)_ _ _ _ Cc(G2 _ Member)Suffix)).
exact(Yap _ _(YHy _ _ Member)(YgX,d)CodeD(G1 _ Member)_ _ Run). }
exists dg,hdr;refine(conj _(conj(N.le_trans _ _ _ DigitBound Bound)(conj _(conj(N.le_trans _ _ _ Bound2 Bound)_)))).
- rewrite(proj2(Yaj _ _ YeON _ _ _ _ Cc D2 Suffix)).
rewrite(Yap _ _ YeON(YgX,d)CodeD D1 _ _ Run);exact GD.
- rewrite(Keep header_key 96 ltac:(right;right;left;reflexivity));exact GH.
- intros key span value I G.
rewrite(Keep key span ltac:(unfold statT;cbn[List.In]in I|-*;tauto))in G.
exact(N.le_trans _ _ _(Rooms key span value I G)Bound).
Qed.
End Qby8.
Module Qby9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qby8 Qby2 QbGH QbGX QbGS QbBc QT QbGK Qag Qtb QbG8 Qan Qao Qbz QaV QaG QbGt QMl QbGD Qbg Qrl QbGR QbGQ QbGs QbGY QbGa QbGk QbGl QbGv QbG7 QbG3 Qgp QZB QIe Qj6 QbGL QbFy Qaf Qaq QJ QbGb QbGe QLF QMC QY QN QbGE QG QuT Qae Qco QvG.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma remaining_cases name:List.In name Yfae ->name=Yfat \/List.In name Yfay \/name=YZR \/name=YYI \/name=pR \/name=mR.
Proof.
unfold Yfae,Yfat,Yfay,YZR,YYI,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.
  Theorem YhHh input ctxt s0 k f s head child bs hp a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh f)s -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached(Yh f)s(Yh guestFn_frame_start)head ->YE head child ->YH child ->w2n YG<=w2n bs ->Y3s start bs ->Yn head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->YfZf head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Front Name Ptr High Above Bound.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbGD.quiet_after_init as(Closed&Init&Static&Delegate&K).
assert(Bad:Yft Yd7 ProofBatch0085.QbGD.YfaD ProofBatch0085.QbGD.YfaE(Yh f)=false)by(destruct Kind as[->| ->];assumption).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&Q&InitAt&Path).
pose proof(Yc3 Yd7 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YhHg input ctxt s0 k st bs D InitAt Name)as(ws&hdr&Dig&Fit&Header&Limit&Rooms).
pose proof(YJ _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YHS head(w2n a)).
{ refine(Yfa0 _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(YfcP head hp a(YJ _ _ C _ _ Root) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)High)))_).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:YE entry child)by(unfold YE;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YHS handler(w2n a))by(unfold YHS;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply reached_trans;[exact Site|];eapply reached_trans;[exact Reach|].
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(call_child site u _ args _ ls rt Here Dispatch))At). }
assert(Mark:YNB p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeOG input ctxt s0 k p entry D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qgp.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfZn entry actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yh guestFn_frame_start)head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(YeRG input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(Yfa1 head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YEZ entry h x pad)by(unfold YEZ;rewrite G;exact RG).
assert(B:Qgp.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfZy entry actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Yfs(Qgp.bodyof b2R)handler a).
{ refine(YfaY entry actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhB _ handler _ Code Full(Qgp.bodyof b2R,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfaf name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaj _ _ YeON _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,reached(Qgp.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yn z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(Yfas Yfaw kzg_in entry actual als art child a(proj1 kzg_check)Yfax M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfbG entry name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YhB _ handler _ Code Full(Qgp.bodyof name,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(YfbS entry actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeOK input ctxt s0 k p entry D Caller Mark)as(_&Layout).
exact(Yfbe entry actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(Yfbw entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfEk input ctxt s0 k p entry D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p entry) (call_child p entry _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yaj _ _(YHy _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(YfcH entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold Ylt;lia. }
assert(Full:Yfs(Qgp.bodyof name)handler a).
{ refine(Yfad entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhB _ handler _ Code Full(Qgp.bodyof name,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End Qby9.
Module QbyA.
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
Import Qbdn Qby9 Qby2 QZ QT Qan Qaa QfE Qah QbK QQ Qac QbFy QJ Qbv QY QN QG Qld Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhHi input ctxt s0 k op h en t ev rec tail root stack ws hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yh(Yax op))h -> (op=244 \/op=250) ->reached(Yh(Yax op))h Ybm en ->YgcC en t ev rec tail root stack ->Y3s(set_clock k s0)ws ->w2n YG<=w2n ws ->Yn en hp ->w2n hp<=scratchStart ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros D Site Op Path(entry&last&child&cr&cm&out&At&Run&Back&Active&Cur&Fr&Lo&Gap&_&_&Ptr&Q&_&_&_&_&_&_&_&_&_&_&Keys&Low)World Front Heap Hi a Above Below.
rewrite(f_equal fst Back:memory t=memory last),<-(Low a ltac:(lia)).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YeQ input ctxt s0 k _ _ _(strlit "evm_empty")D Root(or_introl eq_refl))as Empty.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
assert(Hp:Yn entry hp)by(unfold Yn;rewrite Keys;[exact Heap|left;reflexivity]).
pose proof(YhHh input ctxt s0 k(Yax op)h entry child ws hp a D Site Kind Reach Active Fr Front World Hp Hi Above Below)as Keep.
assert(Link:Y8(memory entry)child 112=cm).
{ unfold Y8;unfold Yj in Ptr;rewrite Ptr;reflexivity. }
refine(YfZh entry last child cr out a(path_mapped _ _ _ _ M Root)Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base&Fit&_);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yo in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yo in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbyA.
Module QbyB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QT QiY Qke QQ QJ QN QG.
Open Scope N_scope.
Import Qcp QaG Qao Qab QaI QY QZ Qlw Qng QPW Qjz Qcq Qbv.
Local Opaque evaluate Yi guestAst.
Import Qoj.
Theorem YhHj input ctxt s0 k head last child rec ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yh guestFn_frame_start)head ->mapped head ->Ya6 head child rec ->YH child ->w2n rec+104<=w2n child ->YiO head(Y8(memory head)child 112) ->evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->forall off,off=168 \/off=176 ->Yj last child off=Yj head child off.
Proof.
intros D Root M(Ev&Cur&Em&Placed)Fr Gap Quiet Run off Off.
destruct(YfR4 child rec off Fr Gap Off)as(Away&High).
set(a:=(child+n2w off)%w)in*.
refine(proj2(Y2x head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
assert(Active:YE en child)by(change(YE(Yl en)child);now rewrite Frame).
set(msg:=Qbv.Y8(memory head)child 112)in*.
assert(Ptr:Yj en child 112=panSem.Word msg).
{ change(Yj(Yl en)child 112=panSem.Word msg);rewrite Frame;exact(Qcq.Ybs head child 112). }
assert(Q:YiO en msg)by(change(YiO(Yl en)msg);now rewrite Frame).
refine(YfWe input ctxt s0 k en child msg a r t D(reached_trans _ _ _ _ _ _ Root Site)Active Fr _ _ Ptr Q Body Flow).
*exact(N.le_trans _ _ _(proj1 Fr)High).
*right;exists off;auto.
Qed.
End QbyB.
Module QbyC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaC Qjv Qi5 Qb1 QZ Ql5 Qcq Qaa QLb QbyB QbFt QdI QlE QQ Qe8 Qac Qbn Qqr Qcp QJ QzY Qbv QY Qvm Qbi QadH QN Qau QG Qld Qae Qfj QcI Qas Qad.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import lemmas.
Local Opaque evaluate Yi guestAst.
Theorem YhHk input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder msg fence first a b hp top:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybm s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y7 s ->child_arena s rec ->YjS ev rec tail ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->mapped s ->Ymy s ->YeT s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall q,w2n bs<=w2n q ->w2n q+8<=w2n hp ->memory t q=memory s q) ->Yuv bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site Ev Arenas Ar Geo G Run M Q Ix Hp Pt Al Span Bs Ts Keep.
destruct(YdDT input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder msg fence first a b D Site Ev Arenas Ar Geo G Run)as(head&last&out&child&cr&Reach&Fr&Sep&Low&Gap& (St&_& (hx&A&B&_) &_) &Body&End&_&AtStart).
pose proof(path_mapped _ _ _ _ M Reach)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
pose proof(YfZZ input ctxt s0 k head last child cr out D Root Mh St Fr Gap(AtStart Q)Body)as New.
pose proof(YhHj input ctxt s0 k head last child cr out D Root Mh St Fr Gap(AtStart Q)Body)as Slots.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(YfYg s t bs pl rows n bo arr tx log builder msg fence first hp top Ix Hp Pt Al Span Bs Ts Dom Byte Keep)|].
exists child,cr,a,b;refine(conj Fr(conj Low(conj Gap(conj(YiC last t child cr End New)_)))).
destruct G as(Tables& (floor&Rows) &Links).
pose proof Rows as(A0&B0&_).
assert(Handles:forall i,i=168 \/i=176 ->Yj t child i=Yj s ev i).
{ intros i I;unfold Yj at 1;rewrite(f_equal fst End:memory t=memory last).
fold(Yj last child i);rewrite Slots by exact I;rewrite !Ybs.
destruct I as[->| ->];[now rewrite<-A,<-A0|now rewrite<-B,<-B0]. }
split;[exact(proj1(proj1(YfYg s t bs pl rows n bo arr tx log builder msg fence first hp top Ix Hp Pt Al Span Bs Ts Dom Byte Keep)))|].
assert(Le:w2n hp<=w2n child).
{ destruct Fr as(Lo&_);change(w2n Yy)with scratchStart in Span;lia. }
clear A B.
rename Tables into G,Rows into R,Links into L.
destruct(YFu s bs pl rows n bo arr tx log builder msg fence first ev floor a b G R(proj1 L)(proj2 L))as(h&H&Al0&Lim&R').
assert(h=hp)by(unfold Yn in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(YdBB s bs pl rows n bo arr tx log builder msg fence first ev floor a b G R(proj1 L)(proj2 L))as(A&B).
pose proof G as(h&_&_&_&Ptr&_&_&BT&TF&Fence&Top&First&_).
assert(h=hp)by(change(Yn s h)in Ptr;unfold Yn in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(YkT bs pl rows n bo arr tx log builder fence first)as Prefix.
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(P:forall r,YaR s hp r ->Yau owns r ->YaR t hp r).
{ intros r Row Apart;apply(YeM s t hp r Row Dom Byte);intros base len addr Seg(Start&End0).
pose proof(proj1 Row)as Ready.
pose proof Row as((Base&Width&Wide&Rep) &_).
pose proof(YcF s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound).
pose proof(Yeqk s hp r bs base len Ready Seg(Apart _ _ base len Prefix Seg)).
apply Keep;lia. }
assert(C:forall i,i=168 \/i=176 ->Y8(memory t)child i=Y8(memory s)ev i)by(intros i I;unfold Y8;f_equal;exact(Handles i I)).
assert(Msg:forall i,i=152 \/i=160 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i I;unfold Y8;f_equal;apply Keep;rewrite Off by lia;lia. }
destruct R' as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
split.
- exists hp;unfold Yfp;rewrite !C by auto.
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj(YdAW s hp a child(proj1 Ra)Le) (YdAW s hp b child(proj1 Rb)Le))))))))).
- unfold Ybi in*;rewrite !C,!Msg by auto;exact L.
Qed.
End QbyC.
Module QbyD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 QbwX QbYh Qbbt QbWm Q7r QbcD QQx Q1q Qbd5 Q0e Qbda QGb QYz Qbmx QLm QbYf QbYg QTq QQh Qbwb QC8 QbWV QbYt Qat QZ QT QkW Q0t QDS QbZ Qao Qcd QbI QaE QfJ Qbm Qqf QdI Qmf QQ QfH Qe8 Qac Qaq QJ Qab Qaj QlC QN QG QCE Qak QBB QbS6 Qas Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yw8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvl s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhHl start h pre f0 r ev rec kb: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->evaluate(Ydz(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->YgRP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->YgbZ bs pl rows n bo arr tx log buf msg fence first h f0 ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in(forall site args x p ls rt v z,YaB x ev rec ->YeT x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydz(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YF1 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\(Layout x ->Layout z)) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack LayoutS Init Safe Price Layout Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YH5 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YH4 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymi s x ev msg) ->(Links ev z/\Tables z/\Ymi s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YqY s x z ev msg Saved(YR1 x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyh _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzE x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkJ s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>Layout x/\Links ev x/\Tables x/\Ymi s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Y0a start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ylk s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z -> ((Ylk s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y7 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgZ YgO _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YhF0 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yq7 s x z rec Rx(Y57 start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YYP start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y5W _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YqY s x z ev msg Saved(conj Low High))).
- exact(proj2(YGx start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply YmZ in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeV f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(Ydz(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YF1 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygbb s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YGe(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\YgC opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgR1 opcode h x site args Op Mh Visit Here _).
destruct(wmark(Yhs opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y8D x ev ls Fr(proj2(proj2 I0))).
exact(YgQU opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YK4 bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgR7 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ exact(YhF1 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(Yq7 s x z rec Rx(YS6 x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YqY s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(Ydz(Yh f0))h Yjn en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(Y31 en z val(fun y=>Live ev rec a y/\record_words s y rec/\Layout y)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(Y0a start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(YgXu s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YhEr start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)].
destruct Fresh as(_&_&_&_&Hi).
exact(Yq7 s u y rec Ru(YS6 u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjn en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yq7 s x y rec Rx Kp)(Pass(YjF start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yq7 s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(YjF start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyh _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC1 s h H));split;auto|].
exact(YPH s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QbyD.
Module QbyE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7r QQx Qbda QbyD QbwY QGb QC8 Qat QT QbZ Qan Qao QbI Qah QaE Qbm Qmf QQ Qa9 Qai QJ Qab QlC QY QN QG Qay Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhHm input ctxt s0 k sys lower h pre f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(Ydz(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\ storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YPx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ygba s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
refine(YhHl s bs pl rows n bo arr tx log buf address msg fence first lo start h pre f0 r ev rec kb Kind(reached_trans _ _ _ _ _ _ Sys Hit)H Exec Flow Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing _ Seed).
intros site args x p ls rt v z.
exact(YhEs address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Hit U P Time Sponge Order Before KeyGap After Gap).
Qed.
End Loss.
End QbyE.
Module QbyF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QLm Qat QN QKH Qzw Qbmx QrL QbW QQ.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.
Import panLang.
Section Transport.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Lemma YhHn(head s t:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->refund_path s t ->FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true) ->G t.
Proof.
intros G M Gs Path StKey.
assert(Frame:memaddrs t=memaddrs s/\be t=be s/\ forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ clear M Gs StKey.
induction Path as[x y(Gl&D&B&_)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- split;[exact D|split;[exact B|intros;now rewrite Gl]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact D|split;[exact B|]].
intros key I;apply(proj1(proj2(Yt1 stmt x y ev rec fuel r Check M Fr St Run Flow))).
apply in_or_app;now right.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact D|split;[exact B|]].
intros key I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- destruct IH as(D&T&K);destruct J as(E&V&L).
split;[exact(eq_trans E D)|split;[exact(eq_trans V T)|]].
intros key I;exact(eq_trans(L key I)(K key I)). }
destruct Frame as(D&B&Keys).
exact(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t M D B Keys StKey(Ygwc s t Path)Gs).
Qed.
End Transport.
End QbyF.
Module QbyG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QLm Qat QN QKH Qzw Qbmx QrL Qt4 Q7r Qjv Qao QQx Qn2.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.
Import panLang.
Section Transport.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Lemma YhHo(s t:S):refund_path s t ->memaddrs t=memaddrs s/\be t=be s/\ forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Path.
induction Path as[x y(Gl&D&B&_)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- split;[exact D|split;[exact B|intros;now rewrite Gl]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact D|split;[exact B|]].
intros key I;apply(proj1(proj2(Yt1 stmt x y ev rec fuel r Check M Fr St Run Flow))).
apply in_or_app;now right.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact D|split;[exact B|]].
intros key I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- destruct IH as(D&T&K);destruct J as(E&V&L).
split;[exact(eq_trans E D)|split;[exact(eq_trans V T)|]].
intros key I;exact(eq_trans(L key I)(K key I)).
Qed.
End Transport.
Import HostMemory.
Lemma YhHp(origin pre:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo ev rec a:YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yfy origin bs pl rows n bo arr tx log buf address msg fence first lo ev rec a pre ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first pre.
Proof.
intros Fr Low Gap(((_& (St&_) &_) & (_&aa&ak&Linked) & (Ix&_) &_) &Buf&_).
split;[exact Ix|split].
- exists ev,rec,aa,ak;exact(conj Fr(conj Low(conj Gap(conj St Linked)))).
- exists ev,rec;exact(conj Fr(conj Gap(conj St Buf))).
Qed.
End QbyG.
Module QbyH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfJ Qaa Qao QbZ QkI QZ.
Import Parameters.
Import QbyG QbYe QC9 Q6L Q7r QQx QdI Qjv Qbmx Qat Qds.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhHq(s t:S)ev rec i(bs tx msg fence first:word 64):YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec -> (i=168 \/i=176) ->YsJ s t ev ->Yj t ev i=Yj s ev i/\YaB t ev rec/\QLm.refund_path s t.
Proof.
intros Fr Gap Live I Tail.
pose proof Fr as(_&Roof&_).
set(a:=(ev+n2w i)%w).
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
assert(Clr:YeN ev rec a).
{ split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[apply Ne;lia|lia]|split;[lia|split;apply Ne;lia]]. }
assert(Cell:cellP s ev rec a(memory s a)).
{ split;[exact Live|split;[|reflexivity]].
pose proof Live as((_&_&_&base&sp&cap&fp&top&B&_&C&_&_&_&Fit&_) &_).
intros b c Hb Hc;rewrite B in Hb;injection Hb as<-;rewrite C in Hc;injection Hc as<-;right;lia. }
destruct(Tail s bs tx msg fence first rec a Fr Gap Clr ltac:(intros j J;apply Ne;unfold Ykb in J;cbn in J;lia) (conj(fun owns R=>ex_intro _ owns(conj R(fun _ _ H=>H)))Cell))as((_&St&_&Same) &Path).
exact(conj Same(conj St Path)).
Qed.
Lemma YhHr(origin pre t:S)bs pl rows n bo arr tx log buf address msg fence first lo ev rec a:YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yfy origin bs pl rows n bo arr tx log buf address msg fence first lo ev rec a pre ->YsJ pre t ev ->Yuv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first t.
Proof.
intros Fr Low Gap(((_&St&_) & (_&aa&ak&Linked) &Tables&_) &Buf&_)Tail.
pose proof(YhHq pre t ev rec 168 bs tx msg fence first Fr Gap St(or_introl eq_refl)Tail)as(A&New&Path).
pose proof(proj1(YhHq pre t ev rec 176 bs tx msg fence first Fr Gap St(or_intror eq_refl)Tail))as B.
destruct(YhHo pre t Path)as(D&Byte&K).
pose proof(Ygwc pre t Path)as Keep.
assert(Keys:forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals pre)k).
{ intros k I;apply K;apply in_or_app;now left. }
split.
- exact(proj1(Yyh bs pl rows n bo arr tx log buf msg fence first pre t Tables Keys D Byte Keep)).
- exists ev,rec,aa,ak;refine(conj Fr(conj Low(conj Gap(conj(proj1 New)_)))).
exact(YzE pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Keys D Byte Keep ltac:(intros i[->| ->];assumption)).
Qed.
End QbyH.
Module QbyI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QQ7 Qbbt Q7r QQx QbyE QGb Qbmx QbYe QbYd QC8 QbWV QbYk Qat QT Qfb QbZ Qan Qao QaG QbI QGa QaE QbK QaU QbDy Qbm Qmf QaN QQ QbO QjG Qa9 Qac Qai Qqr QJ QaW Qab Qaj QlC QY QN QG Qay Qld Qas Qa6 Qzw QbyF Qt4 Qjv QbyH.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhHs input ctxt s0 k sys lower h t f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in let Qr:=Yuv bs pl rows n bo arr tx log builder msg fence first in(forall pre en mid,evaluate(Ydz(Yh f0),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f0)h Ybm en ->Ymy en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->Qr mid) ->Qr t.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Qr Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YhHm s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(Ydz(Yh f0),h)=(result,pre) ->YaZ result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->YsJ pre t ev ->Qr t).
{ intros pre L Tail;exact(YhHr s pre t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Gap L Tail). }
assert(Args:exists op,(op=244 \/op=250) /\fst(Ylj(Yh f0))=fst(Ylj(Ypn op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target YgO[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylj(Yh f0)))QGa.after_started))by(destruct Kind as[->| ->];reflexivity).
pose proof(YaP _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- destruct(YfQX op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(Y39 bs pl rows n bo arr tx log builder msg fence first mid t(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeQ input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YE en ev)by(unfold YE;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YgQN en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(Reject pre LiveP(YgQT h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit)).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YfQY op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L);exact(Reject t LiveP(Y0c t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeQ input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YE en ev)by(unfold YE;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya7 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Ywj input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP(YgQZ h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End QbyI.
Module QbyJ.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import Parameters.
Import Qbdn QbdZ Qb8T Qby3 Qby4 QQ7 Qbmu QbTl QbdA Q4j Qby2 QbyA QbYw QbdC QbyC QbyI Qjv Qbfw QbYn QTq Qbeg QC8 Qbdk Qat QZ QT QbZ Qan QaF Qbj QbR QaG QfE QyX QaE Qn2 QdI QyO QQ QaI Qbd Qac Qh3 Qai QJ QaW Qab QY QN QG Qay Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhHt op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yr6 msg tx s ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl -> (exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->w2n pl+64<=w2n bs ->Y3s start pl ->Yuv bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)Layout SP(stop&Hstop&Al&Lim)PL Input.
destruct(YgwY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhHY s t op bs pl rows n bo arr tx log builder msg fence first Ms ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YhHs s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h y(Yax op)r ev rec kb D Root(reached_trans _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))_).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre(value&Result)ReturnFrame.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(reached_trans _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YD2 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgaO input ctxt s0 k sys s s op lower bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(YgaL s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YgRJ s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YgR3 s bs pl rows n bo arr tx log buf address msg fence first lo start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout(ex_intro _ aa(ex_intro _ ak L))h(Yax op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Mark) &Msg&High) &_).
pose proof(Ygby s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo N X Hp Hi Ok High Record Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(Ywj input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(Yey pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:Ypu en ev rec).
{ unfold Ypu,Yj;rewrite<-(f_equal fst Data:memory pre=memory en).
exact(YT8 _ _ _ _ Up(YQo _ _ _(proj1(proj1(proj2 X))))). }
pose proof(YgbY en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaI en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (YhJ pre en ev rec _(eq_sym(f_equal fst Data)) (Y8V s pre ev rec tail root stack Chain N Up)))). }
pose proof(YgcD en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(YhHX en mid _ Men Launch)as Keys.
pose proof LayoutPre as(w&q&items&_&PW&_&_&Cache&_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yn en top)by(unfold Yn;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yn mid stop).
{ change(Yn(Yl mid)stop);rewrite<-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Ygeb en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
assert(Keep:forall p,w2n pl<=w2n p ->w2n p+8<=w2n top ->memory mid p=memory pre p).
{ intros p Above Below.
rewrite(f_equal fst Data:memory pre=memory en).
exact(YhHi input ctxt s0 k op h en mid ev rec tail root stack pl top D GlobalHit Op Reach Entry Input SP He HighTop p Above Below). }
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be en=be pre)by(rewrite B0;exact(reached_byte_order _ _ _ _ Reach)).
refine(YhHk input ctxt s0 k en mid ev rec[]bs pl rows n bo arr tx log builder msg fence first a b top stop D Here(proj1(proj1 St))Aen _(conj Fr(conj Sep _)) (YnF pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Data)Dom Byte New)Launch Men Args(lookup_handles_data pre en _ _ _ _ _ _ _ _ _ _ _ _ IxPre(eq_sym Data)Dom Byte)He Hz Al(conj Growth Lim) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))_).
- destruct Aen as(hp0&fp&sp& (_&Fp&Sp) &_&_&_&Fit&_).
pose proof(proj1(proj2 St))as(base&cap&top0&_&_&T&Bound&_).
rewrite Sp in T;injection T as<-.
exists fp,sp;exact(conj Fp(conj Sp(conj Fit Bound))).
- intros word0 I0;inversion I0.
- intros word0 A0 B2;rewrite<-(f_equal fst Data:memory pre=memory en);apply Keep;lia.
Qed.
End QbyJ.
Module QbyK.
Import QcR QdV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QCN QdE QgW QKx Qb3 QbnK QFw Qgf QeB QZ QT Qag Qaw QcK Qao Qbj QaV QaG Qah Qa8 Qni QaE Qxn Qce Qbg QaU QQ QbO Qa9 Qac Qai Qbn Qdh QdH QdD Qzj Qaf Qaq QsM QJ QY QN Qdm QG Qay Qbx Qat Qbl5 Qbkm QC8 Qan QbrX QbrY Qzw QbWZ Qbkl Qd2 Qt4.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
  Theorem YhHu head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yn4 origin y bs pl rows n bo arr tx log buf address anchor fence first lo kb in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys prologue en ->storage_layout start origin bs pl rows n bo arr tx log buf address anchor fence first lo kb ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybw en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient -> (YcL bs sender \/Yci en bs tx anchor fence first sender) -> (YcL bs recipient \/Yci en bs tx anchor fence first recipient) ->YE origin parent ->YfW origin bs pl rows n bo arr tx log buf address anchor fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yby head bs pl rows n bo arr tx log buf cell dir anchor fence first floor packet stop en ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Yby head bs pl rows n bo arr tx log buf cell dir anchor fence first floor packet stop t/\ YrN(set_locals ls(dec_clock s))t bs tx anchor.
Proof.
intros builder Step D start U P Sys ProSite Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR Parent Packet L0 PL Out BA Low SP Nib OriginHead FP FB Ge.
pose proof(reached_trans _ _ _ _ _ _ Sys ProSite)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good QdE.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YBH input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YGr input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yz5 start st M(Yab _ _ _ D)Init)as(buf' &log' &jstop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlJ;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yaj _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite(proj2(Yaj _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QKx.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y33 en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycm en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcN s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbI _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeg en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(Yuh en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycc en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,YcL block key \/Yci en block tx anchor fence first key ->YcL block key \/Yci m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Ycf en m _ _ _ _ _ _ Preserve K)]. }
refine(Yh4l head cell dir floor packet stop parent input ctxt s0 k sys origin m t v lower buf address lo kb block pl rows n bo arr tx j anchor fence first sender recipient D Sys(reached_trans _ _ _ _ _ _ ProSite Move)Layout AfterKey _ Initial U P Run Time Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)Parent Packet PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead FP FB _ _).
- apply(Y98 origin block pl rows n bo arr tx j buf address anchor fence first lo kb Before BeforeTx en m);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))).
- refine(YvS head block pl rows n bo arr tx j buf cell dir anchor fence first floor packet stop en m Me Dom(reached_byte_order _ _ _ _ Visit)_ _ _ Ge).
+intros;now rewrite G.
+now rewrite G.
+intros a _;exact(f_equal(fun d=>fst d a)Same).
- intros u last rv key Seen Su Ready Gu A Read Commit.
destruct(Y9A origin block pl rows n bo arr tx j buf address anchor fence first lo start parent kb Layout Packet Parent)as(ws&item&items&Placed&Gap&Seed&Prefix).
destruct(Su ws item items Placed Gap Seed Prefix)as((prior& (rn&State) &Fl) &_).
refine(Yh4m input ctxt s0 k head u last block pl rows n bo arr tx j buf cell dir floor packet stop anchor fence first address key rv D M(reached_trans _ _ _ _ _ _ At Seen)Gu _ PL Before BeforeTx Out BA Low Order Read A Commit).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl].
Qed.
End QbyK.
Module QbyL.
Import QcR QdV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QDI QA3 QMx QFp QGQ Qb3 QZ QT Qao QaG Qah QaU QQ Qac Qai QdD Qaq QJ Qab Qaj Qps QY QN Qdm QG Qld QC8 Qbkl Qat QbyK Qan Qzw QbWZ Qd2 QaE Qt4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yn4 origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhHv head cell dir floor packet stop parent sys input ctxt s0 k lower(en entry p:S)child cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybm en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step p ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybm en(Yh guestFn_frame_start)entry -> (forall key,List.In key Yy1 ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->YZ4 pre en bs tx msg fence first ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YE entry child ->YH child ->Yj entry child 112=panSem.Word cm ->reached(Yh guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->lower<=clock(snd(evaluate(prologue,p))) ->YE origin parent ->YfW origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop p ->forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\ YrN(set_locals ls(dec_clock s))t bs tx msg.
Proof.
intros D start U P Sys Main Layout Old Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time Parent Packet L0 PL Out BA Floor SP Nib OriginHead FP FB Ge.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ygi4 pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YQB pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.
destruct Seed as(Tp&R&K&Links).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
exact(YhHu head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main(reached_trans _ _ _ _ _ _ At Pro))Layout Old Whole Time ltac:(unfold YE;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (YgU entry p _ _ _ _ _ recipient(Ya3 entry p _ _ _ _ _ E)C)Parent Packet L0 PL Out BA Floor SP Nib OriginHead FP FB Ge site s args body ls rt Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End QbyL.
Module QbyM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QDI QbrE Qbex QFp Qb8v Qat QlE Qey Qaj QN Qdm Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Definition YhHw(x:S):Prop:=Ready x/\YLl x bs tx msg.
Lemma YhHx(x y:S)hp stop:YhHw x ->Yn x hp ->Yn y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs") ->FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts") ->memaddrs y=memaddrs x ->be y=be x -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->YhHw y.
Proof.
intros(Init&Reads)H P Al Span BG TG D B Keep.
split;[exact(Ygf7 pre bs pl rows n bo arr tx log builder msg fence first x y hp stop Init H P Al Span BG TG D B Keep)|].
destruct(proj1(proj1 Init))as(h&old&fresh&warm&L).
pose proof(proj1 L)as Eq;unfold Yn in H,Eq;rewrite H in Eq;injection Eq as<-.
refine(proj1(Yh4K x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L P(proj1 Span)D B _ Reads)).
intros a I;apply Keep;[exact(YJf x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a I)|exact(YtT x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a I)].
Qed.
Lemma YhHy(x y:S):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YhHw x ->YhHw y.
Proof.
intros E D B R.
destruct(proj1(proj1(proj1 R)))as(h&old&fresh&warm&P&Al&Lim&_).
assert(G:globals y=globals x)by exact(f_equal snd E).
refine(YhHx x y h h R P _ Al(conj(N.le_refl _)Lim)_ _ D B _).
- unfold Yn;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros;now rewrite(f_equal fst E:memory y=memory x).
Qed.
End Prologue.
End QbyM.
Module QbyN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QDI QbXE QbXG Qbey QbyM Qat Qci QT Qag Qa2 Qch Qaw QcK Qjd Qaa Qao QaG Qah Qcg QgF QQ Qac Qgk Qdh Qyj QU5 QdD Qaf Qaq QJ QbD QY QN Qdm QG Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(YhHw pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YhHz input ctxt s0 k(p:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YE p child ->YH child ->sourceBase<=w2n bs ->forall site args,YN site(strlit "run_precompile")args ->YcQ prologue p Ready site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Root)as Cp.
pose proof(YJ _ _ Cp _ _ At)as C.
assert(A:YE x child).
{ unfold YE;rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YhM)by(rewrite(Qch.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
destruct(YZV x y(strlit "run_precompile")args YhM ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(Range:YgD en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yab _ _ _ D)as Base.
assert(Pure:Yg2 YhM=true)by(vm_compute;reflexivity).
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base) (YhM,en)Hit Pure _ _ Run(Y1d r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YhHx pre bs pl rows n bo arr tx log builder msg fence first x y hp stop Init Ptr End Align Span _ _ Dom Byte _).
- exact(Yap _ _(proj1 block_pointer_after_init)(YhM,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yap _ _(proj1 message_transaction_pointer)(YhM,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Above Below.
exact(Ygf8 input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim Above Below Run Flow).
Qed.
Lemma YhI0 input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YE x child ->scratchStart<=w2n floor ->Yhu x child floor ->Ready x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ready y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgMP x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YhHx pre bs pl rows n bo arr tx log builder msg fence first x y hp top Init Ptr Stop Align Span _ _ Dom Byte _).
- exact(YbP _ _(YbL(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- exact(YbP _ _(YbL(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- intros a _ Low.
refine(Y06 input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yo by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
End Prologue.
End QbyN.
Module QbyO.
Import Qbew.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QDI QFp QbyM QbyN Qt4 Qat QfK QT Qag Qch QcK Qjd Qao Qjt QaG Qah QaU QQ Qac QdH QjS Qzi QdD QbBw Qaf Qaq QJ Q0I QY QN Qdm QG Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(head:S)(buf cell dir:word 64)(low:N)(packet stop:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(YhHw pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YhI1 input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YE p child ->YH child ->scratchStart<=w2n floor ->Yhu p child floor -> (forall w,w2n floor<w2n w ->Yxs p w) ->sourceBase<=w2n bs ->Ready p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z -> (forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Yyf pre bs pl rows n bo arr tx log builder msg fence first t/\ YrN(set_locals ls(dec_clock s))t bs tx msg) ->Ready z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Low Init Run Flow Time Move.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Ygf4 as Check.
refine(Yu9 prologue p Ready(YhHy pre bs pl rows n bo arr tx log builder msg fence first)YHj _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y5F f Name)as[->|[->| ->]].
- intros x b ls rt v y At Prev Enter Body Good.
destruct(Move site x args b ls rt At Here Enter v y Body Good)as(H&Re).
exact(conj H(proj1(Re(proj2(YhHy pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))))).
- exact(YhHz pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Root Ev Fr Low site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:Yhu x child floor).
{ apply(Yuq p x child floor Fr Fresh).
intros w Later.
refine(YYL input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YJ _ _(proj1 Mp)_ _ At)as C.
assert(A:YE x child).
{ unfold YE;rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcN x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qch.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(YhHy pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev)as TablesX.
exact(YhI0 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
Qed.
End Prologue.
End QbyO.
Module QbyP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QDI QFp QbyM Qt4 Qat QT Qag QfX Qd3 Qhj Qcl Qaa QbL Qao QaG QbK QaU QQ QdD QJ Qab QN Qdm QbAl Qlw QzL Qf0 Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(YhHw pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YhI2(x y:S):Yl y=Yl x ->Ready x ->Ready y.
Proof.
intros E(H&R);split.
- exact(YQB pre bs pl rows n bo arr tx log builder msg fence first x y E H).
- exact(proj1(YzK x y bs tx msg E R)).
Qed.
Lemma YhI3(x y:S)ev rec:Ready x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yd8K ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,Ye3 ev rec a ->memory y a=memory x a) ->Ready y.
Proof.
intros R Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1(proj1 R)))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
refine(YhHx pre bs pl rows n bo arr tx log builder msg fence first x y hp hp R Ptr _ Al _ _ _ Dom Byte _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Lim).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _ Bound;apply Keep;destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
change(w2n Yy)with scratchStart in Lim;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;subst a;rewrite Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhI4(s t:S)ev rec ret:mapped s ->empty_word s ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yah r ->Ready z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ready t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YVb _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Ready before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(YhI2 z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yh5 handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yl st));rewrite Hst;change(Yil z(strlit "evm_empty")).
refine(YtF _ en z _ _ _ B);change(empty_word(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YMp st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(YhI2 u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
exact(YhI3 st u ev rec(YhI2 z st Hst(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R&Prev).
apply(YhI2 last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YK6 _ _ _ _ R Tail)as(G&W).
refine(YhI3 before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End QbyP.
Module QbyQ.
Import QcR QdV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QDI Qbkl Qbkm QbrE QbWZ QbyL QHo QbyO QFp QbyM QbyP Qzw Qby2 Qb8v QbgF QGQ Qbg9 Qt4 QC8 QbnN QbW Qew Qat QT Qag Qjd Qan Qaa Qbj QaG Qah QaE QbK Qey QQ Qac Qai QJ QaW Qab Qaj QY QN Qdm QG Qld Qae Qd2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yn4 origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhI5 head cell dir floor packet stop parent sys input ctxt s0 k lower(en t:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybm en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybm,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YZ4 pre en bs tx msg fence first ->YgxP en t rec ->memaddrs t=memaddrs en ->be t=be en ->let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped pre ->G pre ->YE origin parent ->YfW origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Y3s start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YLl pre bs tx msg ->YhHw pre bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&Keys&Older&Globals)Dt Bt G Mpre Gpre Parent Packet L0 PL Out BA FL Nib OriginHead Input FP FB Reads.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
refine(YhHy pre bs pl rows n bo arr tx log builder msg fence first final t End(eq_trans Dt(eq_sym(eq_trans Df Di))) (eq_trans Bt(eq_sym(eq_trans Bf Bi)))_).
refine(YhI4 pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygi6 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YE p child)by(change(YE(Yl p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
assert(Initial:Step p).
{ apply(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E).
pose proof(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&_).
assert(H:Yn entry hp).
{ unfold Yn;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(YgxN origin pre entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr0 H Al(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte)_ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros ws item _ _ a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
assert(Gp:G p).
{ apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E).
refine(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre entry Mpre(eq_trans Di Dom) (eq_trans Bi Byte)_ _ _ Gpre).
- intros key I0;rewrite(Keys key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- assert(Check:forallb(Qag.entry_ok(Yaf true)YhK)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(K:keeps_key(Yaf true)YhK Ybm=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaj _ _ Check _ _ _ _(proj1 Me)K At)),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros a Bound;rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(YhHv pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first head cell dir floor packet stop parent sys input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
assert(ReadP:YLl p bs tx msg).
{ refine(proj1(YzK entry p bs tx msg E _)).
destruct(proj1 T)as(hp&old&fresh&warm&L).
assert(H:Yn entry hp).
{ unfold Yn;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact(proj1 L). }
refine(proj1(Yh4K pre entry bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm L H(N.le_refl _) (eq_trans Di Dom) (eq_trans Bi Byte)_ Reads)).
intros a I.
pose proof(YtT pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a I)as Bound.
pose proof(proj1(proj2(proj2 L)))as Lim;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
refine(YhI1 pre bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Low(conj Seed ReadP)Body Flow TimeP _).
- change(Yhu(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y11 input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
exact(proj2(Frame site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
End Prologue.
End QbyQ.
Module QbyR.
Import Qan.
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
Import QC8 Qat QvH QlE Qey QN Qar Qae Qad Qb9F Qzw QZ Qaa QbW Qno QdS QwS QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
  Lemma YhI6 {F}(head start x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir address msg fence first floor packet stop lo kb:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped x ->Yn x hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs x ->be t=be x -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf true;Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence -> (forall a,(w2n bs<=w2n a \/w2n YG<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory x a) ->Yj t pl 48=Yj x pl 48 ->Yj t pl 56=Yj x pl 56 ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem P48 P56(ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows) (Pair& (Warm&Fields) &Early).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&_).
pose proof(Yde x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(LK:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[left;exact(YJf x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(YtT x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(Yf22 x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia)After _ LK).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros[];apply Keys;cbn;tauto.
+intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+split.
*apply(YrU x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(Yh7 x t tx Fields);intros spec I;pose proof(YC9 spec I).
unfold Yj;apply LK;right;left;unfold YA;rewrite Yo by lia;lia.
+intros a Hit;rewrite<-(Early a Hit).
destruct Hit as[Hit|(_&Bound&LowWord&_)];[|apply Mem;lia].
destruct Hit as[<-|[<-|[<-|[<-|[]]]]];[exact P48|exact P56| |];apply Mem;rewrite Yo by lia;lia.
Qed.
End QbyR.
Module QbyS.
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
Import QC8 Qat QvH QN Qzw QZ Qaa QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
Import QbyR Q0e QPE.
Section Catalog.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
  Definition YhI7(x:state 64 F):Prop:=forall y,YlP x y ->G y.
Lemma YhI8 x:mapped x ->G x ->YhI7 x.
Proof.
intros M Gx y(Gl&D&B&Low).
refine(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M D B _ _ Low Gx).
- intros;now rewrite Gl.
- now rewrite Gl.
Qed.
Lemma YhI9 x y:YlP x y ->YhI7 x ->YhI7 y.
Proof.
intros(Gl&D&B&Low)Old z(Gz&Dz&Bz&Lz).
apply Old;refine(conj(eq_trans Gz Gl)(conj(eq_trans Dz D)(conj(eq_trans Bz B)_))).
intros q L;exact(eq_trans(Lz q L)(Low q L)).
Qed.
Lemma YhIA x:YhI7 x ->G x.
Proof. intro H;apply H;repeat split;intros;reflexivity. Qed.
Lemma YhIB start x y address lo kb:mapped x ->mapped y ->fresh_step x y ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhI7 x ->YhI7 y.
Proof.
intros M My(hp&top& [P T Al Span _ _ D B Old] &Keys&_)PL Before After Low O BA FB Layout Q.
apply(YhI8 y My).
refine(YhI6 head start x y hp top bs pl rows n bo arr tx log buf cell dir address msg fence first floor packet stop lo kb M P T Al Span D B _ Before After Low O BA FB(fun a _=>Old a)_ _ Layout(YhIA x Q)).
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- destruct Layout as(_&_&_&_&_&_&_& (_&_&_&p&_&_&_& (H&_&_&_&TF&FM&MT&FH&_) &_) &_).
pose proof(Yde x hp p P H)as ->;pose proof(w2n_lt hp).
unfold Yj;apply Old;rewrite Yo by lia;lia.
- destruct Layout as(_&_&_&_&_&_&_& (_&_&_&p&_&_&_& (H&_&_&_&TF&FM&MT&FH&_) &_) &_).
pose proof(Yde x hp p P H)as ->;pose proof(w2n_lt hp).
unfold Yj;apply Old;rewrite Yo by lia;lia.
Qed.
End Catalog.
End QbyS.
Module QbyT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qbf QDS QQ Qax Qac QJ Qab Qaj QN Qbs QeC Qas.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi guestAst.
Import Q0e.
  Lemma YhIC {F}(s t:state 64 F)ret(P:state 64 F->Prop):mapped s ->evaluate(Yjn,s)=(Some(panSem.Return ret),t) -> (forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall x,P x ->Y7 x) ->(forall x y,mapped x ->mapped y ->fresh_step x y ->P x ->P y) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->P t.
Proof.
intros M Run Keep Arena Fresh Code.
assert(Same:forall x y:state 64 F,Yl y=Yl x ->P x ->P y).
{ intros x y E;exact(Keep x y(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(YdA _(Yb2 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Keep x y G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdEi,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yao7 _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdEj,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(Yb2 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
assert(Py:P y)by(exact(Keep mid y Ec D B(Same z mid eq_refl Pz))).
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YI _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YTG YdEk,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YTG,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read YTG gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard).
- pose proof(Read YTG gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YI _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(YgRE after fin(strlit "da")YdEm YdEl ret Ma(Arena _ Pa)Decision)as(u&out&Step&R&Q&Eq).
apply(Same out fin Eq);exact(Read YdEl u out _(path_mapped _ _ _ _ Ma R) (Fresh _ _ Ma(path_mapped _ _ _ _ Ma R)Step Pa) (proj2(proj2 delegation_readers))Q).
Qed.
End QbyT.
Module QbyU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYf QqN Qat QiP Qao QbI QzK QaU QQ Qir Qaq QJ QN Qds QG Qak Qas Qzw QbW Qew Qag.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YhID(head start x t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site args p ls rt r:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB x ev rec ->Yad x ev ->Y7 x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->G x ->G t.
Proof.
intros G Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl Gx.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x t M Dom Be _ _ Low Gx).
- intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try(apply K;cbn;tauto).
+refine(Yap(strlit "bal_accounts")YhK _(Ydb,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
+refine(Yap(Yaf false)YhK _(Ydb,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
- refine(Yap(Yaf true)YhK _(Ydb,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
Qed.
End QbyU.
Module QbyV.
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
Import QaD Qzw Qt4 QbNq Qat QZ QT QU QCV Qcq Qao QaG QQ QbF Qbn Qab Qbv Qbl QN Qau Qc2 QiN Qae QcI Qad Qak Qa7 QxZ Qmf QTq QzY QJ.
Import lemmas.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Lemma YhIE {F}(head s t:state 64 F)ev r hp addr ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:YH ev ->mapped s ->YE s ev ->Yj s ev 168=Word(Yq r) ->YaR s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yq r) ->YK8(Yq r)(array_order(table_arrays_at r))(Yc9(table_arrays_at r))addr hp(Yav r) ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 Ready Before Low O After Init.
set(tab:=Yq r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycm s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybs.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgT 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye1 s ev 168(Y8(memory s)ev 168)Ev D(Ybs s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t(eq_trans EndFrame Inner)).
exact(YfwD head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp addr(n2w 1)rv Men(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)Before Low O After(or_introl S152) (Yid s en hp r eq_refl eq_refl eq_refl Row)Hp Ready eq_refl eq_refl eq_refl SetCall).
Qed.
Lemma YhIF(head x z:state 64 HostMemory.HostMemory)ev args p ls rt v bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet stop:w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->mapped x ->YH ev ->YE x ev ->Ykx x bs pl rows n bo arr tx log builder msg fence first ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGe(set_locals ls(dec_clock x))ev ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros Before Low O After M Fr Act Root Enter.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(s:=set_locals ls(dec_clock x)).
intros Run(addr&Key&start&Start&Rel)Old.
destruct(YPH x s bs pl rows n bo arr tx log builder msg fence first ev eq_refl Root)as(a&b&Tables& (fl&Rows) &A&B).
destruct(YFu s bs pl rows n bo arr tx log builder msg fence first ev fl a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yq a=Y8(memory s)ev 168)by congruence.
assert(Field:Yj s msg 152=panSem.Word(Yq a))by(rewrite Addr,A;apply Ybs).
assert(Slot:Yj s ev 168=Word(Yq a))by(rewrite Addr;apply Ybs).
rewrite<-Addr in Rel;pose proof H as H0;unfold Yn in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Y8 in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
exact(YhIE head s z ev a hp addr v bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr M Act Slot Ra H0 Limit Key Run Field Rel Before Low O After(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x s eq_refl Old)).
Qed.
End QbyV.
Module QbyW.
Import QcR QdV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QxN Qjr QbNQ QbjN Qzw Qt4 Qat QT QU QbI3 Qan Qah QaE Qgy QtX QQ QbO Qa9 QbF Qac Qai QJ Qeq QgS Qab QY QaL QN QG Qay Qak Qd2 QbYV QSv QRR.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YhIG input ctxt s0 k sys ex ef v lower head buf cell dir floor packet stop bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yec ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ef.
Proof.
intros D start builder G Sys Visit U P Time Sponge Gap After SP Nib OriginHead PL O BA Low Prefix RM C Idx Order Addr Mode Run.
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
destruct(Yit _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb1 en bs tx)by exact(YdY ex en _ _ eq_refl Idx).
assert(Key:Yec en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YLw true ex en tx target eq_refl A)(YEO ex en bs target eq_refl B)). }
destruct(Ygl en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(VisitEn:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)en).
{ exact(QY.reached_trans _ _ _ _ _ _ Visit ltac:(rewrite Sh;exact In)). }
pose proof(Ygpe input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target v1 D M0 Sys VisitEn U P(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ex en eq_refl Prefix)PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb Kaddr Body ltac:(lia))as CacheZ.
destruct(Y7y input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjB ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Yf5 u1 tx(YD bs))by exact(YjB z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yit _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Yf5 en2 tx(YD bs))by exact(YjB u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPj input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YfvU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en2 z2 v2(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z en2 eq_refl CacheZ)C2 PL(proj1 Order)Gap ltac:(lia)O BA Low Me2 Sk Body2)as Cache2.
apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 last2 Final(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z2 u2 eq_refl Cache2)).
Qed.
End QbyW.
Module QbyX.
Import QcR QdV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QGb QYz QC8 QbWV Qat QT QkW QbZ Qan Qah QaE QyO QQ Qa9 Qe8 Qac Qai Qaq QJ QaW QY QN QG Qay Qak QbdD Q7r Qao Qzr Qbp Qbwf QbyS QbyW Qzw Qt4 Qd2.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhIH head cell dir floor packet stop address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YH ev ->w2n rec+104<=w2n ev ->YaB x ev rec ->YeT x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(before_mark Yb4(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YF1 bs tx(set_locals ls(dec_clock x)) ->let L:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YhI7 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y in record_words x z rec/\(L x ->L z).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After SP Nib OriginHead PL O BA Low Fr Gap St Handles Here At Enter Run Key L.
destruct(YhF6 address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Sponge Order Before KeyGap After Fr Gap St Handles Here At Enter Run Key)as(Rec&Pass).
split;[exact Rec|intros(Lay&Cat);split;[exact(Pass Lay)|]].
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
apply(YhI8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(YI _ _ _ _ Run M)).
exact(YhIG input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first target D Sys Path U P ltac:(lia)Sponge KeyGap After SP Nib OriginHead PL O BA Low(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl(YhIA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x Cat))RM C Idx Order Addr Mode Run).
Qed.
End QbyX.
Module QbyY.
Import QcR QdV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QX4 QC9 QGC Q7r QbcD QQx Qbfy QbgA QdU QGb QNU QTq QC8 Qat Qzr QT QU QkW Qan Qaa Qao Qbp QaG QfE Qah QaE Qgy QfJ Qmf QQ Qa9 QYh Qac Qai Qaq QJ Qab QY QN QG Qak Qas Qad QbgB QgW Qbn9 QaW QjC QbjN QbjV QbrD Qt4 Qzw QbWZ Qbkl QbWV Qd2.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhII head cell dir floor packet stop input ctxt s0 k sys h op ev rec a lower kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb -> (op=241 \/op=242) ->mapped h ->YE h ev ->Yl h=Yl s ->Y7 s ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->YkL bs pl rows n bo arr tx log buf msg fence first s ->YcD bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->cellP s ev rec a(memory s a) ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb4(Yh f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) -> (f=strlit "get_account" ->sender_site site=true) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell Packet PL O BA Low SP Nib OriginHead site f args x p ls rt val z Names Here At LiveX Enter Run Sender LayoutX Gx.
destruct Names as[->| ->].
- destruct(Yghw bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter(Y1z s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yec en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YpH en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygl en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Ygpe input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val D M0 Sys Path U P(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
+assert(Held:Yci en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YhI x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YlT en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
refine(proj1(Ygpo input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val D M0 Sys Path U P(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)_ PL Before After O BA Low SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T))).
destruct(YjF start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl LayoutX)as(ws&it&items&_&_&_&_&_&_&prior& (rn&State) &Base).
exists prior;split;[exists rn,items;exact State|exact Base].
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YYb op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YK4 bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Le as((_& ((Rz&Cz) &_) & (Ix&_) &_) &_).
refine(Yh4I input ctxt s0 k sys head cell dir floor packet stop en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys Path U P Time Floor Before After Layout(proj1 Ix)Addr KeyArg _ Run(Y9A s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet(proj1(proj1(proj1 Cell))))PL O BA Low SP Nib OriginHead(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)).
intros w q list0 P0 G0 F0 C0;exact(conj(Rz list0 F0)(Cz w q kb C0)).
Qed.
End Loss.
End QbyY.
Module QbyZ.
Import QcR QdV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 QbwX Qwd Qbwf Qbbt Qbwg QbWm Q7r QbcD QUX QbdD QQx Q1q Qbd5 QbgB QdU QGb QYz Qbmx QLm QbYf QbYg QTq QQh Qbwb QC8 QbWV Qat Qzr QZ QT QkW Q0t QDS QbZ Qan Qao Qcd Qbp QaG QfE QbI Qah QaE QfJ Qbm Qqf QdI Qmf QQ Qa9 QfH Qac Qai Qaq QJ Qab Qaj QY QN QG Qay QCE Qak QbS6 Qas Qa6 QbyS QbyT QbyU QbyV Qt4 Qzw QbyX Qd2 QbyY QbWZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yw8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvl s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhIJ head cell dir floor packet stop input ctxt s0 k sys lower h pre op r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log -> (op=241 \/op=242) ->Yl h=Yl s ->evaluate(before_mark Yb4(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->YgRP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcD bs tx msg fence first s ev ->let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\ storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb/\YhI7 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target G0 SP Nib OriginHead PL FL O BA FB Gs Packet.
pose proof(YhI9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as ShiftQ.
pose proof(YhI8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as SeedQ.
pose proof(YhIA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as HereQ.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YgaQ s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>YhIH head cell dir floor packet stop address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After SP Nib OriginHead PL O BA FL Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\YhI7 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x).
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Ev:YE h ev)by(change(YE(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Yghy s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YH5 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH4 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymi s x ev msg) ->(Links ev z/\Tables z/\Ymi s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YqY s x z ev msg Saved(YR1 x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyh _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzE x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkJ s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ymi s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0((Lx&Qx) &T);exact(conj(conj(Y0a start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(ShiftQ x z(proj1 D0)Qx))(Move x z D0 T)). }
enough(Result:((Ylk s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YgXO s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z -> ((Ylk s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y7 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ split;[exact(YhF0 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX(proj1 Lx0))|].
exact(SeedQ z(YI _ _ _ _ Body Mx) (YhID head start x z ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good(HereQ x(proj2 Lx0)))). }
2:{ exact(Yq7 s x z rec Rx(Y57 start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YYP start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y5W _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YqY s x z ev msg Saved(conj Low High))).
- exact(proj2(YGx start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply YmZ in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeV f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(before_mark Yb4(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YF1 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz&W&Len).
apply Join;[exact Lz|exact(Yq7 s x z rec Rx W)|].
split;[exact(YhF7 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender(proj1 Lx0))|].
exact(SeedQ z(YI _ _ _ _ Body Mx) (YhII s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell Packet PL O BA FL SP Nib OriginHead site f args x p ls rt val z Account Here Visit I0 Enter Body Sender(proj1 Lx0)(HereQ x(proj2 Lx0)))). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YGe(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgRB op h x site args Op Mh Visit Here _).
destruct(wmark(Yhs op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y8D x ev ls Fr(proj2(proj2 I0))).
exact(YgRA op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YK4 bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgR7 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ split;[exact(YhF1 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key(proj1 Lx0))|].
exact(SeedQ z(YI _ _ _ _ Body Mx) (YhIF head x z ev args p ls rt val bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet stop Before FL ltac:(lia)ltac:(lia)Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Enter Body Key(HereQ x(proj2 Lx0)))). }
2:{ exact(Yq7 s x z rec Rx(YS6 x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YqY s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb4(Yh f0))h Yjn en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(YhIC en z val(fun y=>Live ev rec a y/\record_words s y rec/\LayoutAt y)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ split;[|refine(ShiftQ u y _(proj2 Su))].
2:{ refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
refine(Y0a start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _) (proj1 Su)).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Mu My Fresh(Lu&Ru&Su);split.
-- exact(YgXu s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(YhEr start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh(proj1 Su))|exact(YhIB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop start u y address lo kb Mu My Fresh PL Before ltac:(lia)FL O BA FB(proj1 Su) (proj2 Su))]].
destruct Fresh as(_&_&_&_&Hi).
exact(Yq7 s u y rec Ru(YS6 u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjn en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yq7 s x y rec Rx Kp)(Pass(conj(YjF start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl(proj1 Lx0)) (ShiftQ x en(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) (proj2 Lx0)))))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yq7 s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(conj(YjF start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)(SeedQ h Mh(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h H Gs)))|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyh _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC1 s h H));split;auto|].
exact(YPH s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QbyZ.
Module Qbya.
Import QcR QdV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeU QbeW QQ7 QbWZ QbyS Q5O QbyZ Q7r QQx Qzw Qjv QdU QGb QbyH QbYe QC8 QbYk Qat Qzr QT Qfb QbZ Qan Qao Qbp QaG QfE QbI QaE QaU Qbm Qmf QaN QQ Qa9 Qai QJ QaW Qab Qaj QY QN QG Qay Qld Qd2 Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhIK head cell dir floor packet stop input ctxt s0 k sys lower h t op r ev rec kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcD bs tx msg fence first s ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo -> (forall pre u en mid val,evaluate(before_mark Yb4(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb4 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybm en ->YE en ev ->Yx en=Yx u ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->YFr u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->Yuv bs pl rows n bo arr tx log builder msg fence first mid) ->Yuv bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout G SP Nib OriginHead PL FL O BA FB Gs Packet Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YPx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark Yb4(Yh f0),h)=(result,pre) ->YaZ result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre/\YhI7 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Run Fl;exact(YhIJ s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target SP Nib OriginHead PL FL O BA FB Gs Packet). }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->YsJ pre t ev ->Yuv bs pl rows n bo arr tx log builder msg fence first t).
{ intros pre L Tail;exact(YhHr s pre t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Gap L Tail). }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygdr h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L&Q).
exact(Reject t LiveP(Y0c t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L&Q).
pose proof(YhIA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q)as Gpre.
destruct(classic(YsJ pre t ev))as[Tail|No].
{ exact(Reject pre LiveP Tail). }
assert(Arenas:forall en,reached(Yh f0)h Ybm en ->Y7 en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(Ywj input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys A)_).
pose proof(YaP _ _ _ _ A)as T.
destruct(evaluate(Ybm,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yge6 f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
exact(Y39 bs pl rows n bo arr tx log builder msg fence first mid t Back(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L Gpre)).
Qed.
End Loss.
End Qbya.
Module Qbyb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QbdZ Q4j QMf Qbtb Qbg6 Qbg8 Qbdm QZ QT Qa2 QU QbZ Qcq Qc1 Qaa QbL Qao Qjt Qbj QbR QaG Qah QuB QbK QQ QbF Qjq QFZ QgE Qx2 QpT Qac Qai QJ QaW Qab Qaj Qbv Qjm Qk6 QY QN QG Qxp Qoj Qld Qae Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma YhIL input ctxt s0 k s t msg kind ret hp fp sp hA hK:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_open)s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->YaH s hp fp sp ->YbA hp fp sp ->w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->w2n(Y8(memory s)msg 120)+63<dimword 64 ->Yj s msg 152=panSem.Word hA ->Yj s msg 160=panSem.Word hK ->w2n hA+32<=scratchStart ->w2n hK+32<=scratchStart ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ Yj t child 168=panSem.Word hA/\Yj t child 176=panSem.Word hK.
Proof.
intros D start R Kd Ms P O Low Fit F120 GA GK BA BK Run.
assert(LA:Y8(memory s)msg 152=hA)by(unfold Y8;unfold Yj in GA;rewrite GA;reflexivity).
assert(LK:Y8(memory s)msg 160=hK)by(unfold Y8;unfold Yj in GK;rewrite GK;reflexivity).
destruct(YczX input ctxt s0 k s t msg kind ret hp fp sp D R Kd Ms P O Low Fit F120 ltac:(intros i[-> | ->];[rewrite LA;exact BA|rewrite LK;exact BK])Run)as(child& -> &Ev& (CA&CK) &_&_).
exists child;split;[reflexivity|split;[exact Ev|split]].
- rewrite Ybs,CA,LA;reflexivity.
- rewrite Ybs,CK,LK;reflexivity.
Qed.
Lemma YhIM input ctxt s0 k lower(s t:S)ev rec tail root stack aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybm s ->lower<=clock(snd(evaluate(Ybm,s))) ->Yj s ev 168=panSem.Word aa ->Yj s ev 176=panSem.Word ak ->w2n aa+32<=scratchStart ->w2n ak+32<=scratchStart ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->mapped s ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Ypu s ev rec ->YgbW false s t ev rec ->YA8 s ->exists child cr,YE t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ Yj t child 168=panSem.Word aa/\Yj t child 176=panSem.Word ak.
Proof.
intros D start U Pairs Root Time HA HK BA BK.
intros Chain Nest Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_)Between(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len)Rows.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
destruct(Ygc6 Ybm s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbA hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YKR;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbA;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YHr en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yq0 en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7x en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YHW en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVx en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ygc7 Ybm s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5h en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YVa en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom(Ybs en msg 40)(Ybs en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YWT en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yo by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YE entry child)by(unfold YE;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yo by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i&I& ->);rewrite Yo in H by lia;lia. }
pose proof(Ygc8 en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:Yzn entry child cr msg).
{
- split.
+apply NNPP;intro Miss.
refine(Yghq s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
*constructor.
-- exact Hp.
-- unfold Yn;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbP _ _(YbL _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfR5 en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(Yuq opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yo in Later by lia;lia. }
destruct(YbV4 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
destruct(YhIL input ctxt s0 k en opened msg(n2w 1) (ValWord child)hp fp msg aa ak D(reached_trans _ _ _ _ _ _ Root LocalOpen)K M P Ord(N.le_refl _)Room CodeRoom ltac:(unfold Yj;rewrite(f_equal fst Data:memory en=memory site);exact(eq_trans Addr HA))ltac:(unfold Yj;rewrite(f_equal fst Data:memory en=memory site);exact(eq_trans Stor HK))BA BK Open)as(c& [= <-] &_&AA&AK).
pose proof(reached_trans _ _ _ _ _ _ Root LocalStart)as Reach.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D Reach(or_introl eq_refl))as Empty.
assert(Mapped:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ LocalStart))as Tf.
rewrite Body in Tf.
destruct(Yh94 input ctxt s0 k lower entry final child cr out msg D Mapped Reach Empty Ev' Cur' Fr Gap Bottom Ptr Q U Pairs Tf Body)as(Ef&Cf&_&KeepF).
exists child,cr;unfold YE in*;rewrite(f_equal snd Final:globals t=globals final).
refine(conj Ef(conj Cf(conj Fr(conj Bottom(conj Gap _))))).
assert(L:forall i,i=168 \/i=176 ->Yj t child i=Yj opened child i).
{ intros i I;destruct(YfR4 child cr i Fr Gap I)as(Away&Hi).
unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
rewrite KeepF by first[lia|now right|left;right;exists i;auto|exact Away].
apply Above;lia. }
rewrite !L by auto;auto.
Qed.
End Qbyb.
Module Qbyc.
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
Import QbyM Qjv Qbrb QDO Qb1 QZ Qao QaG QdI Qno Qcp Qbv Qbi QaL QN Qau.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YhIN {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->w2n(Y8(memory s)ev 168)+32<=scratchStart/\w2n(Y8(memory s)ev 176)+32<=scratchStart.
Proof.
intros((hp&old&fresh&warm&H&_&Lim&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&R) &L).
destruct(YVR s hp bound ev msg old fresh warm a b _ W Group R L)as(_&Ta&Tb).
destruct R as(A&B&_);rewrite<-A,<-B.
change(w2n hp<=scratchStart)in Lim.
assert(Bound:forall r,Ybj s hp r ->w2n(Yq r)+32<=scratchStart).
{ intros r(Base&_&Str&Rep).
destruct(YcF s hp _ _ _ _ Rep Base Str(Yq r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
lia. }
exact(conj(Bound a(proj1 Ta))(Bound b(proj1 Tb))).
Qed.
Lemma YhIO(pre t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ev child cr:YhHw pre bs pl rows n bo arr tx log builder msg fence first t ->YbD pre msg ->Ybi pre ev msg ->YE t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj t child 168=panSem.Word(Y8(memory pre)ev 168) ->Yj t child 176=panSem.Word(Y8(memory pre)ev 176) -> (exists e r,Ya6 t e r) ->Yuv bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros(((T&_) &_&Slots&_) &Reads)Order(A&B)Ev Cur Fr Lo Gap AA AK(e&r&St).
pose proof St as(E&C&_);unfold YE in*;rewrite Ev in E;injection E as<-.
rewrite Cur in C;injection C as<-.
assert(M:forall i,i=152 \/i=160 ->Y8(memory t)msg i=Y8(memory pre)msg i).
{ intros i I;unfold Y8;f_equal;apply Slots;destruct I as[->| ->];cbn;auto. }
refine(Yh4r t child cr bs pl rows n bo arr tx log builder msg fence first T _ Reads Fr Lo Gap St _).
- unfold YbD;rewrite !M by auto;exact Order.
- unfold Ybi;rewrite !M by auto;rewrite<-A,<-B.
unfold Y8 at 1 3;unfold Yj in AA,AK;rewrite AA,AK;auto.
Qed.
End Qbyc.
Module Qbyd.
Import Qm0.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qbdn QbdZ Qbkl Qb8T Qby4 QQ7 Qbmu QbTl QbWZ Q4j Qbdx QbU0 QbyQ Qbya Qbdv QHo Q7r QbcD Qbyb Qbyc QQx Qbdu Qzw Qby2 QbQw Qjv Qbfy Qbg6 Qbfw QGQ Qbg8 QbgA QbyG QbYn QC8 Qbdk Qr2 Qat QZ QT QbZ Qan Qcq QaF Qbj QbR QaG QfE QyX QaE Qn2 Qbm Qmf QQ QaI Qbd Qac Qh3 Qai Qcp QJ QaW Qab Qaj Qbv QY QN QG Qay Qd2 Qas.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhIP cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yr6 msg tx s ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybc start pl ->Y3s start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s -> (exists e c,Ya6 t e c) ->Yuv bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)Layout Good SP L0 PL BO BA FL Nib Inp FP FB Gs Post.
destruct(YgwY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhHY s t op bs pl rows n bo arr tx log builder msg fence first Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykx s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkL bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(YhIK s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout Init Seed Target SP Nib(Yj3 input ctxt s0 k sys driver head D Root Path)PL ltac:(lia)ltac:(lia)BA FB Gs Good _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Gpre.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YE h ev)by(change(YE(Yl h)ev);rewrite H;exact E).
assert(Flow:YaZ(@None(result 64)))by exact Logic.I.
pose proof(YPx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YD2 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgcX s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Yghx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(YgcU s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YgcS s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(YgXw s bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgRR s bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
pose proof(YhHp s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as JointPre.
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&MarkPre) &Msg&High) &_).
pose proof(Ygby s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo N X Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(reached_trans _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ AtEn))as Clock.
assert(Aen:Y7 en).
{ refine(Ywj input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(Yey pre en ev rec Same Stack)as St.
pose proof(YT8 _ _ _ _ Up(YQo _ _ _(proj1(proj1(proj2 X)))))as Log.
assert(PreChain:YaI pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Y8V s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws&item&labels&Work&PW&Placed&Loc&Prefix&Gap0&Regions).
destruct(Y6i pre bs pl rows n bo arr tx log buf address msg fence first lo labels Regions(proj1 IxPre)OrderPre MarkPre)as(Tables&Journal).
pose proof(Y1z s h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YA8 en).
{ refine(Y5j _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(YZ3 h pre u ev(Yax op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(Yght pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YVB h pre u en ev(Yax op)target bs tx msg fence first Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.
assert(BaseLow:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Floor;lia).
assert(Initial:Yn4 s pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros w q list0 P0 G0 F0 C0;exact(conj(proj1(proj2 Ok)list0 F0)(proj2(proj2 Ok)w q kb C0)). }
pose proof(YgxR pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(YhI5 pre bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop ev sys input ctxt s0 k lower en mid rec D U P Root AtEn Before After SP Layout Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt(YI _ _ _ _ Exec Mh)Gpre E Good L0 PL BO BA FL Nib(Yj3 input ctxt s0 k sys driver head D Root Path)Inp FP FB(YRv pre bs pl rows n bo arr tx log builder msg fence first JointPre))as Heap.
destruct(YhIN pre bs pl rows n bo arr tx log builder msg fence first ev a b New)as(BA0&BK0).
assert(LenLog:Ypu en ev rec).
{ unfold Ypu,Yj;rewrite(f_equal fst Same:memory en=memory pre);exact Log. }
assert(Cen:YaI en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (YhJ pre en ev rec _(f_equal fst Same) (proj2(proj2 PreChain))))). }
assert(K:forall i,Yj en ev i=panSem.Word(Y8(memory pre)ev i)).
{ intros i;unfold Yj;rewrite(f_equal fst Same:memory en=memory pre);exact(Ybs pre ev i). }
destruct(YhIM input ctxt s0 k lower en mid ev rec tail root stack _ _ D U P Here Clock(K 168)(K 176)BA0 BK0 Cen N Men Aen Fr Sep St LenLog(YgbX false en mid ev rec(proj1 Men)Aen Fr Sep St LenLog Logic.I Gen)Rows)as(ch&cr&ActC&CurC&Fc&LowC&GapC&AA&AK).
refine(YhIO pre mid bs pl rows n bo arr tx log builder msg fence first ev ch cr Heap(proj1(proj1(proj2 Gpre))) (proj2(proj2 New))ActC CurC Fc LowC GapC AA AK _).
destruct Post as(e&c&S0).
exists e,c;exact(Yra t mid e c(eq_sym(eq_trans(End value Ret)Out))S0).
Qed.
End Qbyd.
Module Qbye.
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
Import QFe QZY Qjn QgW QbfY Qbnk Qbkl Qhb Qfk Qyx QFt QbNy QC8 QbWV QFh Qat QT Qan Qvk QaF Qbj QaE Qa9 Qai QJ Qab QN Qdm QG Qay Qae Qba.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhIQ input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun x:S=>Yn4 s x bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(Yh guestFn_start_child)en ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl d=Yl s ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->Yci en bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->reached root a site en ->globals en=globals a|+ (strlit "scratch_ptr",ValWord m) ->scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->creation_trace en ca z ->Yl t=Yl z ->storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->storage_layout boot t bs pl rows n bo arr tx log buf address msg fence first lo kb/\Step t.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After Reach Gl Low Outside Trace End Stored Old.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall ws item L,Ych a ws bs ->Yhe bs pl bo tx log msg fence L item ->YbK a bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->YbQ a ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbK t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\ YbQ t ws item kb bs pl rows n bo arr tx log builder msg fence first/\Ych t ws bs).
{ intros ws item L Placed Gap Ra Ca.
pose proof Stored as(w&q&_&Work&_&_&_&C&_).
destruct(live_cache_unique a ws item w q(proj1 Ca)(proj1 C))as(-> & ->).
destruct(Ylq a ws bs item(proj1 Ca)Placed)as(Base&Span).
pose proof(YbJ _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(YgyI input ctxt initial k sys d en z ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock(YjF boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Tables K Floor Order High After Work Base Span Gap _ _ Trace)as Result.
- pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(Yxr a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+constructor;[exact H|unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(YyK ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Outside;lia.
- destruct Result as(Rz&Cz&Band).
refine(conj(YcW z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End Rz) (conj(YcT z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Cz)_)).
apply(Yhn a t ws bs item kb pl rows n bo arr tx log builder msg fence first Ca Placed).
pose proof Ca as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max.
intros q Bottom Top;rewrite(f_equal memory End:memory t=memory z),(Band q ltac:(lia)Top);apply Outside;lia. }
split.
- destruct Stored as(ws&item&L&Work&PW&Placed&LL&C&Gap&Rows).
destruct(Move ws item L Placed Gap Rows C)as(Rt&Ct&Pt).
exists ws,item,L;exact(conj Work(conj PW(conj Pt(conj LL(conj Ct(conj Gap Rt)))))).
- intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Ra&Ca).
pose proof Stored as(w&q&_&_&_&Pa&_&C&_).
destruct(live_cache_unique a ws item w q(proj1 Ca)(proj1 C))as(-> & ->).
destruct(Move ws item L Pa(proj1 Gap)Ra Ca)as(Rt&Ct&_);exact(conj Rt Ct).
Qed.
End Qbye.
Module Qbyf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 QbcB QY8 QVL Qbbt Q7r QbcD QGb Qbwb QC8 QbWV Qat QT QU QkL QbZ Qao QaE QaY QQ Qac QJ Qab Qaj Qbv Qae0 QaQ QN Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhIR(start x t:S)ev rec ca kb:let a:=(ev+n2w 112)%w in mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya x(strlit "contract_address")ca ->YxS x(Y8(memory x)ev 168)ca ->Live ev rec a x ->evaluate(Yuy,x)=(None,t) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga)Write Layout.
destruct(YkJ x ev rec 112 Fr Gap(proj1(proj2 Wa))eq_refl)as(_&_&_&_&Cell).
unfold Yuy in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")YoW p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as<-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[YoW extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look]. }
exact(YjF start z(set_locals(locals x)z)bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl(YhF1 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a YoW p l sh _ M Fr Gap Cls Before After Lx Bf Ga Cell Enter Body I(ex_intro _ ca(conj Arg Safe))Layout)).
Qed.
Definition YhIS(start:S)kb(post last:S)ev rec ca o:Prop:=exists u w final,reached after_sender post Yhq u/\Yl u=Yl post/\ evaluate(Yuy,u)=(None,w) /\reached after_sender post YgXy w/\ Ya w(strlit "contract_address")ca/\Live ev rec(ev+n2w 112)%w w/\ storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb/\ record_words post w rec/\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\ (exists owns,YZ w bs tx msg fence first owns/\owns ca 24) /\ evaluate(YgXy,w)=(o,final) /\Yl last=Yl final.
Theorem YhIT(start:S)kb(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya post(strlit "contract_address")ca ->YxS post(Y8(memory post)ev 168)ca ->Live ev rec(ev+n2w 112)%w post -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) -> (exists owns,YZ post bs tx msg fence first owns/\owns ca 24) ->storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgXn post last o ->YhIS start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Warm.
destruct(YgY2 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o M Fr Gap St Before After Key Safe L Flow Own Warm)as(u&w&final&At&Eq&Call&Site&Kw&Lw&Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya in Kw;rewrite(Yh8 _ _ _ _ Call)in Kw;exact Kw).
assert(SafeU:YxS u(Y8(memory u)ev 168)ca).
{ change(YxS(Yl u)(Y8(memory(Yl u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u Fr Gap Cls Before After(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
exact(YhIR start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call(YjF start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)).
Qed.
End Loss.
End Qbyf.
Module Qbyg.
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
Import QC9 QbcE QY8 Qbyf Qfk Qbbt Qyx Q7r QbcD QbcS Qbna QbmU QC8 QFh Qat QT QU Qfb QbZ Qan Qao QaE QQ Qa9 QYh Qac Qai QJ Qab QY QaQ QN QG Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhIU(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YUQ v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\ storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q ->memory v q=memory post q) /\ (exists owns,YZ v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YUQ,v)=(o,final) /\Yl last=Yl final.
Theorem YhIV input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhIS s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->YhIU start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(u&w&fin&_&_&_&At&Key&L&LayoutX&_&High& (owns&R&Own) &Run&Exit).
destruct(YgY4 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YgYP input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(YhI w en bs tx msg fence first owns eq_refl R)Own))Le Read)as((more&Rz&Oz) &Lz&Keep).
exists v,final;refine(conj(reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq w ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:Yr1 en z ws bs).
{ exact(Ygxo ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work(ex_intro _ owns(conj(YhI w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhn w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(YcS s ev rec St)Q))).
- exists more;exact(conj(YhI z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qbyg.
Module Qbyh.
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
Import QbcU QHE QY8 Qbyg QJb Qbbv Q7r Qbmx QLm QC8 Qat QZ QU Qao Q6L QaE QQ Qi0 Qac QJ Qab QY QaQ QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhIW x z ev:YH ev ->gas_step x z ev ->refund_path x z.
Proof.
intros Fr(G&D&B&W).
refine(refund_memory x z(conj G(conj D(conj B _)))).
intros a A;apply W;intros i I;apply YqX;[exact Fr|cbn in I;lia|lia].
Qed.
Definition YhIX(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YG7 v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\ (exists owns,YZ v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YG7,v)=(o,final) /\Yl last=Yl final.
Theorem YhIY start kb post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhIU s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\YwK ev rec v last/\refund_path v last) \/YhIX start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&Lv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgYf ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YSx post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:YwK ev rec v final).
{ refine(YgWn ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Ykb List.In]in*;tauto. }
split;[|exact(refund_trans v final last(YhIW v final ev Fr(conj G(conj D(conj B W))))(YC1 final last Exit))].
exact(Yxp ev rec v final last Back(YKZ ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YgYT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YSx post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(Y0a start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhIW v u ev Fr Move)Lv)as StoredU.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qbyh.
Module Qbyi.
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
Import QC9 QbaH Qfk Qyx Q7r QbcD QbcZ QbmZ QC8 QFh Qat QT QU Qan Qao Qah QaE QQ Qa9 QYh Qac Qai QJ QaW Qab Qaj Qfn QY QaQ QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition deploy_checks:=match Yh guestFn_account_deployable with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YhIZ input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,YZ st bs tx msg fence first owns/\owns target 24 in storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->exists x last,reached(Yh guestFn_account_deployable)en deploy_checks x/\Ya x(strlit "addr")target/\ Held x/\C x/\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\ evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yl z=Yl last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(Ylz o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(YgYr input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys(reached_trans _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al(ex_intro _ owns(conj(YhI en e bs tx msg fence first owns eq_refl R)Own))Le Get)as((more&Rm&Om) &Lm&High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(YhI mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq en ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof Live as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique en ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhn en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Le as((_&_& ((Ix&_) &_) &_) &_).
destruct(YWf e bs tx msg fence first target(ex_intro _ owns(conj(YhI en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk&Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaP _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
pose proof(YgvX input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.
End Qbyi.
Module Qbyj.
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
Import QC9 QbcU QHE QY8 Qbyh Qbyi Qbcb Qbbt Q7r QbcD QC8 QbWV Qat QZ QT QU QkL QbZ Qan Qao QaE QQ Qa9 QYh Qac Qai QJ Qab QY QaQ QN QG Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhIa(start:S)kb(post last:S)ev rec ca o:Prop:=exists x exit z v final,reached after_sender post deploy_checks x/\Ya x(strlit "addr")ca/\ Live ev rec(ev+n2w 112)%w x/\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj x ev i=Yj post ev i) /\ (exists owns,YZ x bs tx msg fence first owns/\owns ca 24) /\ evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\ Yl z=Yl exit/\reached after_sender post gc_t2 z/\ Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\ evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem YhIb input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhIX s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->YhIa start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(w&fin&At&Key&L&Stored&Rec&Fields& (owns&R&Own) &Run&Exit).
destruct(YgYu w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YhIZ input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(QbWV.YjF start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored) (ex_intro _ owns(conj(YhI w en bs tx msg fence first owns eq_refl R)Own))Le Read)as(x&exit&SiteX&KeyX&Held&Lx&StoredX&Keep&Rest&Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YSx w x x ev rec Fr Gap Keep Self)as(Rx&Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End Qbyj.
Module Qbyk.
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
Import QC9 QbcU QHE QY8 QbaH Qbyj Qbci Qbnc Qfk Qbbt Qyx Q7r QbcD Qbcm QbmU QC8 Qbcp QFh Qat QZ QT QU QkL QbZ Qan Qao QaE QQ QYh Qac Qai QJ Qab Qaj QY QaQ QN QG Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhIc(start:S)kb(post last:S)ev rec ca o:Prop:=exists z v final,reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\ FLOOKUP(locals z)(strlit "deployable")=Some v/\ Live ev rec(ev+n2w 112)%w z/\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj z ev i=Yj post ev i) /\ (exists owns,YZ z bs tx msg fence first owns/\owns ca 24) /\ evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem YhId input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca ->YhIa s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->YhIc start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al(x&exit&z&v&final&At&Key&L&Stored&Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End).
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q0&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q0(proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>YZ u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u/\Hold u/\Yr1 x u ws bs/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(I&H&Band&Keep).
refine(conj(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I) (conj(YhI a b _ _ _ _ _ _ E H)(conj _ _))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl)))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YgZS _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm&Rm&Bm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YWf m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
pose proof(Ygxz ws m y ca r bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q))))).
destruct(Move y a Ea Oy)as(La&Ra&Ba&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)as(Held&Hb&Lb).
pose proof(Ygxy ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q)))))). }
destruct(Move exit z Ez Result)as(Lz&Rz&Bz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YSx x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- pose proof Lz as((_& ((R1&C1) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End Qbyk.
Module Qbyl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdG QC9 QbdM QbnW QbdL QBJ Qbwx QbeO QbdF Qfk Qyx QbWm Q7r QQx Qbcs Qbfz QdU QGb QYz Qbmx QLm QbYf QbYg QTq QQh Qbwb QC8 QbWV QFh Qat QZ QT Qag QkW Qaw Qd3 QbZ Qan QaF Qao QbI Qah QaE QfJ QbEz Qcm Q4F Qbm Qqf QdI Qmf QQ Qa9 QfH Qac Qai Qaq QJ Qab Qaj QY QlJ QN QG Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yw8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvl s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhIe input ctxt s0 k sys d lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yl h=Yl s ->evaluate(Qbcs.creation_cut early second,h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YeN ev rec watch ->Ye3 ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcD bs tx msg fence first s ev ->Live ev rec watch pre/\record_words s pre rec/\ storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(reached_trans _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Out:YgaW s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(Ygaa s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second Mh _ Floor Ygaz Ygb1).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yaj _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yaj _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb5;rewrite A,B;exact Scratch.
}
pose proof(YhFV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YH5 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH4 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymi s x ev msg) ->(Links ev z/\Tables z/\Ymi s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YqY s x z ev msg Saved(YR1 x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyh _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzE x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ymi s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Y0a start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ylk s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YgZa s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h early second Mh _ Pair h r pre(reached_root _ _)_ Run Flow).
2:{
split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(YjF start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyh _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC1 s h H));split;auto|].
exact(YPH s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z -> ((Ylk s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y7 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x/\YN q f args).
{ destruct early;[exact(YgZ YNb _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeV(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(Ygdh s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YghJ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body)as(Lz&W&_).
apply Join;[exact Lz|exact(Yq7 s x z rec Rx W)|].
destruct Lx0 as(ws&item&items&Work&PW&Placed&Loc&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&End).
pose proof Layout as(w&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof I0 as((_& ((_&CC) &_) &_) &_).
pose proof Lz as((_& ((Rz&Cz) &_) &_) &_).
destruct(live_cache_unique x ws item w q(proj1 Cx)(proj1(CC w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj Loc(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo ws input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body Low End Work)as Band.
intros q0 Low0 High0;apply Band;lia. }
subst f.
{ destruct(YgZ Yjy _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YhF0 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yq7 s x z rec Rx(Y57 start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YYP start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y5W _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YqY s x z ev msg Saved(conj Low High))).
- exact(proj2(YGx start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
Qed.
End Loss.
End Qbyl.
Module Qbym.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 QBJ Qbyl Qbbt Q7r QQx Qbfw QGb QbYn Q8M QbYf QTq QC8 QbdV Qbdk Qat QZ QT Qd3 QbZ Qd5 Qan QaF Qao QbR QbI QaE QfJ Qbm Qmf Qa9 QbF Qai QJ Qab QN QG Qae Qas Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yw8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvl s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhIf input ctxt s0 k sys d lower h pre second r ev rec kb tail root stack l hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yl h=Yl s ->evaluate(creation_prefix second,h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->YaI s ev rec tail ->Yn s hp ->w2n hp<=scratchStart ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YeW bs tx msg fence first s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\YBJ s pre ev rec/\ YeW bs tx msg fence first pre/\ storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow Before After Buf Arena Fr Gap St Nest Xs Chain Hp Hi LayoutTick Init Seed Old.
pose proof(proj1 Old ev(proj1 Chain))as Target.
destruct Init as(a0&b0&Linked).
pose proof(ex_intro _ a0(ex_intro _ b0 Linked):Ykx s bs pl rows n bo arr tx log builder msg fence first ev)as Init.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->YeN ev rec' watch ->Ye3 ev rec' watch ->cellP s ev rec' watch(memory s watch) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre/\ QGb.record_words s pre rec' /\storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros rec' watch Gap' Cls Hand Cell.
exact(YhIe s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow Before After Buf Arena Fr Gap' (proj1 Cell)Cls Hand Cell LayoutTick Init Seed Target). }
destruct(YkJ s ev rec 112 Fr Gap(proj1 Xs)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre&Keep&LayoutPre).
pose proof LivePre as(((Pres&Stack&_&Slot) & (Data&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_).
assert(Ok:YD2 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
pose proof(Ygby s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj s msg i).
{ intros i[<-|I];[exact Msg|].
refine(YXd s pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
refine(conj LivePre(conj Keep(conj Up(conj _ LayoutPre)))).
refine(YghA s pre ev rec tail root stack bs tx msg fence first Chain Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y4g _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
Qed.
End Setup.
End Qbym.
Module Qbyn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QT Qa5 QaI QbF Qbd QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
End Qbyn.
Module Qbyo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QhU QZY Qyx QbNG QC8 QbWV Qat QT Qag QU QbFB QfX QaF QfE QaE QaU QbF8 QQ Qbd QaA Qb9 Qcp QJ Qab Qaj QrL QgM QN Qap Qad.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhIg(start s u:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) -> (forall h t r,reached Yz s(Yh(Yax op))h ->Yl h=Yl s ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t)) ->Q u.
Proof.
intros Q M Before After K Fetch Call Step.
destruct(YaD YF Yz s)as(j&W).
pose proof(Yix _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgS s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfXi _ s _ z op rv C Cen Hop DL Run)|exact(YfXQ _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(YjF start t(set_locals(locals s)z)bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfXj _ s _ z op exn C Cen Hop DL Run)|exact(YfXR _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout&Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YI _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YjF start t entry bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin Layout)as(ws&item&items&Work&PW&Placed&Loc&Cache&Sep&Rows).
destruct(YiC t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev&Cur&Empty&_).
destruct(Yup entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
apply(YjF start last u bs pl rows n bo arr tx log buf address msg fence first lo kb Before After End).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Sep _)))))).
+apply(Yhn entry last ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Words;change(w2n Yy)with scratchStart in Max;lia.
+refine(YyK ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first entry last _ _ D B _ Cache).
*intros key J0;apply Keys;apply in_or_app;now left.
*exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
*intros q Bound;apply Words;lia.
+apply(Yfut bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items Before After entry last(Yh guestFn_frame_exception)_ Rows Exec).
*intros key In;apply Keys;apply in_or_app;now left.
*intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _((Yh guestFn_frame_exception),entry)(proj1 Mz)_ _ _ Exec);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
*intros q Bound;apply Words;lia.
Qed.
End Qbyo.
Module Qbyp.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QC9 QnS Qbc7 QBJ QZZ Qbyl Qbym Qb8T Qbyo QbWZ Qbbt Q7r QQx Qbcs QbgH Qbfw QGb QC8 QbWV QbdV QRU Qat QT QkL QbZ Qan QaF QbL Qao QaG QfE QyX QaE QaU Qn2 Q4F Qmf QaN QQ QaI Qbd Qac Qai Qb9 Qcp QJ Qab Qaj QY QN QG Qay Qa6 QdU Q4j QbF QbR QbTl Qbmu.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhIh(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaB s ev rec ->YcD bs tx msg fence first s ev ->Ypu s ev rec -> (exists tail root stack,YaI s ev rec tail/\nested_frames root stack((ev,rec)::tail)) -> (forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->caller_path Yjy(YDi second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbT ls rt ->reached(creation_body second)h YbT en ->Y21 u en mid y r ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YBJ s pre ev rec ->YeW bs tx msg fence first pre ->Q pre ->evaluate(YbT,en)=(o,mid) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgiH en mid ev bs tx msg fence first o ->Q y/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp y).
Theorem YhIi op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yr6 msg tx s ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->YhIh start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old Layout Good SP Next.
pose proof Old as(Target0&Marks&_).
destruct(YgwY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhIg start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb Ms Before After ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yh(Yax op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykx s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkL bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
pose proof(YhIf s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
destruct(YRe h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_&St&_) &_) &_) &_&_&_&Y).
split;[exact Y|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAr _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yl pre=Yl en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Yn6 bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YE en ev)by(unfold YE;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbT,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl y=Yl mid))as(o&Body&Flow&Throw).
{ destruct(YgXa en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
split;[exact(YjF start pre y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Y LP)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(YiC pre y ev rec(f_equal(@Yx _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YkJ s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.Ydy in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhIe s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E) (YQo _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow _).
change(w2n hp<=scratchStart)in Hi.
exact(YgiI en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qbyp.
Module Qbyq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf5 Qbyk QbcU QHE QY8 Qbyh QAB Q7r QdU Qbmx QC8 Qat QZ QT QU Qao QaE QQ Qac QJ Qab QY QaQ QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhIj(start:S)kb(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yh guestFn_increment_nonce)en/\ Ya en(strlit "addr")addr/\Ycv bs tx msg fence first en addr/\ Live ev rec(ev+n2w 112)%w en/\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj en ev i=Yj post ev i) /\ (exists owns,YZ en bs tx msg fence first owns/\owns ca 24) /\ evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\ Yl after=Yl fin/\Ya after(strlit "contract_address")ca/\ Ya after(strlit "sender_address")addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yl last=Yl stop.
Theorem YhIk start kb(x z last:S)ls rt val addr ev rec ca o:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhIc s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->YhIj start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&v&final&At&CA&Val&L&Stored&Rec&Fields& (owns&R&Own) &Run&End).
pose proof(YgfP x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(YgfS u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G) (conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D) (conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YgYT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(YSx p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
pose proof(Y0a start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhIW p en ev Fr G)Stored)as Storage.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ymg bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj Storage(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own)) (conj Body(conj Out(conj _(conj _(conj(reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End Qbyq.
Module Qbyr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QC9 Qbdr QbcA QgW Qfk Qbbt Qyx QGC Q7r QbcD QbgN QdU QbmZ QbmU QC8 QFh Qat QT QU QkL QbZ Qan Qao Qah QaE Qgy QQ Qa9 Qi0 Qai QJ QaW Qab QY QnA QN QG Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhIl input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in reached QG.entry_call start main sys ->reached main sys YbT en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yl pre=Yl en ->Live ev rec a pre ->YJE en x ev ->reached YbT en(Yh guestFn_get_account)g ->Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post.
pose proof(proj1(YgiW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls z val target D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_& ((Rz&Cz) &_) &_) &_).
destruct(YkJ s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YJE pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YJE;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en), (f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YgcM s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq pre ws bs item(proj1 Cx)Placed)as(Low&End).
pose proof Layout as(w&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique pre ws item w q(proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(Yhn pre post ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
assert(High:w2n bs<=scratchStart).
{ destruct(proj1(proj1 Ix))as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Hi;lia. }
enough(Band:Yr1 g z ws bs).
{ intros q0 Low0 High0;change(memory z q0=memory pre q0).
rewrite(Band q0 ltac:(lia)High0).
apply(proj2(proj2(proj2 Frame)));intros i I;apply YqX;[exact Fr|cbn in I;lia|lia]. }
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yec g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YpH g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygl g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgvQ input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Run(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Addr Low End(proj1(proj1 Ix))).
+assert(Key:Yci g bs tx msg fence first target).
{ refine(Ycf en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yjg en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply YqX;[exact Fr|cbn in I;lia|lia]. }
destruct(YlT g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YgvX input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first target val D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End Qbyr.
Module Qbys.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjn QgW Qbl1 Qbkl Qhb Qfk Qyx Q7r QdU QbNy QC8 Q1d Qr2 QFh Qat QT QD4 QU Qvk QaF Qao QyM QaE QQ Qa9 QJ QY QN QG Qay.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhIm input ctxt s0 k d kb ev rec(u t:S)v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)u ->mapped start ->w2n(YD bs)+64<=w2n log ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycv bs tx msg fence first u addr ->Live ev rec(ev+n2w 112)%w u ->evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yn4 s t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run.
destruct LiveU as(((_&Stack&_) & ((Rows&Cache) &_) & ((Ix&_) &Fields&Links) &_) &_).
destruct Layout as(ws&item&L&Work&PW&Placed&LL&Cx&Sep&Seed).
destruct Stored as(w&q&items&_&_&Pu&_&Cu&_).
destruct(live_cache_unique u ws item w q(proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(Y6i u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)as((RM&Index&Floor&All) &J).
pose proof At as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YkZ input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
assert(Kind:YoB tx addr \/Yci u bs tx msg fence first addr).
{ destruct Key as[[Older|Upper]|Made];[left;left;lia|left;right;exact Upper|now right]. }
destruct(YgxJ u t bs pl rows n bo arr tx log builder msg fence first v addr M RM Index Floor All Order K Before After J Cap Arg Kind Run)as(_&_&_&_&_&_&Band).
assert(Step:forall w q labels,Ych s w bs ->QbNy.Yhe bs pl bo tx log msg fence labels q ->Qvk.YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels ->YbQ s w q kb bs pl rows n bo arr tx log builder msg fence first ->Qvk.YbK t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels/\ YbQ t w q kb bs pl rows n bo arr tx log builder msg fence first).
{ intros w q labels Pl Gap0 Rs Cs.
destruct(Ylq s w bs q(proj1 Cs)Pl)as(Low&Top).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u t v addr labels w q kb M0(reached_trans _ _ _ _ _ _ Site Path)Low Top Gap0 Order High After(conj RM(conj Index(conj Floor All)))K(Rows labels Rs)(Cache w q kb Cs)Arg Key Run). }
split;[|intros w q labels Pl G;exact(Step w q labels Pl(proj1 G))].
destruct(Step ws item L Placed Sep Seed Cx)as(Rt&Ct).
exists ws,item,L;refine(conj Work(conj PW(conj _(conj LL(conj Ct(conj Sep Rt)))))).
apply(Yhn u t ws bs item kb pl rows n bo arr tx log builder msg fence first Cu Pu).
destruct(Ylq s ws bs item(proj1 Cx)Placed)as(Low&Top).
intros a L1 H1;apply Band;lia.
Qed.
End Loss.
End Qbys.
Module Qbyt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qlt QC9 QgW QA3 QTd QbcY Qfk Qbbt Qbf8 Qyx QGC Q7r QbcD QdU Qb3 QbcZ QbmZ QbgM QbmU QC8 QFh Qat QT QU QbZ Qan Qao Qah QaE Qgy QQ Qa9 QYh Qai QJ QaW Qab Qaj QY QaQ QN QkG QG Qae Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhIn input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in reached QG.entry_call start main sys ->reached main sys nonce x ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->mapped x ->Ya x(strlit "addr")addr ->Ycv bs tx msg fence first x addr ->Live ev rec a x ->(exists owns,YZ x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->exists u last v,reached nonce x(Yh guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\ Ycv bs tx msg fence first u addr/\Live ev rec a u/\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\(exists owns,YZ u bs tx msg fence first owns/\owns ca 24) /\ (forall q,w2n rec<=w2n q ->memory u q=memory x q) /\ evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns&R&Own)Run.
destruct(YkJ s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->Yl g=Yl x ->Ya g(strlit "addr")addr ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Live ev rec a z/\Yfk g z bs tx msg fence first/\ forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(Ycf x g bs tx msg fence first addr(Ya3 x g _ _ _ _ _ E)Mode)as Key.
destruct(YgYr input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_&Lz&High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg&St&_) & (_&aa&ak&Linked) & (Ix&Fields&_) &_) &_).
destruct(YlT g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk&Bk).
destruct(Yfo g ev rec St)as(sp&Sp&Low&Cap).
destruct(YgiV input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_&_&_&_&Preserve&_).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:Yec g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpH g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(YgRS input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaP _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Reads).
destruct(Ygl g bs tx addr Reads KeyArg)as(Kp&Kb).
exact(Y84 input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(YgfW x t rv addr M Arg _ Run)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&Key&Out&Edit&End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid&Preserve&High).
destruct(YgYq s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(YhI x g bs tx msg fence first owns E R))as(more&Rz&Ext).
assert(KeyU:Ycv bs tx msg fence first u addr).
{ apply(YgU z u _ _ _ _ _ addr Keep).
apply(Ymg bs tx msg fence first g z addr Preserve).
exact(YgU x g _ _ _ _ _ addr(Ya3 x g _ _ _ _ _ E)Mode). }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
pose proof Finish as((_& ((R1&C1) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhn x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yn in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia)ltac:(lia)).
rewrite<-(f_equal memory E:memory g=memory x).
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_&_& (Ix&_) &_) &_).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
enough(Band:Yr1 g z ws bs)by exact(Band q0 ltac:(lia)High0).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yec g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(YpH g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(Ygl g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgvQ input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Get(N.le_trans _ _ _ Time T)Work Floor addr Kp Kb Addr Low Top(proj1(proj1 Ix))).
+pose proof(Ycf x g bs tx msg fence first addr(Ya3 x g _ _ _ _ _ E)Mode)as Held.
destruct(YlT g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YgvX input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))))).
destruct(Yfo s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End Qbyt.
Module Qbyu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLn QDI QY8 Qbyq Qbkl Qbkm QA3 QAB Qbys Qbyt QPE Q7r QbgO QdU Qb3 QC8 QbWV Qat QZ QT QU QbZ Qan QaF Qaa Qao QaE QQ Qa9 Qac Qai QJ Qab Qaj QY QaQ QN QkG Qdm QG Qay.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhIo(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\ (exists owns,YZ after bs tx msg fence first owns/\owns ca 24) /\ Ybw after bs pl rows n bo arr tx log builder msg fence first/\ YaB after ev rec/\ storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yn4 s after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q ->memory after q=memory u q) /\ YnX u after bs tx msg fence first/\ Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\ Ycv bs tx msg fence first after addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yl last=Yl stop.
Theorem YhIp input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped start ->w2n(YD bs)+64<=w2n log ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YhIj s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->exists hit,YhIo start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Stored&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(YhIn s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca D Sys(reached_trans _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run)as(u&t&v&At&A&KeyU&Lu&StoredU& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(YhIm s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT&Step).
destruct(YgiY s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(Yfa u t after bs tx msg fence first Keep(Ya3 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yeg t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yey t after ev rec Data St)|].
split;[exact(YjF start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(Y98 s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QPE.YlP(Yl t)(Yl after));rewrite E;repeat split;intros;reflexivity. }
split.
*destruct(Yfo s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(YgP t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgU u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End Qbyu.
Module Qbyv.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import QbfA QbnY Qbyk Qbcu QbdQ QZZ Qbyp QbdS QgW Qbyg Qbyh QbfN Qbyq QbnZ Qbyr QbdU Qbyf Qbyj Qbkl Q4j QAB Qbyu QbgN QdU Qbmx QC8 Qat QZ QT QU Qaw Qhv QbZ QvH Qan QaF Qaa QbL Qao QbR QaG QfE QaE QaU QbEz Qcm Qbm QQ Qa9 QbF Qbd Qac Qai Qb9 QJ Qab QY QN Qdm QG Qay QiA.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhIq(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec after stop o ca sender,Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->Ygg2 y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaB after ev rec ->Ybw after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Yci after bs tx msg fence first ca ->Ypu after ev rec ->Yj after ev 216=panSem.Word(n2w 0) -> (exists tail root stack,YaI after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Q after ->Yn4 s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->Q y/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp y).
Theorem YhIr op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->YhIq start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhIh start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold YhIh.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit).
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YhIl s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
destruct(YgiW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(Ygxm _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund&Steps)|Warm].
- assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygxn u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St&Back).
split;[exact(Y0a start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Fresh)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(YgZg h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Yde prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start _ Yz M Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YgbF h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgbJ h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(YhIV s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow(YhIT s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o Mp Fr Sep Stack Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm))as Alive.
destruct(YhIY s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o Mp Fr Sep Before After Flow Alive)as[(v&Lv&Sv&Rec&Handles&Reject&Path)|Deploy].
{ assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygxn u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St&Back).
split;[exact(Y0a start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Sv)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ destruct Target as(pm0&addr0&P0&A0&K0&Loc).
destruct Key as(_&pm&Ptr&MsgAt).
pose proof Live as(((_&_&_&Slot) &_&_&Msg&High) &_).
unfold Yj in P0,A0,Slot,Ptr,MsgAt.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
assert(F:Yj pre pm0 32=Yj s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yj in F;rewrite F,A0 in MsgAt;now injection MsgAt as<-. }
pose proof(YhIb s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Deploy)as Checks.
pose proof(YhId s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Before After Layout Mp Fr Sep Stack Align Checks)as Collision.
pose proof(YhIk s bs pl rows n bo arr tx log buf address msg fence first lo start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YhIp s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last s ca o D Sys Site(reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce)as(hit&entry&after&stop&sender&LiveU&Band&Slots&Held&Tables&St&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(YgfY after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(Ygxl after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygxn u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy&Back).
split;[exact(Y0a start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Stored)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgTc prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(Ygg4 _ _ _ _ _ _ _ Out Body(eq_trans Exit Final)) (reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YT8 _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(YgbL _ _ _(proj1 Me)_ _ Caller).
*unfold YE;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(Yqp s after ev rec _ _(proj2(proj2 Chain)) (proj1(YqF _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yo by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End Qbyv.
Module Qbyw.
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
Import QgW QbfF Qbfr Qbye Qbnh Qbyv QKf QbfY Qblz Qbkl QA3 Q4j QdU QC8 QbWV Qat QZ Qhg QT QU QbZ Qan QaF Qaa QbL Qao Qbj QbR QFv QaE QQ Qa9 QbF Qac Qai QAI QJ QaW Qaj QY QnA QN QkG Qdm QG Qay Qba.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhIs(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached Yz s Yfw z/\evaluate(Yfw,z)=(Some(panSem.Return v),last) /\ mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ YiX z(strlit "csnap"::YfT) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yj z m 16=panSem.Word sender/\Yj z m 32=panSem.Word ca/\ Ybw z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ycv bs tx msg fence first z sender/\Yci z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ scratchStart<=w2n rec/\YaB a ev rec/\YaB z ev rec/\ Ypu a ev rec/\Yj a ev 216=panSem.Word(n2w 0) /\ (exists tail root stack,YaI a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\ storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yn4 s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start last bs pl rows n bo arr tx log buf address msg fence first lo kb.
Theorem YhIt op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->YhIs start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhIq start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold YhIq.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(YgyF a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YggD a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YggX en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YguC input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhIQ input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
destruct(Yfo a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Yggq a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
destruct(Ygfo en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(YjF start z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Sz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(Yey z y ev rec(f_equal(@Yx _)E)Ready))))). }
split;[|intros;destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];congruence].
refine(YjF start last y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_trans Back Exit)_).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach(reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfT ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
apply(Next a z last ev rec ca sender sp m v).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0&H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgU a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yjg a en bs tx msg fence first owns R(YbJ _ _ _ _ NextA) (reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qbyw.
Module QMD.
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
Import QDI Qbnf Qbng QJO Qbyw Qbfh QJP Qbfg Qbkl Qbkm QA3 Qfk QbWZ Qyx QxH QbgR QdU Qb3 QbmU QC8 QbnN QFh Qat QZ QT Qag Qan QaF Qaa QbL Qbj QaE QQ Qjq Qai Qb9 QJ QaW Qab QY QN QG Qae Qba Qas.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Y0Y:forallb(fun k=>forallb(Qag.entry_ok k Yd1c)(functions guestAst) &&Qag.keeps_key k Yd1c(Yh guestFn_frame_open))Yro=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
Theorem YhIu input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycp s ->YhIs boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
unfold YhIs.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Yggg Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZj input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWE op opened entry m ca ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YNE bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWD op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:YnX z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya3 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgU z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key Yro ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)Y0Y key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:Yn4 s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(YgxN s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al(conj(N.le_refl _)Lim) (eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
pose proof(YgyE z bs pl rows n bo arr tx log s buf address lo kb msg fence first sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(Last:Yn4 s last bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Y98 s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final last _ Final).
refine(conj(f_equal snd End)(conj _(conj _ _))).
- rewrite Dl,Df,(YbJ _ _ _ _ At);exact(YbJ _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst End:memory last=memory final). }
destruct(Y9A s bs pl rows n bo arr tx log buf address msg fence first lo boot parent kb Layout Good E0)as(w&q&list0&P0&G0&F0&C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid&CacheMid).
destruct Stored as(ws&item&L&Work&PW&Placed&Loc&Prefix&_).
destruct(live_cache_unique z ws item w q(proj1 Prefix) (proj1(proj2(Prior w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;refine(conj Work(conj PW(conj _(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
apply(Yhn z last ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
destruct(Ylq z ws bs item(proj1 Prefix)Placed)as(Bot&Top).
assert(Name:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite Keys by(cbn[Yro List.In];auto 8).
destruct Prefix as((_&_&_&_&_&N0&_) &_);exact N0. }
assert(Band0:Yr1 z entry ws bs).
{ intros q I Jq;apply Lower.
pose proof(proj1 Tbl)as(hp1&old1&fresh1&warm1&_&_&Lim1&BT&TF&FM&MF&FH&_).
change(w2n hp1<=scratchStart)in Lim1;lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log builder msg fence first ws sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Bot Top Work(proj1 Work)Name Band0 Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as(_&Band).
intros q I Jq;rewrite(f_equal fst End:memory last=memory final);apply Band;lia.
Qed.
End QMD.
Module Qbyx.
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
Import alignment.
Import QT QN Qae Qad Qcm QaD QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qc4 Qak ProtectedGlobal QaN Qaz.
Import extra.
Import Parameters.
Import Qas QxO Qak Qab Qaf Qcz QIL QaxN QjN QRj QZy QaxO.
  Theorem YhIv {F}(s t:state 64 F)ret:mapped s ->Y7 s ->evaluate(Yh guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->exists key hp,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals t)Yeo=Some(ValWord key) /\Yn t hp/\ w2n hp=w2n key+128.
Proof.
intros M A Run;destruct YeIW as(Checked&Good).
destruct(YeIT _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u&last&Path&At&_&Tail).
destruct(Ykm _ _ _ _ _ Path _ _ Tail)as(z&Same&Exit);rewrite Run in Same;injection Same as<-.
destruct(YfM _ _ _ _ _ Path)as(c&Prefix&SameGlobals).
destruct(Yafc YzW YJD _[]Good s c None M A(fun k I=>False_rect _ I)Prefix Logic.I)as(key&fp&sp& (H&_) &Base&Limit&_&_&_&Al&_).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YaE(Yl8 Yeo 32)_ u last ret eq_refl Tail)as(b&Key&Rest).
destruct(Ytl u b Yeo 32 key C H Limit eq_refl Key)as(Grow&High&_&G).
set(next:=Yac key(n2w 32))in*.
destruct(YaE(Yl8(strlit "pre_hdr_buf")96)_ b last ret eq_refl Rest)as(y&Header&End).
assert(P:Yn b next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Ytl b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' &High' &_&G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
exists key,(Yac next(n2w 96));refine(conj Base(conj Al(conj _(conj _ _))));[| |].
- change(FLOOKUP(globals(Yl t))Yeo=Some(ValWord key));rewrite Exit;change(FLOOKUP(globals y)Yeo=Some(ValWord key));rewrite G',G,!FLOOKUP_UPDATE;reflexivity.
- change(Yn(Yl t)(Yac next(n2w 96)));rewrite Exit;change(Yn y(Yac next(n2w 96)));unfold Yn;rewrite G',!FLOOKUP_UPDATE;reflexivity.
- apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
change(w2n key<=2952790016)in Limit.
pose proof(YcPn key 4 Al ltac:(change(dimword 64)with 18446744073709551616;lia))as First.
change(w2n next=w2n key+32)in First.
assert(Next:w2n next mod 8=0)by(rewrite First,N.add_mod by lia;rewrite Al;reflexivity).
pose proof(YcPn next 12 Next ltac:(change(dimword 64)with 18446744073709551616;lia))as Second.
change(w2n(Yac next(n2w 96))=w2n next+96)in Second;lia.
Qed.
Lemma YhIw {F}(s t:state 64 F):mapped s ->Y7 s ->evaluate(YSt,s)=(None,t) ->exists key hp,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals t)Yeo=Some(ValWord key) /\Yn t hp/\w2n hp=w2n key+128.
Proof.
intros M A Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&z&Args&Look&Ev&_& ->).
assert(Fn:FLOOKUP Yi(strlit "evm_init")=Some([],(Yh guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YhIv(set_locals ls(dec_clock s))z v M A Ev)as(key&hp&B&Al&K&P&Range);exists key,hp;refine(conj B(conj Al(conj K(conj P _))));lia.
Qed.
End Qbyx.
Module Qbyy.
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
Import alignment.
Import list.
Import extra.
Import Parameters.
Import Qbq QxO QT QZy Qav Qc4 QaxP Qbo QQ QJ QY QaxO QN QG Qlq Qae Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qb8V QbGt Qbyx.
Definition YhIx {F}(x u:state 64 F)p:=reached YE7 x p u/\ exists key hdr hp,FLOOKUP(globals x)Yeo=Some(ValWord key) /\ FLOOKUP(globals x)header_key=Some(ValWord hdr) /\Yn x hp/\ w2n hdr+96<=w2n hp/\w2n hp=w2n key+128.
Lemma YhIy {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YSm Y3y a&&arena_check YzW a)xs=true ->mapped e ->Y7 e ->YSm p=true ->reached(YRz xs)e p u ->let x:=YT5 e(List.app xs[YSt])in reached(YRz xs)e YE7 x/\YhIx x u p.
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(Yeze YSt YE7 e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
destruct(YhIw e t M A Run)as(kb&hp&_&_&B&Ptr&Eq).
destruct(YfcJ e t M A Run)as(hdr&top&W&H&Bound).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
unfold YT5;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
split;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run)]|].
split;[exact R|exists kb,hdr,hp;split;[exact B|split;[exact W|split;[exact Ptr|lia]]]].
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(Yeze a(YRz rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YI _ _ _ _ Run M)(YvQ YzW YJD _ Good e mid None M A Run Logic.I)Mark R)as(Seen&End).
unfold YT5;cbn[List.app List.fold_left];rewrite Run;split;[|exact End].
eapply reached_trans;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run)]|exact Seen].
Qed.
Theorem YhIz {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YSm p=true ->reached QG.entry_call start p u ->reached QG.entry_call start YE7(Y7H start) /\YhIx(Y7H start)u p.
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq Ygu(YRz Y94))en p u)in Tail.
destruct(Yeze Ygu _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(YhIy Y94 mid u p ltac:(vm_compute;reflexivity)(YI _ _ _ _ Mem M)(YyQ en mid M Base Mem)Mark Rest)as(Seen&End).
unfold Y7H,YT5;fold en;cbn[List.fold_left];rewrite Mem;split;[|exact End].
eapply reached_trans;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact(seq_right_run _ _ _ _ Mem)]|exact Seen].
Qed.
End Qbyy.
Module Qbyz.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QtD QoF QT Qag QbG8 Qav Qan Qcg QbH Qke QbGA QQ Qfa Qfm Qut QaZ Qaf Qaq QJ QaS QlJ QN Qlq QuT Qgj Qae.
Open Scope N_scope.
Import panLang.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import alignment.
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
Import alignment.
Import list.
Import extra.
Import Parameters.
Import QoF QT Qag Qaw Qav Qah Qc4 Qbo QQ Qaf Qaq QJ QaS QaxO QN QG Qlq Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Definition YhJ0(p:prog 64):=match p with|Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "fork_init") |_=>false end.
Example fork_prefix_marks:forallb(YaG YhJ0 Y3y)(functions guestAst)=true/\ forallb(YaG YhJ0 writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YhJ1 {F} p q(e u:state 64 F)target:YhJ0(Seq p q)=false ->code e=Yi ->excludes_site YhJ0 Y3y p=true ->YhJ0 target=true ->reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros Skip C Check Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaS _ _(proj1 fork_prefix_marks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Local Definition before_ripe:=fst(split_sequence 6 YE8).
Local Definition from_ripe:=snd(split_sequence 6 YE8).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "ripemd160_init")|_=>false end.
Local Example late_checks:forallb(YaG YhJ0 YRo)(functions guestAst)=true/\ init_spine YhJ0 YRo 6 YE8=true/\ init_spine YhJ0 YRo 2 from_ripe=true/\ forallb(YaG ripe_mark writer_family)(functions guestAst)=true/\ forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)YYn=true/\ excludes_site YmN YmT after_blake=true/\ check_marks[]after_blake=true/\Yg2 after_blake=true/\ forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 Yp4)) && (snd gc<=?w2n YG))YYn=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Theorem YhJ2 {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase -> (forall key span,In(key,span)YYn ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->YhJ0 p=true ->reached Yp4 s p u ->exists hp,Yn u hp/\YHS u(w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed&First&Next&Ripe&Keeps&NoInit&Marks&Pure&Old).
change(reached(Yh guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(YhJ1 Ygu _ s u p eq_refl(proj1 M)eq_refl Mark Path)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M)as Ma.
destruct(YhJ1 Yne _ a u p eq_refl(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YhJ1 YnI _ b u p eq_refl(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwq s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(YI _ _ _ _ Sponge Mb))as Cc.
destruct(Ybd1 _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d&Before&T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(YcRV 6 YE8 c d Before)as ToD.
pose proof(YJ _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem&Early&Mk&Wr).
assert(Heap:YaK(w2n YG)(globals d)).
{ refine(YnV YE8 c(w2n YG)Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(YaS _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex. }
destruct Heap as(hd&Ptr&Low&High).
assert(Members:forall key span,In(key,span)YYn ->In(key,span)statT).
{ unfold YYn,statT;cbn[In];tauto. }
assert(Initial:YHS d(w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K&Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 Yp4),s)=(None,d))by exact(join_none _ _ _ _ _ Mem(join_none _ _ _ _ _ Sha(join_none _ _ _ _ _ Sponge Before))).
rewrite(Yap _ _(YHy _ _(Members _ _ I)) (fst(split_sequence 9 Yp4),s) (proj1 M)K _ _ Run)in G;cbn[snd]in G;rewrite(Zero _ _ I)in G.
injection G as<-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(Ybd1 _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e&Both&Tail).
change(evaluate(Seq Yfa5(Seq Yfa6 panLang.Skip),d)=(None,e))in Both.
destruct(Ya1 _ _ _ _ Both)as(mid&R&Rest).
destruct(Ya1 _ _ _ _ Rest)as(last&B&Stop).
rewrite evaluate_eqn in Stop;injection Stop as<-.
destruct(Yfa9 d mid last hd CodeD Ptr High Initial R B)as(he&Pe& (_&Max) &Rooms).
pose proof(YJ from_ripe d CodeD _ _(YcRV 2 from_ripe d last Both))as Ce.
assert(End:YaK(w2n he)(globals u)).
{ refine(YnV after_blake last(w2n he)Ce _ YhJ0(proj2 fork_prefix_marks)Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(YaS _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp&Q&Le&_);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(Yaj _ _(YHy _ _(Members _ _ I))after_blake last p u Ce(proj1(forallb_forall _ _)Keeps(key,span)I)Tail))in G.
exact(N.le_trans _ _ _(Rooms key span v I G)Le).
Qed.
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
Import alignment.
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import QT Qag QbG8 Qaw Qah Qbo Qlh Qrl QbGA QQ Qaf QJ QN QG QuT Qae.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YhJ3 input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YE7 u ->exists hp,Yn u hp/\YHS u(w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in*.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(Yab _ _ _ D).
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)YYn ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold YYn in I;unfold statT;cbn[List.In]in*;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(Ybeg key(n2w 0)guestAst _ _ false(fun Bad=>False_rect _(Bool.diff_false_true Bad))D(proj1(proj1(andb_true_iff _ _)Check))). }
destruct(YhJ2 entry u YE7 M Base Zero eq_refl Tail)as(q&Hq&Room).
exists q;auto.
Qed.
End Qbyz.
Module Qbz0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import QT Qag Qtb QbG8 Qaw Qah QbGt Qa8 Qbo Qlh QQ Qaf QJ QN QG QuT Qae Qel Qby7 QaVK QaVo Qkj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example input_globals:root_keeps YgX=true/\root_keeps Yom=true/\ keeps_key Yh2(sallow Yh2)YgX=true/\keeps_key Yh2(sallow Yh2)Yom=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qbyy Qbyz QA6 QgC QaxP QaxO.
Local Example stat_after_key:root_keeps YE7=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhJ4 input ctxt s0 k st pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB st ->YNs start pl ->Yh6 start pl ->exists digits hdr,FLOOKUP(globals st)(strlit "u256_ws")=Some(ValWord digits) /\w2n digits+640<=w2n pl/\ FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n pl/\YHS st(w2n pl).
Proof.
intros D start Site Key Dig.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab guestAst _ s0 D)as Base.
destruct(Ya4 _ _ _ _ Site)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Path:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(Yci3 HostMemory _ start _ st _ M Path Tail eq_refl)as(d&c&At&Run&Suffix).
destruct(YckN start d YgX M Base(YG6 _ _ D)eq_refl At)as(dg&Hdg&GD&_).
destruct(YhIz start d YgX M Base eq_refl At)as(Reach&Visit&kb&hdr&hp&K&GH&Ptr&Limit&Size).
destruct(YhJ3 input ctxt s0 k _ D Reach)as(base3&H3&Rooms).
unfold Yn in Ptr,H3;rewrite Ptr in H3;injection H3 as<-.
pose proof(Key kb K)as Bound.
pose proof(Dig dg Hdg)as DigitBound.
pose proof(YJ _ _(proj1 M)_ _ Reach)as C0.
destruct input_globals as(G1&G2&D1&D2).
pose proof(YJ _ _(proj1 M)_ _ At)as CodeD.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)CodeD)as Cc.
assert(Keep:forall key span,List.In(key,span)statT ->FLOOKUP(globals st)key=FLOOKUP(globals(Y7H start))key).
{ intros key span Member.
unfold root_keeps in G1,G2;rewrite forallb_forall in G1,G2.
rewrite(proj2(Yaj _ _(YHy _ _ Member)_ _ _ _ Cc(G2 _ Member)Suffix)).
rewrite(Yap _ _(YHy _ _ Member)(YgX,d)CodeD(G1 _ Member)_ _ Run).
pose proof stat_after_key as G3;unfold root_keeps in G3;rewrite forallb_forall in G3.
exact(proj2(Yaj _ _(YHy _ _ Member)_ _ _ _ C0(G3 _ Member)Visit)). }
exists dg,hdr;refine(conj _(conj DigitBound(conj _(conj _ _)))).
- rewrite(proj2(Yaj _ _ YeON _ _ _ _ Cc D2 Suffix)).
rewrite(Yap _ _ YeON(YgX,d)CodeD D1 _ _ Run);exact GD.
- rewrite(Keep header_key 96 ltac:(right;right;left;reflexivity));exact GH.
- lia.
- intros key span value I G.
rewrite(Keep key span ltac:(unfold statT;cbn[List.In]in I|-*;tauto))in G.
pose proof(Rooms key span value I G);lia.
Qed.
End Qbz0.
Module Qbz1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QdE QbGH QbGX QbBc QT QbGK Qag Qtb Qch QbG8 Qan Qao Qbz QaV QaG QbGt QaP QbGw QMl QbGD Qbg Qrl QaU QbGR QbGQ QbGs QbGa QbGl QbFz QbG7 QbG3 Qgp QZB Q8F Qgk QLO QdD Qj6 QbGL Qaf Qaq QsM QJ QbGe QLF QMC QY QN QbGE QG QuT Qae Qco QvG.
Open Scope N_scope.
Local Opaque evaluate.
  Import Qbz0 QA6 QgC.
Theorem YhJ5 input ctxt s0 k s head child bs hp a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue s ->reached prologue s YhM head ->YE head child ->YH child ->w2n YG<=w2n bs ->YNs start bs ->Yh6 start bs ->Yn head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->evaluate(YhM,head)=(r,t) ->Yah r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Front Key Digits Ptr High Above Bound Run Flow.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbGD.quiet_after_init as(_&_&_&_&K).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Init).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init QdE.prologue_requires_initialization Site)as(q&st&Q&InitAt&Path).
pose proof(Yc3 Yd7 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YhJ4 input ctxt s0 k st bs D InitAt Key Digits)as(ws&hdr&Dig&Fit&Header&Limit&Rooms).
pose proof(YJ _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YHS head(w2n a)).
{ refine(Yfa0 _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(YJ _ _ C _ _ Root)as Code.
refine(YfDv head t r(Yi6 a(memory head a))Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(YfZi head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qch.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qch.bodyof name=Qgp.bodyof name)by(unfold Qch.bodyof,Qgp.bodyof;reflexivity).
rewrite Alias in Enter|- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,reached(Qgp.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail)z ->exists hp',Yn z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(YeOI handler z name(w2n hp)y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YHS handler(w2n a))by exact HeadRooms.
assert(Caller:reached QG.entry_call start p head)by exact(reached_trans _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:YNB p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeOG input ctxt s0 k p head D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qgp.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfZn head actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(YhM)head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(YeRG input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(Yfa1 head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YEZ head h x pad)by exact RG.
assert(B:Qgp.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfZy head actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Yfs(Qgp.bodyof b2R)handler a).
{ refine(YfaY head actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhB _ handler _ Code Full(Qgp.bodyof b2R,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfaf name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaj _ _ YeON _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,reached(Qgp.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yn z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0086.QbGw.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(Yfas Yfaw kzg_in head actual als art child a(proj1 kzg_check)Yfax M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfbG head name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YhB _ handler _ Code Full(Qgp.bodyof name,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(YfbS head actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeOK input ctxt s0 k p head D Caller Mark)as(_&Layout).
exact(Yfbe head actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(Yfbw head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfEk input ctxt s0 k p head D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p head) (call_child p head _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yaj _ _(YHy _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(YfcH head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold Ylt;lia. }
assert(Full:Yfs(Qgp.bodyof name)handler a).
{ refine(Yfad head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhB _ handler _ Code Full(Qgp.bodyof name,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End Qbz1.
Module Qbz2.
Import Qan.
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
Import Qat QvH QlE Qey QN Qar Qae Qad Qb9F Qzw QZ Qaa QbW Qno QdS QwS QQ QaL.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
  Lemma YhJ6 {F}(head x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped x ->Yn x hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs x ->be t=be x -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf true;Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence -> (forall a,(w2n bs<=w2n a \/w2n YG<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory x a) ->Yj t pl 48=Yj x pl 48 ->Yj t pl 56=Yj x pl 56 ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem P48 P56(p&old&fresh&warm&Lay) (Pair& (Warm&Fields) &Early).
pose proof(Yde x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(LK:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[left;exact(YJf x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(YtT x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(Yf22 x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia)After _ LK).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros[];apply Keys;cbn;tauto.
+intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+split.
*apply(YrU x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(Yh7 x t tx Fields);intros spec I;pose proof(YC9 spec I).
unfold Yj;apply LK;right;left;unfold YA;rewrite Yo by lia;lia.
+intros a Hit;rewrite<-(Early a Hit).
destruct Hit as[Hit|(_&Bound&LowWord&_)];[|apply Mem;lia].
destruct Hit as[<-|[<-|[<-|[<-|[]]]]];[exact P48|exact P56| |];apply Mem;rewrite Yo by lia;lia.
Qed.
End Qbz2.
Module Qbz3.
Import QcR QdV Qb8X Qan.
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
Import QC8 QFh Qat QvH QaE QlE Qey QN Qar Qae Qad Qb9F Qzw QZ Qaa QbW Qno QdS QwS QQ QaL.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
Lemma YhJ7 {F}(head x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped x ->Yn x hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs x ->be t=be x -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf true;Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory x a) -> (forall a,Yezo head bs pl bo a ->memory t a=memory x a) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem Protect(p&old&fresh&warm&Lay) (Pair& (Warm&Fields) &Early).
pose proof(Yde x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(LK:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[exact(YJf x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(YtT x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(Yf22 x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia)After _ LK).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros[];apply Keys;cbn;tauto.
+intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+split.
*apply(YrU x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(Yh7 x t tx Fields);intros spec I;pose proof(YC9 spec I).
unfold Yj;apply LK;right;left;unfold YA;rewrite Yo by lia;lia.
+intros a Hit;rewrite<-(Early a Hit).
exact(Protect a Hit).
Qed.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QC9 QbWm Q7r Qbcl QC8 Qbck QFh Qat Qan QaE Qm0 Qai QJ QaW QY QkG QG Qzw Qd2 Qah QbdZ Q4j QZ QT Qag QQT Qaa Qao QQ QbF Qac Qab QN QbW Qew.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf true;Yaf false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") ||bool_decide(key=strlit "ts")then YeWe else YhK.
Local Example stable_keys:forallb(fun key=>forallb(Qag.entry_ok key(allowed key))(functions guestAst) &&keeps_key key(allowed key) (Yh guestFn_ws_storage_root_of))stable=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhJ8(s t:S)r:mapped s ->evaluate((Yh guestFn_ws_storage_root_of),s)=(r,t) ->forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf true;Yaf false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Run key I.
pose proof(proj1(forallb_forall _ _)stable_keys key I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yap _ _ Closed((Yh guestFn_ws_storage_root_of),s)(proj1 M)Checked _ _ Run).
Qed.
Import SourceSemantics Parameters.
Theorem YhJ9 head cell dir floor packet limit input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->C en ->evaluate(Yh guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->let Cat:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Cat en ->Cat z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout(((Regions&Cell) & ((Rows&Cache) &Links) &Tables&Target) &Buf&Ga)Run Cat PL O BA LowFloor FB SP NibOrder OriginHead Cen.
pose proof(proj1(proj1(proj1 Tables)))as RM.
destruct Layout as(ws&item&items&Work&_&Placed&_&Original&_).
pose proof(Ylq o ws bs item(proj1 Original)Placed)as(_&Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front&_&_&nib&Nib&Below).
pose proof(eq_trans(Yj3 input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(YaP _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(Yfo en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof RM as(hp&_&_&_&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(YgZJ input ctxt s0 k en z lower pl hp nib sp rec ret D(reached_trans _ _ _ _ _ _ Sys Visit)U P ltac:(lia)H Al ltac:(lia)SP Now(NibOrder nib Nib)Run Low Cap Sp)as(stop&Out).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
destruct Out as[_ Ptr Align Span _ Dom Byte Mem _].
refine(YhJ7 head en z hp stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit M H Ptr Align Span Dom Byte(YhJ8 en z _ M Run)Before ltac:(lia)LowFloor O BA FB _ _ RM Cen).
- intros;apply Mem;lia.
- intros x[Early|(Small&BoundX&FrontX&_&Nx)].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Mem;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+destruct(YgZJ input ctxt s0 k en z lower x hp nib sp rec ret D(reached_trans _ _ _ _ _ _ Sys Visit)U P ltac:(lia)H Al ltac:(lia)FrontX Now(Nx nib(eq_trans OriginHead Nib))Run Low Cap Sp)as(next&OutX).
destruct OutX as[_ _ _ _ _ _ _ Keep _];apply Keep;lia.
Qed.
End Qbz3.
Module Qbz4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QdE QbGH QbGX QbBc QT QbGK Qag Qtb Qch QbG8 Qan Qao Qbz QaV QaG QbGt QaP QbGw QMl QbGD Qbg Qrl QaU QbGR QbGQ QbGs QbGa QbGl QbFz QbG7 QbG3 Qgp QZB Q8F Qgk QLO QdD Qj6 QbGL Qaf Qaq QsM QJ QbGe QLF QMC QY QN QbGE QG QuT Qae Qco QvG Qby2 Qby8.
Open Scope N_scope.
Local Opaque evaluate.
  Theorem YhJA input ctxt s0 k s head child bs hp a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue s ->reached prologue s YhM head ->YE head child ->YH child ->w2n YG<=w2n bs ->Y3s start bs ->Yn head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->evaluate(YhM,head)=(r,t) ->Yah r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Front Name Ptr High Above Bound Run Flow.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbGD.quiet_after_init as(_&_&_&_&K).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Init).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init QdE.prologue_requires_initialization Site)as(q&st&Q&InitAt&Path).
pose proof(Yc3 Yd7 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YhHg input ctxt s0 k st bs D InitAt Name)as(ws&hdr&Dig&Fit&Header&Limit&Rooms).
pose proof(YJ _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YHS head(w2n a)).
{ refine(Yfa0 _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(YJ _ _ C _ _ Root)as Code.
refine(YfDv head t r(Yi6 a(memory head a))Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(YfZi head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qch.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qch.bodyof name=Qgp.bodyof name)by(unfold Qch.bodyof,Qgp.bodyof;reflexivity).
rewrite Alias in Enter|- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,reached(Qgp.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail)z ->exists hp',Yn z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(YeOI handler z name(w2n hp)y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YHS handler(w2n a))by exact HeadRooms.
assert(Caller:reached QG.entry_call start p head)by exact(reached_trans _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:YNB p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeOG input ctxt s0 k p head D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qgp.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfZn head actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(YhM)head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(YeRG input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(Yfa1 head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YEZ head h x pad)by exact RG.
assert(B:Qgp.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfZy head actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Yfs(Qgp.bodyof b2R)handler a).
{ refine(YfaY head actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhB _ handler _ Code Full(Qgp.bodyof b2R,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfaf name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaj _ _ YeON _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,reached(Qgp.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yn z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0086.QbGw.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(Yfas Yfaw kzg_in head actual als art child a(proj1 kzg_check)Yfax M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfbG head name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YhB _ handler _ Code Full(Qgp.bodyof name,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(YfbS head actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeOK input ctxt s0 k p head D Caller Mark)as(_&Layout).
exact(Yfbe head actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(Yfbw head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfEk input ctxt s0 k p head D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p head) (call_child p head _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yaj _ _(YHy _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(YfcH head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold Ylt;lia. }
assert(Full:Yfs(Qgp.bodyof name)handler a).
{ refine(Yfad head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhB _ handler _ Code Full(Qgp.bodyof name,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End Qbz4.
Module Qbz5.
Import Qbz1 Qb8W Qb8X Qbz3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QDI QbWi QT Qag QQ QJ QN Qdm Qac Qah Qat Qbes Qao QdD Qab Qaq QY QG QaG QFp Qjd Qbs Qaa Qbeu QjS Qkp Qjt Qaf QcK Qch QbD Qbex QU5 Qgk Qci Qcg Qaw QgF QxH Qbez Qbkl QaE Qan Qzw Qbz4 Qby2 QbW Qew QQT.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf true;Yaf false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") ||bool_decide(key=strlit "ts")then YeWe else YhK.
Local Example stable_keys:forallb(fun key=>forallb(Qag.entry_ok key(allowed key))(functions guestAst) &&keeps_key key(allowed key)YhM)stable=true.
Proof. vm_compute;reflexivity. Qed.
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Lemma YhJB head cell dir floor packet limit input ctxt s0 k(p:S)child sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys -> (exists q,reached(Yh guestFn_process_unchecked_system_transaction)sys q head) ->reached QG.entry_call start prologue p ->YE p child ->YH child ->sourceBase<=w2n bs ->w2n YG<=w2n pl ->Y3s start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in forall site args,YN site(strlit "run_precompile")args ->YcQ prologue p(fun u=>Ready u/\G u)site(strlit "run_precompile")args.
Proof.
intros D start Sys(q&HeadPath)Root Ev Fr BaseBs Front Input PL Before After Low O BA FB G site args Here x b ls rt r y At(Init&Old)Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Root)as Cp.
pose proof(YJ _ _ Cp _ _ At)as C.
assert(A:YE x child).
{ unfold YE;rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YhM)by(rewrite(Qch.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
destruct(YZV x y(strlit "run_precompile")args YhM ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(Range:YgD en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yab _ _ _ D)as Base.
assert(Pure:Yg2 YhM=true)by(vm_compute;reflexivity).
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base) (YhM,en)Hit Pure _ _ Run(Y1d r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Mx.
assert(Keep:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Above Below;exact(YhJA input ctxt s0 k p en child pl hp a r y D Root Visit A Fr Front Input Ptr Lim Above Below Run Flow). }
split.
- exact(Ygf9 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Root Ev Fr BaseBs site args Here x YhM ls rt r y At Init Enter Run Flow).
- refine(YhJ7 head x y hp stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit Mx Ptr End Align Span Dom Byte _ Before ltac:(lia)Low O BA FB _ _(proj1(proj1 Init))Old).
+intros key I0.
pose proof(proj1(forallb_forall _ _)stable_keys key I0)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yap _ _ Closed(YhM,en)C Checked _ _ Run).
+intros;apply Keep;lia.
+intros a[Early|(Small&Bound&SP&Work&_)].
*destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
*destruct(proj1(Yezm input ctxt s0 k sys q head a D Sys HeadPath)Work)as(Dig&Key).
exact(YhJ5 input ctxt s0 k p en child a hp a r y D Root Visit A Fr SP Key Dig Ptr Lim(N.le_refl _)ltac:(lia)Run Flow).
Qed.
End Prologue.
End Qbz5.
Module Qbz6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QDI QFp Qbev Qat QT Qag QfX Qhj Qcl Qaa QbL Qao QaG QbK QaU QQ QdD QJ Qab QN QbAl Qlw QzL QZY Qbkm QrL Qzw Qt4 QbW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(head:S) (bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Step:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Lemma YhJC(x y:S):Yl y=Yl x ->Step x ->Step y.
Proof. exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y). Qed.
Lemma YhJD(s t:S)ev rec ret:mapped s ->empty_word s ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yah r ->Step z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YVb _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before/\Step before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
split;[change(mapped(Yl before));rewrite S0;exact(YI _ _ _ _ B Men)|].
exact(YhJC z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yh5 handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yl st));rewrite Hst;change(Yil z(strlit "evm_empty")).
refine(YtF _ en z _ _ _ B);change(empty_word(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Yup st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys&Words).
destruct(YMp st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
split;[change(mapped(Yl before));rewrite Res;exact(YI _ _ _ _ Hand Mst)|].
apply(YhJC u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
refine(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop st u Mst D Byte Keys _ _(YhJC z st Hst(Keep en z _ Site Entry B eq_refl))).
+set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap(Yaf true)allow _(Yh guestFn_frame_exception,st)(proj1 Mst)_ _ _ Hand);vm_compute;reflexivity.
+intros q Bound;apply Words;lia. }
destruct Pre as(R&Mb&Prev).
apply(YhJC last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YK6 _ _ _ _ R Tail)as(G&W).
refine(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop before last Mb D Byte _ _ _ Prev).
- intros;now rewrite G.
- now rewrite G.
- intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yo in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Prologue.
End Qbz6.
Module Qbz7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QDI QbWi Qdm Qbes Qab QFp Qjd Qbs Qbkl QbXE Qat QZ QT Qa2 Qao QaG QaE Qey QQ Qac QJ QN Qar QG Qaa Qzw Qb8l QbXG Qno QdS QwS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log buf:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Lemma YhJE head cell dir low packet stop input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YE x child ->scratchStart<=w2n floor ->Yhu x child floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop x ->Ready x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Before After PL BO(Pair& (Warm&Fields) &Early)Init Run.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Lay).
pose proof Lay as(Ptr&Al&Lim&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgMP x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Old:forall a,w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Low.
refine(Y06 input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yo by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
}
assert(Bs:FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by exact(YbP _ _(YbL(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by exact(YbP _ _(YbL(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
assert(Low:forall a,w2n a+8<=w2n fence ->memory y a=memory x a)by(intros;apply Old;lia).
assert(LK:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory y a=memory x a).
{ intros a I;apply Old;exact(YtT x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a I). }
split.
- refine(Yf0b x y bs pl rows n bo arr tx log buf cell dir msg fence first low _ hp top old fresh warm Mx Pair Lay Stop Align Span Bs Ts _ _ Dom Byte Low LK).
+exact(YbP _ _(YbL(strlit "bal_accounts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
+intros[].
*exact(YbP _ _(YbL(strlit "bal_idx_stor")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
*exact(YbP _ _(YbL(strlit "bal_idx_accts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- pose proof(w2n_lt hp);split.
+split.
*apply(YrU x y msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(Yh7 x y tx Fields);intros spec I;pose proof(YC9 spec I).
unfold Yj;apply LK;right;left;unfold YA;rewrite Yo by lia;lia.
+intros a Hit;rewrite<-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yo by lia;lia.
Qed.
End Prologue.
End Qbz7.
Module Qbz8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QDI QbnC QFp Qbew Qat QfK QT Qag Qch QcK Qjd Qao Qjt QaG Qah QaU QQ Qac QdH QjS Qzi QdD QbBw Qaf Qaq QJ QbD Qaj Q0I QY QN Qdm QG Qkp QxH Qbeu Qbkl Qbkm QaE QbyS Qbz7 Qzw Qt4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(head:S)(buf cell dir:word 64)(low:N)(packet stop:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop).
Local Abbreviation Q:=(YhI7 head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop).
Local Abbreviation Both:=(fun x:S=>Ready x/\G x).
Local Abbreviation Inv:=(fun x:S=>Ready x/\Q x).
Lemma YhJF(x y:S):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Inv x ->Inv y.
Proof.
intros E D B(Init&Old);split.
- exact(Ygf5 pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- refine(YhI9 head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop x y _ Old).
exact(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun p=>fst p a)E)))).
Qed.
Lemma YhJG input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YE p child ->YH child ->scratchStart<=w2n floor ->Yhu p child floor -> (forall w,w2n floor<w2n w ->Yxs p w) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Both p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z -> (forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Both t) -> (forall site args,YN site(strlit "run_precompile")args ->YcQ prologue p Both site(strlit "run_precompile")args) ->Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Before After PL BO Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Ygf4 as Check.
pose proof(YhI8 head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop)as Seed.
pose proof(YhIA head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop)as HereQ.
assert(Pass:forall x,mapped x ->Both x ->Inv x)by(intros x Mx(T&H);exact(conj T(Seed x Mx H))).
assert(Back:forall x,Inv x ->Both x)by(intros x(T&H);exact(conj T(HereQ x H))).
apply Back.
refine(Yu9 prologue p Inv YhJF YHj _ Mp _ Check p r z(reached_root _ _)(Pass p Mp Init)Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y5F f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;apply Pass;[exact(YI _ _ _ _ Body(path_mapped _ _ _ _ Mp At))|exact(Move site x args b ls rt At Here Enter v y Body Good)].
- intros x b ls rt v y At Prev Enter Body Good;apply Pass;[exact(YI _ _ _ _ Body(path_mapped _ _ _ _ Mp At))|].
exact(Precompile site args Here x b ls rt v y At(Back x Prev)Enter Body Good).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:Yhu x child floor).
{ apply(Yuq p x child floor Fr Fresh).
intros w Later.
refine(YYL input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YJ _ _(proj1 Mp)_ _ At)as C.
assert(A:YE x child).
{ unfold YE;rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcN x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qch.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(YQB pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl(proj1 Prev))as TablesX.
apply Pass;[exact(YI _ _ _ _ Body(path_mapped _ _ _ _ Mp At))|].
split.
+exact(Ygf1 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
+exact(YhJE pre bs pl rows n bo arr tx log buf msg fence first head cell dir low packet stop input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F Before After PL BO(HereQ _(proj2(YhJF x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev)))TablesX Body).
Qed.
End Prologue.
End Qbz8.
Module Qbz9.
Import QcR QdV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QDI QgW QKB Qbkl Qbkm QA3 QbnS QbnP QFp QbnO QdU Qb3 QC8 Qat QZ QT QcP Qch QcK Qjd Qan Qaa Qao QaG Qah QaE QbK QQ QbO Qac Qai QAl Qaf QJ Qab QY QN Qdm QG QbyK Qbz5 Qbz6 Qbz8 Qzw Qt4 Qby2 Qd2 QbWZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yn4 origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhJH head cell dir floor packet stop parent sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YE entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->Yek(w2n cr)(globals entry) ->Yhu entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->Ycv bs tx msg fence first entry sender ->Yci entry bs tx msg fence first recipient ->YE origin parent ->YfW origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->(exists q,reached(Yh guestFn_process_unchecked_system_transaction)sys q head) ->Y3s start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Parent Packet L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB Gentry.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YhJD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YQB pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YE p child)by(change(YE(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Ycf entry p _ _ _ _ _ _(Ya3 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yggl input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E Gentry)as Gp.
pose proof(YhHu head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main Pro)Layout Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (or_intror Key)Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as KeepCatalog.
refine(proj2(YhJG pre bs pl rows n bo arr tx log head buf cell dir floor packet stop msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _ Before After FP FB(conj Seed Gp)Body Flow Cut _(YhJB pre bs pl rows n bo arr tx log buf msg fence first head cell dir floor packet stop input ctxt s0 k p child sys D Sys HeadPath Visit Act Fr Low Front Input PL Before After ltac:(lia)ltac:(lia)BA FB))).
- change(Yhu(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbI _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qch.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(YftS input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(proj1(KeepCatalog site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qbz9.
Module QbzA.
Import QcR QdV.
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
Import QDI Qbnf Qbng QJO Qbyw Qbfh QJP Qbfg Qbkm QbWZ QxH QbgR Qb3 QbnN Qag Qjq Qb9 Qab Qae Qas QgW Qbfr Qbye Qbnh Qbyv QbfY Qblz Qbkl QA3 Q4j QdU QC8 QbWV Qat QZ Qhg QT QU QbZ Qan QaF Qaa QbL Qao Qbj QbR QaE QQ QbF Qac Qai QAI QJ QaW QY QN Qdm QG Qba Qah QMD Qzw Qby2 Qbz9 Qd2 QbW.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhJI(head:S)cell dir floor packet stop(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached Yz s Yfw z/\evaluate(Yfw,z)=(Some(panSem.Return v),last) /\ mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ YiX z(strlit "csnap"::YfT) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yj z m 16=panSem.Word sender/\Yj z m 32=panSem.Word ca/\ Ybw z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ycv bs tx msg fence first z sender/\Yci z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ scratchStart<=w2n rec/\YaB a ev rec/\YaB z ev rec/\ Ypu a ev rec/\Yj a ev 216=panSem.Word(n2w 0) /\ (exists tail root stack,YaI a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\ storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yn4 s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last.
Local Opaque evaluate guestAst Yi.
Theorem YhJJ head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycp s ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybc boot pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG boot))YaF ->(exists q,reached(Yh guestFn_process_unchecked_system_transaction)sys q head) ->Y3s boot pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhJI head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_)L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
unfold YhJI.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior)Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Yggg Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZj input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWE op opened entry m ca ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YNE bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWD op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:YnX z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya3 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgU z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key Yro ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)QMD.Y0Y key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:Yn4 s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(YgxN s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al(conj(N.le_refl _)Lim) (eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
assert(Ge0:Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry).
{ refine(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z entry Mz(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))_ _ _ Gz).
- intros key I0;rewrite G,<-Ge.
refine(Yap key Yd1c _(Yh guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- rewrite G,<-Ge.
refine(Yap(Yaf true)Yd1c _(Yh guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);vm_compute;reflexivity.
- intros;apply Lower;lia. }
pose proof(YhJH z bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop parent sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke E0 Good L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB Ge0)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(Mf:mapped final)by exact(YI _ _ _ _ Call(path_mapped _ _ _ _(path_mapped _ boot _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))Site)At)).
refine(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final last Mf _ _ _ _ _ Final).
- rewrite Dl,Df,(YbJ _ _ _ _ At);exact(YbJ _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal snd End:globals last=globals final).
- now rewrite(f_equal snd End:globals last=globals final).
- intros;now rewrite(f_equal fst End:memory last=memory final).
Qed.
End QbzA.
Module QbzB.
Import QcR QdV.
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
Import QFe Qjn QgW QUl Qblr Qbl1 Qbl2 Qbf8 QE2 Qb3 QFt QbNy Qat QT QU Qan Qvk QaF Qah Qvg QyM QaE QQ QbO Qa9 Qai QJ QaW Qb0 Qab Qaj QY QN Qdm QG Qay Qac Qzw Qt4 Qbz2 QbrW QbrY QTd Qd2 Qaa QZ Qae QbrE QbrT Qey Qbs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Theorem YhJK head cell dir floor packet stop input ctxt initial k sys d(s t:S)ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbK x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Cache:=fun x:S=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Yci s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya5 boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhe bs pl bo tx log msg fence L item ->Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybc boot pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG boot))YaF ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YrN s t bs tx msg.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call L0 PL Out BA FL Nib OriginHead SP FB Gs.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Dispatch Path)as Sub.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Site.
pose proof(YaP _ _ _ _ Sub)as Bound.
change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(nonce,s))))in Bound.
rewrite Call in Bound;cbn[snd]in Bound.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Ycc s z bs tx msg fence first/\Rows z/\Cache z).
{ intros g z val At E Arg Get.
pose proof(Yeg s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Ya3 s g bs tx msg fence first E)as Pass.
pose proof(Ycf s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(Y0W input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Root U P Tg Arg K Floor Get ltac:(lia))as(New&Keep&Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|]].
exact(Ygty input ctxt initial k sys g z val lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Sub At)U P Clock Floor Before After Work Arg(proj1(proj2 Tg))K(YcW s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs) (YcT s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cs)Get). }
unshelve epose proof(YgfV s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Own&Rz&Cz).
pose proof(Ysn z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:Ycc s u bs tx msg fence first)by(intros X H;exact(proj1(Yxq z u bs tx msg fence first hp top Frame X(Own X H)))).
destruct(fresh_layout z u hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb Fresh Floor(proj1 Work)Before After Rz Cz)as(Ru&Cu).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
destruct(YkZ input ctxt initial k d _ u D Sd(reached_trans _ _ _ _ _ _ Path At))as(base&BG&K).
pose proof(proj1 New)as(_&_&_&_&_&_&_&_&_&_&_&_&B&_).
rewrite B in BG;injection BG as<-.
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(Yh4j input ctxt initial k head cell dir floor packet stop sys g z val lower bs pl rows n bo arr tx log buf address msg fence first lo L ca D Sys(reached_trans _ _ _ _ _ _ Sub Visit)U P Get ltac:(pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Call Get);lia)Floor Before After(Yeg s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)Arg(or_intror(Ycf s g _ _ _ _ _ _(Ya3 s g bs tx msg fence first E)Key)) (YcW s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s g E Gs))as Gz.
assert(Gu:Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u).
{ destruct Fresh as[Ptr EndU Al Growth Keys Dom Byte Old _].
pose proof Live as(h&_&_&_&H&_&_&BT&TF&FM&MT&FH&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
refine(YhJ6 head z u hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(YI _ _ _ _ Get(path_mapped _ _ _ _ M Visit))Ptr EndU Al Growth Dom Byte _ Before ltac:(lia)ltac:(lia)ltac:(lia)BA FB _ _ _ Live Gz).
- intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros;apply Old;lia.
- unfold Yj;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(ReadZ:YrN s z bs tx msg).
{ refine(YAO s g z bs tx msg(YzK s g bs tx msg E)_).
intros Reads.
pose proof(Yeg s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Call Get).
exact(proj2(Yh4e g input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D(reached_trans _ _ _ _ _ _ Site Visit)U P(proj1 Tg)Arg(or_intror(Ycf s g _ _ _ _ _ _(Ya3 s g bs tx msg fence first E)Key))Floor Get ltac:(lia) (conj Reads(fun _ _=>eq_refl)))). }
assert(ReadU:YrN z u bs tx msg).
{ destruct Frame as[Ptr Hp _ Span0 _ _ Dom Byte Old].
destruct Live as(h&old&fresh&warm&Lay).
pose proof(proj1 Lay)as H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
refine(Yh4K z u bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Hp(proj1 Span0)Dom Byte _).
intros q InQ;apply Old;exact(YtT z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q InQ). }
enough(C:Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last/\YrN u last bs tx msg).
{ split.
- exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last t End(proj1 C)).
- exact(YAO s z t bs tx msg ReadZ(YAO z u t bs tx msg ReadU(YAO u last t bs tx msg(proj2 C)(YzK last t bs tx msg End)))). }
refine(Yh4m input ctxt initial k head u last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ca v D M0(reached_trans _ _ _ _ _ _ Site At)Gu _ PL Before After Out BA FL Order(or_intror(Ycf s u _ _ _ _ _ _ Pass Key))A Body).
destruct Ru as(prior& (rn&State) &Fl);subst lo;exists prior;split;[exists rn,L;exact State|exact Fl].
Qed.
End QbzB.
Module QbzC.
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
Import Qez QaD QgW QZ QT QU QvH QQ Qab QN Qdm Qau QaT Qae QbA Qa0 Qaz Qzw Qt4 QbNM QbNI Qat QcI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yd5 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem YhJL {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr ret:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->Ybw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya s(strlit "addr")addr ->Yci s bs tx msg fence first addr ->G s ->evaluate(body,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G Map Ready Addr Safe Gs Run.
rewrite created_mark_shape in Run.
destruct(YaE created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply YpX in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybo s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yn s hp)in Ptr.
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yq stored=Yq row)by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yq stored))in Stored;change(Yj s tx 56=Word(Yq row))in Cell;congruence).
rewrite Val in Slot.
destruct(YlX s mid 56 "addr" tx(Yq row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=Word(Yq row))by(change(Yj(Yl en)tx 56=Word(Yq row));rewrite Entry;exact Cell).
pose proof(YgTe s bs tx msg fence first addr created_row hp row Safe Member eq_refl Cell Ptr(proj1 Live))as Query.
apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin(empty_locals mid)Exit).
refine(YfvF head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(Yq row)addr(n2w 1)value Me(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Gs)_ _ T K V Body).
- right;exists created_row;split;[exact Member|split;[do 3 right;now left|exact Ce]].
- exists hp,row;exact(conj Pe(conj eq_refl(conj(YiF s en hp row Entry Live)(or_intror Query)))).
Qed.
End QbzC.
Module QbzD.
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
Import Qez QaD QZ QT QU QvH QQ Qab Qaj QN Qdm Qau QaT Qae QbA Qa0 Qaz Qzw Qt4 QbNI Qat Qbr4 QbrL QbrX QaL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yd5 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Lemma YhJM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:mapped s ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->YrN s t bs tx msg.
Proof.
intros Map Ready Final Addr Run.
refine(Yh4k s t bs pl rows n bo arr tx log builder msg fence first(proj1 Ready)Final _(proj1(evaluate_invariants _ _ _ _ Run))).
rewrite created_mark_shape in Run.
destruct(YaE created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply YpX in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybo s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yn s hp)in Ptr.
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yq stored=Yq row)by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yq stored))in Stored;change(Yj s tx 56=Word(Yq row))in Cell;congruence).
rewrite Val in Slot.
destruct(YlX s mid 56 "addr" tx(Yq row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=Word(Yq row))by(change(Yj(Yl en)tx 56=Word(Yq row));rewrite Entry;exact Cell).
refine(Yh3y s en _ bs tx msg(Yh40 s en bs tx msg Entry)_).
refine(Yh3y en fin _ bs tx msg _(Yh40 fin(empty_locals mid)bs tx msg Exit)).
refine(Yh4S en fin bs pl rows n bo arr tx log builder msg fence first created_row _ value _ Member ltac:(discriminate)ltac:(discriminate)Ce Me T _).
- exact(proj1(Yeg s en _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Entry)(f_equal memaddrs Entry)(f_equal be Entry)Ready)).
- left;exists addr,(n2w 1);auto.
Qed.
End QbzD.
Module QbzE.
Import QcR QdV.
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
Import QFe Qjn Qbl1 Qblq QxL Qbls QbfY QbgR Qbfa QFt QbNy QC8 Qat Qvk QaF Qah QyM Qb0 Qab Qdm Qay QoD Qzw QbjG QT Qan Qao QaE QQ Qa9 Qai QJ QY QN QG Qd2 QbjH QgW Qbjk Qbjn Qac Qbji QbzB QbzC Qt4 QbzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhJN head cell dir floor packet stop input ctxt initial k sys d(s z:S)ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbK x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Cache:=fun x:S=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(Yh guestFn_start_child)s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->Tables s ->Yci s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya5 boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhe bs pl bo tx log msg fence L item ->Rows s ->Cache s ->creation_trace s ca z ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybc boot pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG boot))YaF ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\YrN s z bs tx msg.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs(a&b&c&v&e&f&A& (Del&_&ret&Done) &B& (Mark&Arg&rv&Mk) &E& (Inc&Addr&ri&Run) &F)L0 PL Out BA FL Nib OriginHead SP FB Gs.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
pose proof(reached_trans _ _ _ _ _ _ Path Del)as Da.
pose proof(reached_trans _ _ _ _ _ _ Sd Da)as Sa.
pose proof(path_mapped _ _ _ _ M0 Sa)as Ma.
assert(Frame:forall x y:S,Yl y=Yl x ->Rows x ->Cache x ->Rows y/\Cache y).
{ intros x y Eq R C;exact(conj(YcW x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq R) (YcT x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq C)). }
destruct(Frame s a A Rs Cs)as(Ra&Ca).
destruct(YNE bs pl rows n bo arr tx log buf msg fence first s a ca A Ts Ks)as(Ta&Ka).
destruct(YkZ input ctxt initial k d _ a D Sd Da)as(base&BG&K).
pose proof(proj1 Ta)as(_&_&_&_&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in BG;injection BG as<-.
destruct(YgsV bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb M0 Sa Base Span Gap Order High After Ta K Ra Ca Done)as(Rb&Cb).
destruct(Ygg1 input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb&Kb&_).
destruct(Frame b c B Rb Cb)as(Rc&Cc).
destruct(YNE bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc&Kc).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd(reached_trans _ _ _ _ _ _ Path Mark)))as Mc.
destruct(Ygtx c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv&Cv).
destruct(YUr c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv&Pass&_).
destruct(Frame v e E Rv Cv)as(Re&Ce).
destruct(YNE bs pl rows n bo arr tx log buf msg fence first v e ca E Tv(Ycf c v _ _ _ _ _ _ Pass Kc))as(Te&Ke).
pose proof(reached_trans _ _ _ _ _ _ Path Inc)as De.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s a A Gs)as Ga.
assert(Clear:Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop b/\YrN a b bs tx msg).
{ refine((fun eff=>conj(proj1(proj1 eff))(proj2(proj2(proj2(proj2(proj2(proj1 eff))))))) (Ygq4 input ctxt initial k head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret D Ma Sa Ga _ PL Before After ltac:(lia)BA ltac:(lia)Order Done _ _)).
- destruct Ra as(prior& (rn&State) &Fl);subst lo;exists prior;split;[exists rn,L;exact State|exact Fl].
- intros x y Mx Gx Lx Key Ev.
exact(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order Key Ev).
- intros x y r tab q Visit _ Gx Lx Sl T Key Ev.
exact(YgqI boot head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab q r M0 Gx Lx PL Before After Out BA FL Sl T Key Visit Ev). }
destruct Clear as(Gb&Rb0).
pose proof(YhJL head c v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ca rv Mc Tc Arg Kc(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop b c B Gb)Mk)as Gv.
pose proof(YhJK head cell dir floor packet stop input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri D Sys Dispatch De U P Clock(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De))Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run L0 PL Out BA FL Nib OriginHead SP FB(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v e E Gv))as(Gf&ReplayE).
split;[exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop f z F Gf)|].
refine(YAO s a z bs tx msg(YzK s a bs tx msg A)_).
refine(YAO a b z bs tx msg Rb0 _).
refine(YAO b c z bs tx msg(YzK b c bs tx msg B)_).
refine(YAO c v z bs tx msg(YhJM c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc(proj1 Tv)Arg Mk)_).
exact(YAO v e z bs tx msg(YzK v e bs tx msg E) (YAO e f z bs tx msg ReplayE(YzK f z bs tx msg F))).
Qed.
End QbzE.
Module QbzF.
Import QcR QdV.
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
Import QZY QgW QbfY Qbnk Qbkl QFt QC8 QbWV QFh Qat QT Qan QaF Qbj QaE Qa9 Qai QJ Qab QN Qdm QG Qay Qae Qba QQ QbzE Qzw Qt4 Qd2 QbrE Qey.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhJO head cell dir floor packet stop input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun x:S=>Yn4 s x bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(Yh guestFn_start_child)en ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl d=Yl s ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->Yci en bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->reached root a site en ->globals en=globals a|+ (strlit "scratch_ptr",ValWord m) ->scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->creation_trace en ca z ->Yl t=Yl z ->storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybc boot pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG boot))YaF ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a ->mapped a ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YrN a t bs tx msg.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After Reach Gl Low Outside Trace End Stored Old L0 PL Out BA FL Nib OriginHead SP FB Ga Ma.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct Stored as(ws&item&L&Work&PW&Placed&LL&Ca&Gap&Ra).
destruct(Ylq a ws bs item(proj1 Ca)Placed)as(Base&Span).
pose proof(YbJ _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
assert(Pre:YrN a en bs tx msg).
{ pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(H&_&Max&_).
refine(Yh4K a en bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay _(N.le_refl _)Dom Byte _).
- unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact H.
- intros q I;apply Outside.
pose proof(YtT a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q I).
change(w2n hp<=scratchStart)in Max;lia. }
enough(TracePost:Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\YrN en z bs tx msg).
{ split;[exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z t End(proj1 TracePost))|].
exact(YAO a en t bs tx msg Pre(YAO en z t bs tx msg(proj2 TracePost)(YzK z t bs tx msg End))). }
refine(YhJN head cell dir floor packet stop input ctxt initial k sys d en z ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock(YjF boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Tables K Floor Order High After Work Base Span Gap _ _ Trace L0 PL Out BA FL Nib OriginHead SP FB _).
- pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(Yxr a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+constructor;[exact H|unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(YyK ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Outside;lia.
- refine(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a en Ma Dom Byte _ _ _ Ga).
+intros key[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Outside;lia.
Qed.
End QbzF.
Module QbzG.
Import QcR QdV.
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
Import QbfF Qbfr Qbye Qbnh Qbyv QKf QbfY Qblz QA3 QbWV Qhg Qbj QFv QaW Qaj QnA QkG Qba QbzA QbzF Qzw Qt4 Qd2 QbfA QbnY Qbyk Qbcu QbdQ QZZ Qbyp QbdS QgW Qbyg Qbyh QbfN Qbyq QbnZ Qbyr QbdU Qbyf Qbyj Qbkl Q4j QAB Qbyu QbgN QdU Qbmx QC8 Qat QZ QT QU QbZ QvH Qan QaF Qaa Qao QbR QfE QaE QaU QQ Qa9 QbF Qac Qai Qb9 QJ Qab QY QN Qdm QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhJP(head:S)cell dir floor packet limit(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec after stop o ca sender,Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->Ygg2 y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaB after ev rec ->Ybw after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Yci after bs tx msg fence first ca ->Ypu after ev rec ->Yj after ev 216=panSem.Word(n2w 0) -> (exists tail root stack,YaI after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Q after ->Yn4 s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit y/\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp y).
Theorem YhJQ head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->YhJI head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhJP head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Next. unfold YhJP.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step Ga.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(YgyF a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YggD a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YggX en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YguC input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhIQ input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
pose proof(YhJO head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz&Replay).
destruct(Yfo a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Yggq a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
destruct(Ygfo en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z y E Gz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(Yey z y ev rec(f_equal(@Yx _)E)Ready))))). }
split;[|intros;destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];congruence].
refine(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit last y(eq_trans Back Exit)_).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach(reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfT ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
refine(Next a z last ev rec ca sender sp m v _ Gz).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0&H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgU a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yjg a en bs tx msg fence first owns R(YbJ _ _ _ _ NextA) (reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End QbzG.
Module QbzH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYb QGb Qbbu QQh QbYa QT Qao QfJ Qbm QQ QfH Qac QJ QN QUX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QBJ.
Import Qbcr Qbcs Qad Qae QU.
Section Output.
Context {F:Type}(root:prog 64)(h:state 64 F)(R:state 64 F->Prop).
Definition YhJR:Prop:=forall k size f args x hp en b ls rt val z,fills_output k size f args=true ->reached root h(panLang.Call(Some(None,None))f args)en ->mapped x ->R x ->Yn x hp ->w2n(Yac hp size)<=w2n Yy -> (w2n hp<=w2n Yy ->w2n hp+w2n size<=w2n(Yac hp size)) ->memory en=memory x ->globals en=globals x|+(strlit "heap_ptr",ValWord(Yac hp size)) ->memaddrs en=memaddrs x ->be en=be x ->Ya en k hp ->QJ.entry_call en f args b ls rt ->evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->R z.
Lemma output_quiet k size f args:fills_output k size f args=true ->YeV f=true.
Proof.
unfold fills_output;intro A.
repeat match type of A with context[match ?u with _=>_ end]=>destruct u;try discriminate A end;apply andb_true_iff in A as[_ A];apply bool_decide_spec in A;subst f;vm_compute;reflexivity.
Qed.
Lemma YhJS:mapped h ->YhJR ->Y5X root h R.
Proof.
intros M Step k size f args tail Fill Same Tail x r t At Live E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold output_pair in E,At;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock x=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call x(strlit "alloc")[panLang.Const size]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
2:{ injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YjZ(b,set_locals ls(dec_clock x))(proj1 Mx) (Ysq x _ _ b ls rt(proj1 Mx)Enter ltac:(vm_compute;reflexivity))_ _ B ex eq_refl). }
destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Sh as(Sh&Ret);apply bool_decide_spec in Sh,Ret.
set(en:=set_var k v(set_locals(locals x)u))in*.
set(call:=panLang.Call(Some(None,None))f args)in*.
assert(Site:reached root h(Seq call tail)en)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
destruct(evaluate(Seq call tail,en))as[o last]eqn:Run in E;injection E as<- <-.
match goal with|-R ?out=>refine(Same last out eq_refl eq_refl eq_refl _)end.
injection A as<-.
assert(Fd:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fd in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st u size v(proj1 Mx)eq_refl B)as(hp&Ptr&Room&Limit& -> &Mem&G)end.
destruct(evaluate_invariants _ _ _ _ B)as(D&_&Byte&_).
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M Site).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(call,en))as[out mid]eqn:Write in Run.
assert(AtC:reached root h call en)by(eapply reached_child;[exact Site|constructor]).
assert(Post:out=None/\R mid).
{ assert(Good:YaZ out)by(destruct out;[injection Run as<- <-;exact Flow|exact Logic.I]).
unfold call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|injection Write as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|injection Write as<- <-;contradiction].
destruct(clock en=?0)eqn:Clk in Write;[injection Write as<- <-;contradiction|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Ent:QJ.entry_call en f args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try solve[injection Write as<- <-;contradiction].
- destruct(negb _)in Write;[injection Write as<- <-;contradiction|].
injection Write as<- <-;split;[reflexivity|].
match goal with|-R ?w=>refine(Same z w eq_refl eq_refl eq_refl _)end.
refine(Step k size f args x hp en p l sh val z Fill AtC Mx Live Ptr Limit Room Mem G D Byte _ Ent Body).
unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- injection Write as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(YjZ(p,set_locals l(dec_clock en))(proj1 Men) (Ysq en _ args p l sh(proj1 Men)Ent(output_quiet _ _ _ _ Fill))_ _ Body ex eq_refl). }
destruct Post as(-> &I).
exact(Tail mid _ last(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Write))I Run Flow).
Qed.
End Output.
End QbzH.
Module QbzI.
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
Import QC9 QbdF QTd QbWm Q7r QQx Qbcs QGb QTq QC8 Qat QvH Qan Qao QbI QaE QQ QN Qas Qad QbyS QbyR Qzw QbzH Qbwx Qac Qaa QZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x/\record_words s x rec).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs) (Before:w2n bs+80<=w2n log)(After:w2n log+YP<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Local Abbreviation Has:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Context(head:S)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Q:=(YhI7 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Theorem YhJT h early second:w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->mapped h ->YgaW s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->Y5X(creation_cut early second)h(fun x=> ((Ylk s x bs tx msg fence first ev rec watch/\ (Has x/\Q x) /\YvM s bs pl rows n bo arr tx log buf address msg fence first lo ev x/\ YkL bs pl rows n bo arr tx log buf msg fence first x/\Ymi s x ev msg) /\ Yad x ev/\Y7 x) /\record_words s x rec).
Proof.
intros SP PL FL O BA FB M Steps;apply(YhJS _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit Mx(((W& (Lx&Qx) &Rest) &Bg) &Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yac hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(YgZZ early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Yde x hp q H Q)as ->;exact Bound. }
destruct(YgaV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout x z hp _ Out I)as(((Wz&RestZ) &BgZ) &Rz).
assert(Mz:mapped z)by exact(YI _ _ _ _ Run(path_mapped _ _ _ _ M Visit)).
refine(conj(conj(conj Wz(conj(conj _ _)RestZ))BgZ)Rz).
- exact(YhFU bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Gap Floor Before After start kb x z hp _ Out Lx).
- apply(YhI8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z Mz).
destruct Out as[Ptr EndU Al Span Keys Dom Byte Old _].
refine(YhI6 head start x z hp _ bs pl rows n bo arr tx log buf cell dir address msg fence first floor packet stop lo kb Mx Ptr EndU Al Span Dom Byte _ Before ltac:(lia)FL O BA FB _ _ _ Lx(YhIA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x Qx)).
+intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+intros;apply Old;lia.
+destruct Lx as(_&_&_&_&_&_&_& (_&_&_&p&_&_&_& (H0&_&_&BT&TF&FM&MT&FH&_) &_) &_).
pose proof(Yde x hp p Ptr H0)as ->;unfold Yj;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+destruct Lx as(_&_&_&_&_&_&_& (_&_&_&p&_&_&_& (H0&_&_&BT&TF&FM&MT&FH&_) &_) &_).
pose proof(Yde x hp p Ptr H0)as ->;unfold Yj;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Prefix.
End QbzI.
Module QbzJ.
Import QcR QdV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QC9 QBJ QgW QGC Q7r QbcD QQx Qbfz Qbfy QdU QbYf QTq QC8 Qat QZ QT QU QkW Qan Qao Qah QaE Qgy Q4F QQ Qa9 QYh Qac Qai Qaq QJ QaW Qab QY QN QG Qak QbjN QbjV Qt4 Qzw QbWV Qd2.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yw8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvl s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhJU head cell dir floor packet stop input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yl h=Yl s ->YkL bs pl rows n bo arr tx log buf msg fence first s ->YcD bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->forall site args x p ls rt val z,YN site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear site args x p ls rt val z Here At LiveX Keep Enter Run PL O BA Low SP Nib OriginHead LayoutX Gx.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Ycv bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YghI h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yj;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(Y1z s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgZ Yjy _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yec en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YpH en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygl en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Ygpe input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val D M0 Sys Path U P(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
+assert(Held:Yci en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YhI x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YlT en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
refine(proj1(Ygpo input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val D M0 Sys Path U P(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)_ PL Before After O BA Low SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T))).
destruct(YjF start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl LayoutX)as(ws&it&items&_&_&_&_&_&_&prior& (rn&State) &Base).
exists prior;split;[exists rn,items;exact State|exact Base].
Qed.
End Loss.
End QbzJ.
Module QbzK.
Import QcR QdV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdG QC9 QbdM QbnW QbdL QBJ Qbwx QbeO QbdF Qfk Qyx QbWm Q7r QQx Qbcs Qbfz QdU QGb QYz Qbmx QLm QbYf QbYg QTq QQh Qbwb QC8 QbWV QFh Qat QZ QT Qag QkW Qaw Qd3 QbZ Qan QaF Qao QbI Qah QaE QfJ QbEz Qcm Q4F Qbm Qqf QdI Qmf QQ Qa9 QfH Qac Qai Qaq QJ Qab Qaj QY QlJ QN QG Qas QbyS QbzI QbzJ QbyU Qt4 Qzw Qd2.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yw8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvl s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhJV head cell dir floor packet stop input ctxt s0 k sys d lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yl h=Yl s ->evaluate(Qbcs.creation_cut early second,h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YeN ev rec watch ->Ye3 ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcD bs tx msg fence first s ev ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target SP Nib OriginHead PL FL O BA FB Gs.
pose proof(YhI9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as ShiftQ.
pose proof(YhI8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as SeedQ.
pose proof(YhIA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as HereQ.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(reached_trans _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Out:YgaW s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(Ygaa s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second Mh _ Floor Ygaz Ygb1).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yaj _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yaj _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb5;rewrite A,B;exact Scratch.
}
pose proof(YhJT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout head cell dir floor packet stop h early second SP PL FL O BA FB Mh Out)as Pair.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\YhI7 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YH5 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH4 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymi s x ev msg) ->(Links ev z/\Tables z/\Ymi s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YqY s x z ev msg Saved(YR1 x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyh _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzE x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ymi s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0((Lx&Qx) &T);exact(conj(conj(Y0a start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(ShiftQ x z(proj1 D0)Qx))(Move x z D0 T)). }
enough(Result:((Ylk s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(HereQ pre(proj2 Lp)). }
refine(YgZa s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h early second Mh _ Pair h r pre(reached_root _ _)_ Run Flow).
2:{
split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(conj(YjF start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)(SeedQ h Mh(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h H Gs)))|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyh _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC1 s h H));split;auto|].
exact(YPH s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z -> ((Ylk s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y7 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x/\YN q f args).
{ destruct early;[exact(YgZ YNb _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeV(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(Ygdh s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YghJ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body)as(Lz&W&_).
apply Join;[exact Lz|exact(Yq7 s x z rec Rx W)|].
split.
2:{ exact(SeedQ z(YI _ _ _ _ Body(path_mapped _ _ _ _ Mh Visit)) (YhJU s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body PL O BA FL SP Nib OriginHead(proj1 Lx0) (HereQ x(proj2 Lx0)))). }
destruct(proj1 Lx0)as(ws&item&items&Work&PW&Placed&Loc&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&End).
pose proof Layout as(w&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof I0 as((_& ((_&CC) &_) &_) &_).
pose proof Lz as((_& ((Rz&Cz) &_) &_) &_).
destruct(live_cache_unique x ws item w q(proj1 Cx)(proj1(CC w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj Loc(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo ws input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body Low End Work)as Band.
intros q0 Low0 High0;apply Band;lia. }
subst f.
{ destruct(YgZ Yjy _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ split;[exact(YhF0 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX(proj1 Lx0))|].
exact(SeedQ z(YI _ _ _ _ Body Mx) (YhID head start x z ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good(HereQ x(proj2 Lx0)))). }
2:{ exact(Yq7 s x z rec Rx(Y57 start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YYP start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y5W _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YqY s x z ev msg Saved(conj Low High))).
- exact(proj2(YGx start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
Qed.
End Loss.
End QbzK.
Module QbzL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZY QbWV Qat QT Qag QU QbFB QfX QaF QfE QaU QbF8 QQ Qbd QaA Qb9 Qcp QJ Qab Qaj QrL QgM QN Qap Qzw Qt4 QbW.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhJW(head s u:S)op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let Q:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s -> ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) -> (forall h t r,reached Yz s(Yh(Yax op))h ->Yl h=Yl s ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t)) ->Q u.
Proof.
intros Q M K Fetch Call Step.
destruct(YaD YF Yz s)as(j&W).
pose proof(Yix _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgS s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfXi _ s _ z op rv C Cen Hop DL Run)|exact(YfXQ _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t(set_locals(locals s)z)Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfXj _ s _ z op exn C Cen Hop DL Run)|exact(YfXR _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout&Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YI _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t entry Fin Layout)as Qe.
destruct(YiC t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev&Cur&Empty&_).
destruct(Yup entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Be&_).
apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last u End).
refine(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry last Mz Dom Be Keys _ _ Qe).
+set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap(Yaf true)allow _(Yh guestFn_frame_exception,entry)(proj1 Mz)_ _ _ Exec);vm_compute;reflexivity.
+intros q Bound;apply Words;lia.
Qed.
End QbzL.
Module QbzM.
Import Qm0.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QC9 QnS Qbc7 QBJ QZZ Qbyl Qbym Qb8T Qbyo QbWZ Qbbt Q7r QQx Qbcs QbgH Qbfw QGb QC8 QbWV QbdV QRU Qat QT QkL QbZ Qan QaF QbL Qao QaG QfE QyX QaE QaU Qn2 Q4F Qmf QaN QQ QaI Qbd Qac Qai Qb9 Qcp QJ Qab Qaj QY QN QG Qay Qa6 QdU Q4j QbF QbR Qbm Qzw Qt4 QbzK QbzL Qd2 QbTl Qbmu.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhJX(head:S)cell dir floor packet stop(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaB s ev rec ->YcD bs tx msg fence first s ev ->Ypu s ev rec -> (exists tail root stack,YaI s ev rec tail/\nested_frames root stack((ev,rec)::tail)) -> (forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->caller_path Yjy(YDi second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbT ls rt ->reached(creation_body second)h YbT en ->Y21 u en mid y r ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YBJ s pre ev rec ->YeW bs tx msg fence first pre ->Q pre ->evaluate(YbT,en)=(o,mid) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgiH en mid ev bs tx msg fence first o ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y/\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp y).
Theorem YhJY cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yr6 msg tx s ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->Ybc start pl ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YhJX head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0&Marks&_).
destruct(YgwY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhJW head s t op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yh(Yax op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykx s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkL bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
pose proof(YhIf s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->YaZ result ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(YkJ s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.Ydy in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(YhJV s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys s lower h pre false second result ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0 Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E)SP Nib(Yj3 input ctxt s0 k sys _ head D Root Path)PL FL O BA FB Gs). }
destruct(YRe h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_&St&_) &_) &_) &_&_&_&Y).
split;[exact(Catalog y _ Early eq_refl)|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAr _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yl pre=Yl en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Yn6 bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YE en ev)by(unfold YE;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbT,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl y=Yl mid))as(o&Body&Flow&Throw).
{ destruct(YgXa en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
split;[exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre y Y(Catalog pre None Exec Logic.I))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(YiC pre y ev rec(f_equal(@Yx _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YkJ s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.Ydy in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhIe s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E) (YQo _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow _(Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(YgiI en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End QbzM.
Module QbzN.
Import QcR QdV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QC9 Qbdr QbcA QgW Qbbt QGC Q7r QbcD QbgN QdU QC8 Qat QT QU QkL QbZ Qan Qao Qah QaE Qgy QQ Qa9 Qi0 Qai QJ QaW Qab QY QnA QN QG Qa6 QbW QbjN QbjV Qt4 Qzw QbWV Qd2 Qac.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhJZ head cell dir floor packet stop input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in reached QG.entry_call start main sys ->reached main sys YbT en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yl pre=Yl en ->Live ev rec a pre ->YJE en x ev ->reached YbT en(Yh guestFn_get_account)g ->Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop post.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post PL O BA FL SP Nib OriginHead Gpre.
destruct(YkJ s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YJE pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YJE;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en), (f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YgcM s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
assert(Gg:Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop g).
{ refine(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre g _(proj1(proj2 Frame))(proj1(proj2(proj2 Frame)))_ _ _ Gpre).
- change(mapped(Yl pre));rewrite E;exact(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Site)).
- intros key _;unfold g;cbn[globals set_locals dec_clock];exact(f_equal(fun gs=>FLOOKUP gs key) (proj1 Frame)).
- unfold g;cbn[globals set_locals dec_clock];exact(f_equal(fun gs=>FLOOKUP gs(Yaf true)) (proj1 Frame)).
- intros q B;apply(proj2(proj2(proj2 Frame)));intros i I;apply YqX;[exact Fr|cbn in I;intuition lia|lia]. }
apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z post eq_refl).
pose proof Le as((_& ((R&_) &_) & (Ix&_) &_) &_).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yec g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YpH g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygl g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Ygpe input ctxt s0 k lower sys head g z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val D M0 Sys Path U P Gg PL Before ltac:(lia)O BA FL SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
+assert(Key:Yci g bs tx msg fence first target).
{ refine(Ycf en g _ _ _ _ _ _ _ Mode).
intros owns Rt.
refine(Yjg en g _ _ _ _ _ _ Rt(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply YqX;[exact Fr|cbn in I;intuition lia|lia]. }
destruct(YlT g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp&Kb).
refine(proj1(Ygpo input ctxt s0 k lower sys head g z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val D M0 Sys Path U P Gg _ PL Before After O BA FL SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T))).
destruct Layout as(_&_&items&_&_&_&_&_&_&Seed).
destruct(R items Seed)as(prior& (rn&State) &Base).
exists prior;split;[exists rn,items;exact State|exact Base].
Qed.
End Loss.
End QbzN.
Module QbzO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 QbcB QY8 QVL Qbbt Q7r QbcD QGb Qbwb QC8 QbWV Qat QT QU QkL QbZ Qao QaE QaY QQ Qac QJ Qab Qaj Qbv Qae0 QaQ QN Qa6 QbyV Qt4 Qzw Qbyf.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Theorem YhJa(start x t:S)ev rec ca kb:let a:=(ev+n2w 112)%w in mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya x(strlit "contract_address")ca ->YxS x(Y8(memory x)ev 168)ca ->Live ev rec a x ->evaluate(Yuy,x)=(None,t) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n log<=floor ->w2n log<=w2n arr+128 ->G x ->G t.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga)Write Layout Low O Gx.
destruct(YkJ x ev rec 112 Fr Gap(proj1(proj2 Wa))eq_refl)as(_&_&_&_&Cell).
unfold Yuy in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")YoW p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as<-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[YoW extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look]. }
apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z(set_locals(locals x)z)eq_refl).
exact(YhIF head x z ev YoW p l sh val bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet limit Before Low O ltac:(lia)M Fr(proj1(proj1(proj1 Cell)))Lx Enter Body(ex_intro _ ca(conj Arg Safe))Gx).
Qed.
Definition YhJb(start:S)kb(post last:S)ev rec ca o:Prop:=exists u w final,reached after_sender post Yhq u/\Yl u=Yl post/\ evaluate(Yuy,u)=(None,w) /\reached after_sender post YgXy w/\ Ya w(strlit "contract_address")ca/\Live ev rec(ev+n2w 112)%w w/\ storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb/\ G w/\record_words post w rec/\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\ (exists owns,YZ w bs tx msg fence first owns/\owns ca 24) /\ evaluate(YgXy,w)=(o,final) /\Yl last=Yl final.
Theorem YhJc(start:S)kb(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya post(strlit "contract_address")ca ->YxS post(Y8(memory post)ev 168)ca ->Live ev rec(ev+n2w 112)%w post -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) -> (exists owns,YZ post bs tx msg fence first owns/\owns ca 24) ->storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgXn post last o ->w2n log<=floor ->w2n log<=w2n arr+128 ->G post ->YhJb start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Warm Low O Gp.
destruct(YgY2 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o M Fr Gap St Before After Key Safe L Flow Own Warm)as(u&w&final&At&Eq&Call&Site&Kw&Lw&Rest).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya in Kw;rewrite(Yh8 _ _ _ _ Call)in Kw;exact Kw).
assert(SafeU:YxS u(Y8(memory u)ev 168)ca).
{ change(YxS(Yl u)(Y8(memory(Yl u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u Fr Gap Cls Before After(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _(conj _ Rest)))))))).
all:pose proof(YjF start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)as Lu0.
- exact(YhIR s bs pl rows n bo arr tx log buf address msg fence first lo start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0).
- exact(YhJa start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0 Low O(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit post u Eq Gp)).
Qed.
End Loss.
End QbzO.
Module QbzP.
Import QcR QdV.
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
Import Qbf QC9 QbaH Q7r QbcD QC8 Qao Qah Qa9 Qaj QnA QaQ QoD Qzw QbUT QbhZ Qt4 QcQ Qat QT QU Qan QaE Qm0 QSt QQ QbO Qac Qai QJ Qab QnN QY QN QG Qd2 QaW.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem YhJd head cell dir floor packet stop input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,YZ st bs tx msg fence first owns/\owns target 24 in Held en ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->G en ->G z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held(owns&R&Own)Live Run G PL O BA Low SP Nib OriginHead Ge.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(Ylz o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_&_& ((Ix&_) &_) &_) &_).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:YZ x bs tx msg fence first owns)by(exact(Yjg en x _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YWf x bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk&Bk).
assert(Gy:G y).
{ refine(YgmJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head main sys(path_mapped _ _ _ _ M0 Sys)_ x y target _ At(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en x eq_refl Ge)Tk Bk eq_refl B).
intros x0 y0 rv AtW Gx Read0.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x0 D Hit)as(bs' &nib&BG&Nib0&_).
pose proof(Yj3 input ctxt s0 k sys after_block_read x0 D Sys AtW)as Eq.
pose proof(YaP _ _ _ _ AtW)as Cut;rewrite Read0 in Cut;cbn[snd]in Cut.
exact(YgHZ input ctxt s0 k lower head x0 y0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv D M0 Hit U P Gx PL Before ltac:(lia)O BA Low SP Nib0(Nib nib(eq_trans(eq_sym Eq)Nib0)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib0))Read0 ltac:(lia)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
lazymatch goal with|- G ?fin=>apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last fin eq_refl)end.
refine(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y last My Dom Byte _ _ _ Gy).
- intros key _;rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- intros q _;exact(f_equal(fun m=>m q)(f_equal fst Data)).
Qed.
End QbzP.
Module QbzQ.
Import QcR QdV.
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
Import QC9 QbcE QY8 Qbyf Qfk Qbbt Qyx Q7r QbcD QbcS Qbna QbmU QC8 QFh Qat QT QU Qfb QbZ Qan Qao QaE QQ Qa9 QYh Qac Qai QJ Qab QY QaQ QN QG Qa6 Qt4 Qzw QbzO QbzP Qd2.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhJe(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YUQ v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\ storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Cat v/\(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\ (exists owns,YZ v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YUQ,v)=(o,final) /\Yl last=Yl final.
Theorem YhJf input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhJb s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->YhJe start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(u&w&fin&_&_&_&At&Key&L&LayoutX&Gw&_&High& (owns&R&Own) &Run&Exit)PL O BA LowFloor SP Nib OriginHead.
destruct(YgY4 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YgYP input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(YhI w en bs tx msg fence first owns eq_refl R)Own))Le Read)as((more&Rz&Oz) &Lz&Keep).
exists v,final;refine(conj(reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End))))))))).
- exact(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq w ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:Yr1 en z ws bs).
{ exact(Ygxo ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work(ex_intro _ owns(conj(YhI w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhn w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z v eq_refl).
exact(YhJd head cell dir floor packet limit input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(YhI w en bs tx msg fence first owns eq_refl R)Own))Le Read PL O BA LowFloor SP Nib OriginHead(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit w en eq_refl Gw)).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(YcS s ev rec St)Q))).
- exists more;exact(conj(YhI z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End QbzQ.
Module QbzR.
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
Import QbcU QHE QY8 Qbyg QJb Qbbv Q7r Qbmx QLm QC8 Qat QZ QU Qao Q6L QaE QQ Qac QJ Qab QY QaQ QN QbcE Qzw QbzQ Qbyh QbyF QbYe QblZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhJg(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YG7 v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Cat v/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\ (exists owns,YZ v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YG7,v)=(o,final) /\Yl last=Yl final.
Theorem YhJh start kb post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhJe s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\Cat v/\reached after_sender post YUQ v/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\YwK ev rec v last/\refund_path v last/\YsJ v last ev) \/YhJg start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&Lv&Cv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgYf ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YSx post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Lv(conj Cv(conj At(conj Rec(conj Fields _)))))).
assert(Back:YwK ev rec v final).
{ refine(YgWn ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Ykb List.In]in*;tauto. }
split.
{ exact(Yxp ev rec v final last Back(YKZ ev rec final last Exit(proj1(proj1 Back)))). }
split;[exact(refund_trans v final last(YhIW v final ev Fr(conj G(conj D(conj B W))))(YC1 final last Exit))|].
refine(YgtG v final last ev _(YgtF _ _ _ Exit)).
intros orig b t m f i cont a Frame Space Cls Away Watch.
refine(YgQO orig v b t m f i ev cont a Frame Space Away v final G D B _(conj Watch(YC1 v v eq_refl))).
intros x Free;apply W;intros j J;apply Free;cbn[Ykb List.In]in*;tauto.
- right;exists u,stop.
destruct(YgYT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YSx post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(Y0a start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhIW v u ev Fr Move)Lv)as StoredU.
assert(Cu:Cat u).
{ exact(YhHn head v u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit(path_mapped _ _ _ _ M At)Cv(YhIW v u ev Fr Move)ltac:(now rewrite(proj1 Move))). }
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Cu(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End)))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End QbzR.
Module QbzS.
Import QcR QdV.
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
Import QC9 QbaH Qfk Qyx Q7r QbcD QbcZ QbmZ QC8 QFh Qat QT QU Qan Qao Qah QaE QQ Qa9 QYh Qac Qai QJ QaW Qab Qaj Qfn QY QaQ QN QG QbjV Qt4 Qzw Qd2.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition deploy_checks:=match Yh guestFn_account_deployable with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YhJi head cell dir floor packet limit input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,YZ st bs tx msg fence first owns/\owns target 24 in storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->let Cat:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Cat en ->exists x last,Cat x/\reached(Yh guestFn_account_deployable)en deploy_checks x/\Ya x(strlit "addr")target/\ Held x/\C x/\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\ evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yl z=Yl last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns&R&Own)Live Run Cat PL O BA LowFloor SP Nib OriginHead Ge.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(Ylz o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(YgYr input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys(reached_trans _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al(ex_intro _ owns(conj(YhI en e bs tx msg fence first owns eq_refl R)Own))Le Get)as((more&Rm&Om) &Lm&High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Cm:Cat mid).
{
pose proof Le as((_&_& ((Ix&_) &_) &_) &_).
destruct(YWf e bs tx msg fence first target(ex_intro _ owns(conj(YhI en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk&Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaP _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
refine(proj1(Ygpo input ctxt s0 k lower sys head e mid bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address lo target value D M0 Sys At U P(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit en e eq_refl Ge)_ PL Before After O BA LowFloor SP Nib OriginHead Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))).
destruct Layout as(_&_&items&_&_&_&_&_&_&Seed).
pose proof Le as((_& ((Rows&_) &_) &_) &_).
destruct(Rows items Seed)as(prior& (rn&State) &Base).
exists prior;split;[exists rn,items;exact State|exact Base]. }
exists x,last;split;[exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit mid x eq_refl Cm)|].
refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(YhI mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq en ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof Live as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique en ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhn en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Le as((_&_& ((Ix&_) &_) &_) &_).
destruct(YWf e bs tx msg fence first target(ex_intro _ owns(conj(YhI en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk&Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaP _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
pose proof(YgvX input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.
End QbzS.
Module QbzT.
Import QcR QdV.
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
Import QC9 QbcU QHE QY8 Qbyh Qbyi Qbcb Qbbt Q7r QbcD QC8 QbWV Qat QZ QT QU QkL QbZ Qan Qao QaE QQ Qa9 QYh Qac Qai QJ Qab QY QaQ QN QG Qa6 Qzw Qt4 QbzR QbzS Qd2.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhJj(start:S)kb(post last:S)ev rec ca o:Prop:=exists x exit z v final,reached after_sender post deploy_checks x/\Ya x(strlit "addr")ca/\ Live ev rec(ev+n2w 112)%w x/\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Cat x/\(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj x ev i=Yj post ev i) /\ (exists owns,YZ x bs tx msg fence first owns/\owns ca 24) /\ evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\ Yl z=Yl exit/\reached after_sender post gc_t2 z/\ Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\ evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem YhJk input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhJg s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->YhJj start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(w&fin&At&Key&L&Stored&Cw&Rec&Fields& (owns&R&Own) &Run&Exit)PL O BA LowFloor SP Nib OriginHead.
destruct(YgYu w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YhJi head cell dir floor packet limit input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(QbWV.YjF start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored) (ex_intro _ owns(conj(YhI w en bs tx msg fence first owns eq_refl R)Own))Le Read PL O BA LowFloor SP Nib OriginHead(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit w en eq_refl Cw))as(x&exit&Cx&SiteX&KeyX&Held&Lx&StoredX&Keep&Rest&Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YSx w x x ev rec Fr Gap Keep Self)as(Rx&Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj Cx(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End))))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End QbzT.
Module QbzU.
Import QcR QdV Qb8X.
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
Import QC9 QbcU QHE QY8 QbaH Qbyj Qbci Qbnc Qfk Qbbt Qyx Q7r QbcD Qbcm QbmU QC8 Qbcp QFh Qat QZ QT QU QkL QbZ Qan Qao QaE QQ QYh Qac Qai QJ Qab Qaj QY QaQ QN QG Qa6 Qzw Qt4 QbhZ QbzT Qbz3 Qd2.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhJl(start:S)kb(post last:S)ev rec ca o:Prop:=exists z v final,reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\ FLOOKUP(locals z)(strlit "deployable")=Some v/\ Live ev rec(ev+n2w 112)%w z/\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Cat z/\(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj z ev i=Yj post ev i) /\ (exists owns,YZ z bs tx msg fence first owns/\owns ca 24) /\ evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem YhJm input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca ->YhJj s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->YhJl start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al(x&exit&z&v&final&At&Key&L&Stored&CatX&Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End)PL O BA LowFloor FB SP Nib OriginHead.
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q0&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q0(proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>YZ u bs tx msg fence first owns).
set(Ok:=fun u:S=>Cat u/\C u/\Hold u/\Yr1 x u ws bs/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(Ca&I&H&Band&Keep).
split;[exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit a b E Ca)|].
refine(conj(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I) (conj(YhI a b _ _ _ _ _ _ E H)(conj _ _))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by(split;[exact CatX|];exact(conj L(conj R(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YgZS _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Cm&Lm&Rm&Bm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YWf m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
pose proof(Ygxz ws m y ca r bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
pose proof(YgmI head m y bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first ca r(path_mapped _ _ _ _ Mx Mark)Cm Kb Km Write)as Cy.
assert(Oy:Ok y)by(split;[exact Cy|];exact(conj Ly(conj(Res owns Rm)(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q)))))).
destruct(Move y a Ea Oy)as(Ca&La&Ra&Ba&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)as(Held&Hb&Lb).
pose proof(Ygxy ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
pose proof(YhJ9 head cell dir floor packet limit input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read PL O BA LowFloor FB SP Nib OriginHead Ca)as Cb.
exact(Move b exit Eb(conj Cb(conj Lb(conj(Held owns Ra)(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))))). }
destruct(Move exit z Ez Result)as(Cz&Lz&Rz&Bz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YSx x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj Cz(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End)))))))))).
- pose proof Lz as((_& ((R1&C1) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End QbzU.
Module QbzV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf5 Qbyk QbcU QHE QY8 Qbyh QAB Q7r QdU Qbmx QC8 Qat QZ QT QU Qao QaE QQ Qac QJ Qab QY QaQ QN Qzw QbzU QbyF.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhJn(start:S)kb(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yh guestFn_increment_nonce)en/\ Ya en(strlit "addr")addr/\Ycv bs tx msg fence first en addr/\ Live ev rec(ev+n2w 112)%w en/\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Cat en/\(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj en ev i=Yj post ev i) /\ (exists owns,YZ en bs tx msg fence first owns/\owns ca 24) /\ evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\ Yl after=Yl fin/\Ya after(strlit "contract_address")ca/\ Ya after(strlit "sender_address")addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yl last=Yl stop.
Theorem YhJo start kb(x z last:S)ls rt val addr ev rec ca o:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhJl s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->YhJn start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&v&final&At&CA&Val&L&Stored&Cp&Rec&Fields& (owns&R&Own) &Run&End).
pose proof(YgfP x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(YgfS u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G) (conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D) (conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YgYT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(YSx p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
pose proof(Y0a start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhIW p en ev Fr G)Stored)as Storage.
pose proof(YhHn head p en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit Mp Cp(YhIW p en ev Fr G)ltac:(now rewrite(proj1 G)))as Ce.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ymg bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj Storage(conj Ce(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own)) (conj Body(conj Out(conj _(conj _(conj(reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End QbzV.
Module QbzW.
Import QcR QdV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qlt QC9 QgW QA3 QTd QbcY Qfk Qbbt Qbf8 Qyx QGC Q7r QbcD QdU Qb3 QbcZ QbmZ QbgM QbmU QC8 QFh Qat QT QU QbZ Qan Qao Qah QaE Qgy QQ Qa9 QYh Qai QJ QaW Qab Qaj QY QaQ QN QkG QG Qae Qa6 QZ Qaa Qzw Qr2 QbrW Qt4 Qbz2 Qd2 Qac.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Theorem YhJp input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in reached QG.entry_call start main sys ->reached main sys nonce x ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->mapped x ->Ya x(strlit "addr")addr ->Ycv bs tx msg fence first x addr ->Live ev rec a x ->(exists owns,YZ x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Cat x ->exists u last v,Cat u/\ reached nonce x(Yh guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\ Ycv bs tx msg fence first u addr/\Live ev rec a u/\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\(exists owns,YZ u bs tx msg fence first owns/\owns ca 24) /\ (forall q,w2n rec<=w2n q ->memory u q=memory x q) /\ evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns&R&Own)Run PL O BA LowFloor FB SP Nib OriginHead CatX.
destruct(YkJ s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->Yl g=Yl x ->Ya g(strlit "addr")addr ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Live ev rec a z/\Yfk g z bs tx msg fence first/\ forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(Ycf x g bs tx msg fence first addr(Ya3 x g _ _ _ _ _ E)Mode)as Key.
destruct(YgYr input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_&Lz&High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg&St&_) & (_&aa&ak&Linked) & (Ix&Fields&_) &_) &_).
destruct(YlT g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk&Bk).
destruct(Yfo g ev rec St)as(sp&Sp&Low&Cap).
destruct(YgiV input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_&_&_&_&Preserve&_).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:Yec g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpH g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(YgRS input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaP _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Reads).
destruct(Ygl g bs tx addr Reads KeyArg)as(Kp&Kb).
exact(Y84 input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(YgfW x t rv addr M Arg _ Run)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&Key&Out&Edit&End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid&Preserve&High).
destruct(YgYq s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(YhI x g bs tx msg fence first owns E R))as(more&Rz&Ext).
assert(KeyU:Ycv bs tx msg fence first u addr).
{ apply(YgU z u _ _ _ _ _ addr Keep).
apply(Ymg bs tx msg fence first g z addr Preserve).
exact(YgU x g _ _ _ _ _ addr(Ya3 x g _ _ _ _ _ E)Mode). }
assert(Cu:Cat u).
{
pose proof Layout as(_&_&catalogItems&_&_&_&_&_&_&Seed).
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_& ((Rows&_) &_) & ((Ix&_) &Fields&Links) &_) &_).
pose proof(Rows catalogItems Seed)as Rg.
destruct(Y6i g bs pl rows n bo arr tx log buf address msg fence first lo catalogItems Rg Ix Fields Links)as(Tables&_).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
pose proof(Yh4j input ctxt s0 k head cell dir floor packet limit sys g z val lower bs pl rows n bo arr tx log buf address msg fence first lo catalogItems addr D Sys Path U P Get(N.le_trans _ _ _ Time T)Floor Before After Tables Addr(YgU x g _ _ _ _ _ addr(Ya3 x g _ _ _ _ _ E)Mode)Rg PL O BA LowFloor SP Nib OriginHead(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit x g E CatX))as Gz.
destruct Out as[Ptr EndU Al Growth Keys Dom Byte Old _].
pose proof Mid as((_&_& ((Iy&_) &_) &_) &_).
pose proof(proj1 Iy)as RM.
pose proof RM as(h&_&_&_&H&_&_&BT&TF&FM&MT&FH&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
refine(YhJ6 head z u hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit(YI _ _ _ _ Get(path_mapped _ _ _ _ M Visit))Ptr EndU Al Growth Dom Byte _ Before ltac:(lia)LowFloor O BA FB _ _ _ RM Gz).
- intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros;apply Old;lia.
- unfold Yj;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
pose proof Finish as((_& ((R1&C1) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhn x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yn in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia)ltac:(lia)).
rewrite<-(f_equal memory E:memory g=memory x).
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_&_& (Ix&_) &_) &_).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
enough(Band:Yr1 g z ws bs)by exact(Band q0 ltac:(lia)High0).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yec g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(YpH g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(Ygl g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgvQ input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Get(N.le_trans _ _ _ Time T)Work Floor addr Kp Kb Addr Low Top(proj1(proj1 Ix))).
+pose proof(Ycf x g bs tx msg fence first addr(Ya3 x g _ _ _ _ _ E)Mode)as Held.
destruct(YlT g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YgvX input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
exists u,last,v;split;[exact Cu|].
refine(conj At(conj Key(conj KeyU(conj Finish(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))))).
destruct(Yfo s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End QbzW.
Module QbzX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfJ Qaa Qao QbZ QkI QZ.
Import Parameters.
Import QbyG QbYe Q7r QQx QdI Qjv Qbmx Qat Qds.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbyH QbQw Qbrb Qt4 QkD Qfb QaG Qdm Qno Qbv Qb1.
Lemma YhJq(origin u t:S)bs pl rows n bo arr tx log buf address msg fence first lo ev rec a:let builder:=BuilderKeyBuffer buf in YH ev ->w2n rec+104<=w2n ev ->Yfy origin bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u ->Ybw t bs pl rows n bo arr tx log builder msg fence first ->YaB t ev rec -> (forall q,scratchStart<=w2n q ->memory t q=memory u q) ->YbD t msg ->YrN u t bs tx msg ->Yuv bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros builder Fr Gap Live(Tables&_)St High Order Re.
pose proof(YcS t ev rec St)as Lo.
pose proof(YhHp origin u bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Lo Gap Live)as Joint.
destruct(Re(YRv u bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Keep).
refine(Yh4r t ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fr Lo Gap(proj1 St)_).
destruct Live as((_& (_&aa&ak&_&_&A&B) &_) &_).
assert(E:forall i,i=168 \/i=176 ->Yj t ev i=Yj u ev i).
{ intros i I;apply High;destruct Fr as(L&H&_);change scratchEnd with 2965299200 in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ybi;unfold Y8 in*;unfold Yj in E,Keep;split;rewrite E,Keep by auto;assumption.
Qed.
Lemma YhJr(pre t:S)bs pl rows n bo arr tx log builder msg fence first ev rec:YaB pre ev rec ->Yuv bs pl rows n bo arr tx log builder msg fence first pre ->YsJ pre t ev ->Yuv bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros St(Tables&c&r&aa&ak&Fr&Low&Gap& (E&R&_) &Linked)Tail.
pose proof(proj1 St)as(E0&R0&_);unfold YE in*.
rewrite E0 in E;injection E as<-;rewrite R0 in R;injection R as<-.
pose proof(YhHq pre t ev rec 168 bs tx msg fence first Fr Gap St(or_introl eq_refl)Tail)as(A&New&Path).
pose proof(proj1(YhHq pre t ev rec 176 bs tx msg fence first Fr Gap St(or_intror eq_refl)Tail))as B.
destruct(YhHo pre t Path)as(D&Byte&K).
pose proof(Ygwc pre t Path)as Keep.
assert(Keys:forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals pre)k).
{ intros k I;apply K;apply in_or_app;now left. }
split.
- exact(YUa pre t _ _ _ _ _ _ _ _ _ _ _ _ Tables Keys D Byte Keep).
- exists ev,rec,aa,ak;refine(conj Fr(conj Low(conj Gap(conj(proj1 New)_)))).
exact(YzE pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Keys D Byte Keep ltac:(intros i[->| ->];assumption)).
Qed.
End QbzX.
Module QbzY.
Import QcR QdV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLn QDI QY8 Qbyq Qbkl Qbkm QA3 QAB Qbys Qbyt QPE Q7r QbgO QdU Qb3 QC8 QbWV Qat QZ QT QU QbZ Qan QaF Qaa Qao QaE QQ Qa9 Qac Qai QJ Qab Qaj QY QaQ QN QkG Qdm QG Qay Qzw Qt4 QbzV QbzW QbrY Qd2 Qjv QbzX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhJs(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Cat after/\ Yuv bs pl rows n bo arr tx log builder msg fence first after/\ Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\ (exists owns,YZ after bs tx msg fence first owns/\owns ca 24) /\ Ybw after bs pl rows n bo arr tx log builder msg fence first/\ YaB after ev rec/\ storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yn4 s after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q ->memory after q=memory u q) /\ YnX u after bs tx msg fence first/\ Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\ Ycv bs tx msg fence first after addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yl last=Yl stop.
Theorem YhJt input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped start ->w2n(YD bs)+64<=w2n log ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YhJn s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->exists hit,YhJs start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Stored&Ce&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End)L0 PL OutLog BA FL Nib OriginHead SP FB.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(YhJp s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec en fin rv addr ca D Sys(reached_trans _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead Ce)as(u&t&v&Cu&At&A&KeyU&Lu&StoredU& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(YhIm s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT&Step).
destruct(YgiY s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(Yfa u t after bs tx msg fence first Keep(Ya3 t after _ _ _ _ _ E))as Pres.
assert(Commit:Cat t/\YrN u t bs tx msg).
{ refine(Yh4m input ctxt s0 k head u t bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address addr v D M0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At))Cu _ PL Before After OutLog BA FL Order KeyU A Edit).
destruct StoredU as(_&_&items&_&_&_&_&_&_& (prior& (rn&State) &Fl)).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl]. }
destruct Commit as(Ct&Reads).
exists hit,u,after,stop,addr;split.
{ exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit t after E Ct). }
split.
{ exact(Y39 bs pl rows n bo arr tx log builder msg fence first t after E(YhJq s u t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Gap Lu Tables St High(proj1(proj1(proj2 Ct)))Reads)). }
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yeg t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yey t after ev rec Data St)|].
split;[exact(YjF start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(Y98 s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QPE.YlP(Yl t)(Yl after));rewrite E;repeat split;intros;reflexivity. }
split.
*destruct(Yfo s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(YgP t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgU u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End QbzY.
Module QbzZ.
Import Qm0.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QC9 QnS Qbc7 QBJ QZZ Qbyl Qbym Qb8T Qbyo QbWZ Qbbt Q7r QQx Qbcs QbgH Qbfw QGb QC8 QbWV QbdV QRU Qat QT QkL QbZ Qan QaF QbL Qao QaG QfE QyX QaE QaU Qn2 Q4F Qmf QaN QQ QaI Qbd Qac Qai QJ Qab QY QN QG Qay Qa6 QdU Q4j QbF QbR Qbm Qzw Qt4 QbzK QbzL Qd2 QbTl Qbmu Qjv QbyG Qby4.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhJu(head:S)cell dir floor packet stop(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaB s ev rec ->YcD bs tx msg fence first s ev ->Ypu s ev rec -> (exists tail root stack,YaI s ev rec tail/\nested_frames root stack((ev,rec)::tail)) -> (forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->caller_path Yjy(YDi second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbT ls rt ->reached(creation_body second)h YbT en ->Y21 u en mid y r ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YBJ s pre ev rec ->YeW bs tx msg fence first pre ->Q pre ->evaluate(YbT,en)=(o,mid) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgiH en mid ev bs tx msg fence first o ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->Yuv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.
Theorem creation_dispatch_reads cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yr6 msg tx s ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->Ybc start pl ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YhJu head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yuv bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0&Marks&_).
destruct(YgwY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhHY s t op bs pl rows n bo arr tx log builder msg fence first Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yh(Yax op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykx s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkL bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
pose proof(YhIf s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->YaZ result ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(YkJ s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.Ydy in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(YhJV s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys s lower h pre false second result ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0 Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E)SP Nib(Yj3 input ctxt s0 k sys _ head D Root Path)PL FL O BA FB Gs). }
destruct(YRe h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&_).
pose proof(YhHp s y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as Jy.
exact(conj(proj1 Jy)(proj1(proj2 Jy))). }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAr _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yl pre=Yl en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Yn6 bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YE en ev)by(unfold YE;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbT,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl y=Yl mid))as(o&Body&Flow&Throw).
{ destruct(YgXa en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
pose proof(YhHp s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as J.
exact(Y39 bs pl rows n bo arr tx log builder msg fence first pre y Y(conj(proj1 J)(proj1(proj2 J)))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YkJ s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.Ydy in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhIe s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E) (YQo _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow _(Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(YgiI en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End QbzZ.
Module Qbza.
Import QcR QdV.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import QbfA QbnY Qbyk Qbcu QbdQ QZZ Qbyp QbdS QgW Qbyg Qbyh QbfN Qbyq QbnZ Qbyr QbdU Qbyf Qbyj Qbkl Q4j QAB Qbyu QbgN QdU Qbmx QC8 Qat QZ QT QU Qaw Qhv QbZ QvH Qan QaF Qaa QbL Qao QbR QaG QfE QaE QaU QbEz Qcm Qbm QQ Qa9 QbF Qbd Qac Qai QJ Qab QY QN Qdm QG Qay QiA Qzw QbzG QbzM QbzN QbzO QbzQ QbzR QbzT QbzU QbzV QbzY QbyF Qd2 Qjv QbzX QbyH QblZ Qblb QbzZ.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhJv(head:S)cell dir floor packet limit(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec after stop o ca sender,Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->Ygg2 y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaB after ev rec ->Ybw after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Yci after bs tx msg fence first ca ->Ypu after ev rec ->Yj after ev 216=panSem.Word(n2w 0) -> (exists tail root stack,YaI after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Q after ->Yn4 s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yuv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first after ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->Yuv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.
Theorem YhJw head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->YhJv head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhJu head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold YhJu.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit)Gpre.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YhIl s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
pose proof(YhJZ s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh0.
destruct(YgiW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(YgtI _ _ ev o Mp Flow Tail)as[Reject|Warm].
- assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
exact(YhHr s _ y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep LivePost(creation_packet_exit u en mid y _ last ev r Me F Out Exit Reject)).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(YgZg h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Yde prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start _ Yz M Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YgbF h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgbJ h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(YhJf s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow(YhJc s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Stack Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm ltac:(lia)ltac:(lia)Gpost)PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Alive.
destruct(YhJh s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Before After Flow Alive)as[(v&Lv&Sv&Gv&ToV&Rec&Handles&Reject&Path&TailR)|Deploy].
{ assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
exact(YhHr s v y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Lv(creation_packet_exit u en mid y v last ev r Me F Out Exit TailR)). }
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ destruct Target as(pm0&addr0&P0&A0&K0&Loc).
destruct Key as(_&pm&Ptr&MsgAt).
pose proof Live as(((_&_&_&Slot) &_&_&Msg&High) &_).
unfold Yj in P0,A0,Slot,Ptr,MsgAt.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
assert(F:Yj pre pm0 32=Yj s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yj in F;rewrite F,A0 in MsgAt;now injection MsgAt as<-. }
pose proof(YhJk s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Deploy PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Checks.
pose proof(YhJm s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Before After Layout Mp Fr Sep Stack Align Checks PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead)as Collision.
pose proof(YhJo s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YhJt s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o D Sys Site(reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)as(hit&entry&after&stop&sender&Gaft&ReadA&LiveU&Band&Slots&Held&Tables&St&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
exact(YhJr after y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec St ReadA(creation_packet_exit u en mid y after last ev r Me F Out Exit(YgtG after stop last ev(YgtK after stop ev o Ma Flow RunA) (YgtF _ _ _ Final)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgTc prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(Ygg4 _ _ _ _ _ _ _ Out Body(eq_trans Exit Final)) (reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step ReadA Gaft).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YT8 _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(YgbL _ _ _(proj1 Me)_ _ Caller).
*unfold YE;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(Yqp s after ev rec _ _(proj2(proj2 Chain)) (proj1(YqF _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yo by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End Qbza.
Module Qbzb.
Import QcR QdV.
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
Import QbfF Qbfr Qbye Qbnh Qbyv QKf QbfY Qblz QA3 QbWV Qhg Qbj QFv QAI QaW QnA QkG Qba QbzA QbzF Qzw Qt4 Qd2 QbfA QbnY Qbyk Qbcu QbdQ QZZ Qbyp QbdS QgW Qbyg Qbyh QbfN Qbyq QbnZ Qbyr QbdU Qbyf Qbyj Qbkl Q4j QAB Qbyu QbgN QdU Qbmx QC8 Qat QZ QT QU QbZ QvH Qan QaF Qaa QbL Qao QbR QaE QQ Qa9 QbF Qac Qai QJ Qab QY QN Qdm QG Qay Qjv Qbza Qbx1 QbU0 Qcp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhJx(head:S)cell dir floor packet stop(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached Yz s Yfw z/\evaluate(Yfw,z)=(Some(panSem.Return v),last) /\ mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ YiX z(strlit "csnap"::YfT) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yj z m 16=panSem.Word sender/\Yj z m 32=panSem.Word ca/\ Ybw z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ycv bs tx msg fence first z sender/\Yci z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ scratchStart<=w2n rec/\YaB a ev rec/\YaB z ev rec/\ Ypu a ev rec/\Yj a ev 216=panSem.Word(n2w 0) /\ (exists tail root stack,YaI a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\ storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yn4 s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yj z m 152=Yj z ev 168 ->Yj z m 160=Yj z ev 176 -> (exists e c,Ya6 last e c) ->Yuv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->Yuv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first last.
Theorem YhJy head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence -> (exists e c,Ya6 t e c) ->YhJx head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhJv head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Post Next. unfold YhJv.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step Ra Ga.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(YgyF a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YggD a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YggX en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YguC input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhIQ input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
pose proof(YhJO head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz&Replay).
destruct(Yfo a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Yggq a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
pose proof(guard_reads a z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec Ra(proj1(proj1 Stack)) (proj1 Tz)Ready Fr Lo Gap Hi(proj1(proj1(proj2 Gz)))Replay)as Rz.
destruct(Ygfo en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
exact(Y39 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z y E Rz). }
apply(Y39 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first last y(eq_trans Back Exit)).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach(reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfT ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
pose proof(proj1(proj2 Fr))as TopEv;change scratchEnd with 2965299200 in TopEv.
refine(Next a z last ev rec ca sender sp m v _ _ _ _ Rz Gz).
2:{ unfold Yj;rewrite(Hi(ev+n2w 168)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact AtA. }
2:{ unfold Yj;rewrite(Hi(ev+n2w 176)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact AtB. }
2:{ destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];[|congruence].
destruct Post as(e&c&S0).
exists e,c;exact(Yra t last e c(eq_sym(eq_trans(End w Ret)(eq_trans Back Exit)))S0). }
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0&H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgU a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yjg a en bs tx msg fence first owns R(YbJ _ _ _ _ NextA) (reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qbzb.
Module Qbzc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QZ QT QU Qaa Qao QQ Qnb Qjm QN Qas Qxp Qjt Qjd QJ QFZ Qoj Qbv Qcq QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhJz input ctxt s0 k(s opened entry:S)m ev child cr aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_open)s ->mapped s ->Y7 s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->Ya s(strlit "msg")m ->Ya s(strlit "kind")(n2w 2) ->Yj s m 152=panSem.Word aa ->Yj s m 160=panSem.Word ak ->w2n aa+32<=scratchStart ->w2n ak+32<=scratchStart ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->YH child ->w2n cr+104<=w2n child -> (forall a,~YJ4 cr a ->memory entry a=memory opened a) ->Yj entry child 168=panSem.Word aa/\Yj entry child 176=panSem.Word ak.
Proof.
intros D Site M(hp&fp&sp& (Hp&Fp&Sp) &Ord)Ev Ptr Room Msg Kind AA AK BA BK Open Fr Gap Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&Floor&Low&_).
assert(P:YaH s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
pose proof(YHr s opened ev m fp m _ _ M Ev Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybs s m 120)Open)as CodeRoom.
assert(LA:Y8(memory s)m 152=aa)by(unfold Y8;unfold Yj in AA;rewrite AA;reflexivity).
assert(LK:Y8(memory s)m 160=ak)by(unfold Y8;unfold Yj in AK;rewrite AK;reflexivity).
destruct(YczX input ctxt s0 k s opened m(n2w 2) (ValWord child)hp fp m D Site Kind Msg P Ord(N.le_refl _)Room CodeRoom ltac:(intros i[-> | ->];[rewrite LA;exact BA|rewrite LK;exact BK])Open)as(c& [= <-] &_& (CA&CK) &_&_).
assert(Above:forall i,i=168 \/i=176 ->Yj entry child i=Yj opened child i).
{ intros i I;apply Keep;intros(j&J&Eq);apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !Above by auto;rewrite !Ybs,CA,CK,LA,LK;auto.
Qed.
End Qbzc.
Module Qbzd.
Import QcR QdV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QDI QgW QKB Qbkl Qbkm QA3 QbnS QbnP QFp QbnO QdU Qb3 QC8 Qat QZ QT QcP Qch QcK Qjd Qan Qaa Qao QaG Qah QaE QbK QQ QbO Qac Qai QAl Qaf QJ Qab QY QN Qdm QG QbyK Qbz5 Qbz6 Qbz8 Qzw Qt4 Qby2 Qd2 QbWZ Qb8v QbyM QbyP QbyO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yn4 origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhK0 head cell dir floor packet stop parent sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YE entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->Yek(w2n cr)(globals entry) ->Yhu entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->Ycv bs tx msg fence first entry sender ->Yci entry bs tx msg fence first recipient ->YE origin parent ->YfW origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Y3s start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry ->YLl entry bs tx msg ->YhHw pre bs pl rows n bo arr tx log builder msg fence first final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Parent Packet L0 PL Out BA FL Nib OriginHead Input FP FB Gentry Reads.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YhI4 pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YQB pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YE p child)by(change(YE(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Ycf entry p _ _ _ _ _ _(Ya3 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yggl input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E Gentry)as Gp.
pose proof(YhHu head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main Pro)Layout Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (or_intror Key)Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as KeepCatalog.
refine(YhI1 pre bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _ Low(YhI2 pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Init Reads))Body Flow Cut _).
- change(Yhu(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbI _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qch.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(YftS input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(proj2(KeepCatalog site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qbzd.
Module Qbze.
Import QcR QdV.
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
Import QDI Qbnf Qbng QJO Qbyw Qbfh QJP Qbfg Qbkm QbWZ QxH QbgR Qb3 QbnN Qag Qjq Qb9 Qab Qae Qas Qbfr Qbye Qbnh Qbyv QbfY Qblz Qbkl QA3 Q4j QdU QC8 QbWV Qat QZ QT Qan QaF Qaa QbL Qao Qbj QaE QQ QbF Qai QJ QaW QY QN QG Qba Qah QMD Qzw Qby2 Qbz9 Qd2 QbW Qbzb Qbzc Qbx1 Qbzd Qbyc QbyM Qbtb Qbg8 Qt4 QbrE Qey QaG Qoj Qcq Qbv QbK.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guestAst Yi.
Theorem YhK1 head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycp s ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybc boot pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG boot))YaF ->Y3s boot pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhJx head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_)L0 PL Out BA FL Nib OriginHead Input FP FB.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
unfold YhJx.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior)AA AK Post ReadZ Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Yggg Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZj input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWE op opened entry m ca ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YNE bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWD op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:YnX z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya3 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgU z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key Yro ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)QMD.Y0Y key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:Yn4 s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(YgxN s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al(conj(N.le_refl _)Lim) (eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
assert(Ge0:Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry).
{ refine(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z entry Mz(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))_ _ _ Gz).
- intros key I0;rewrite G,<-Ge.
refine(Yap key Yd1c _(Yh guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- rewrite G,<-Ge.
refine(Yap(Yaf true)Yd1c _(Yh guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);vm_compute;reflexivity.
- intros;apply Lower;lia. }
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YhFa z bs pl rows n bo arr tx log builder msg fence first ev ReadZ Ez)as(aa&ak&Linked).
destruct(YhIN z bs pl rows n bo arr tx log builder msg fence first ev aa ak Linked)as(BA0&BK0).
destruct(YhJz input ctxt s0 k op opened entry m ev child cr(Y8(memory z)ev 168) (Y8(memory z)ev 176)D(reached_trans _ _ _ _ _ _ Site Path)Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Ptr)Bound Msg Tag ltac:(unfold Yj;rewrite Me;exact(eq_trans AA(Ybs z ev 168)))ltac:(unfold Yj;rewrite Me;exact(eq_trans AK(Ybs z ev 176)))BA0 BK0 Open Fc Gap Other)as(AddrA&AddrK).
assert(Mode:Yzn entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D Root(or_introl eq_refl))as Emp.
destruct(Yh94 input ctxt s0 k lower entry final child cr out m D Map Root Emp Act C Fc Gap Bottom Link Mode U P TimeE Call)as(Ef&Cf&_&KeepF).
assert(Reads:YrN z entry bs tx msg).
{ destruct(proj1 Tbl)as(p&old0&fresh0&warm0&Lay).
pose proof(proj1 Lay)as Ptr0;unfold Yn in Ptr0,H;rewrite H in Ptr0;injection Ptr0 as<-.
refine(Yh4K z entry bs pl rows n bo arr tx log builder msg fence first hp hp old0 fresh0 warm0 Lay(Hp hp H) (N.le_refl _) (eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))_).
intros q I;apply Lower;pose proof(YtT z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q I);lia. }
pose proof(YhK0 z bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop parent sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke E0 Good L0 PL Out BA FL Nib OriginHead Input FP FB Ge0(proj1(Reads(head_reads z bs pl rows n bo arr tx log builder msg fence first ReadZ))))as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(L:forall i,i=168 \/i=176 ->Yj last child i=Yj entry child i).
{ intros i I;destruct(YfR4 child cr i Fc Gap I)as(Away&Hi).
unfold Yj;rewrite(f_equal fst End:memory last=memory final).
apply KeepF;first[lia|now right|left;right;exists i;auto|exact Away]. }
refine(YhIO z last bs pl rows n bo arr tx log builder msg fence first ev child cr _(proj1(proj1(proj2 Gz))) (proj2(proj2 Linked))_ _ Fc Bottom Gap(eq_trans(L 168(or_introl eq_refl))AddrA)(eq_trans(L 176(or_intror eq_refl))AddrK)Post).
- refine(YhHy z bs pl rows n bo arr tx log builder msg fence first final last End _ _ Final).
+rewrite Dl,Df,(YbJ _ _ _ _ At);exact(YbJ _ _ _ _ Reach).
+rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- unfold YE;now rewrite(f_equal snd End:globals last=globals final).
- now rewrite(f_equal snd End:globals last=globals final).
Qed.
End Qbze.
Module Qbzf.
Import Qm0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbm7 QbvU Qbvo Qbvu Qbvv Qbvs Qbvr Qnf QC8 QcM QT Qaw Qan FrameIterationWork Qa5 Qcs QaE Qbr QaR QQ QaI Qai QaA QJ QY QN QG Qap Qay Qd2.
Import Qat Qjv Qbux QbwF Qac QbwG Qbx0 Qa9 Qcn QbTl Qe4 QnS Qby2 QbWV QbyJ Qb8T Qbfw Qn2 QbbO Qae Qab Qb8 QbU Qt4 Qbyd QbWa QbWZ QbU0 Qzw Qbze Qbzb Qbza QbzZ Q3U.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation lo:=(w2n packet+96).
Lemma YhK2 input ctxt s0 k lower sys cut x y kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->mapped head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->lower<=cut ->Y3s start pl ->YAZ start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yq6 head cut ->Qbr.driver_prefix head x ->Yan Yaq x=true ->cut<clock x ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YeW bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW x bs pl rows n bo arr tx log buf address msg fence first lo ->Yv6 start y bs tx msg fence first ->YbX start y ->evaluate(YR,dec_clock x)=(None,y) ->source_work YF YR(dec_clock x)=Some j ->YhDn YhCw(dec_clock x)y j -> (YbE(dec_clock x)y j ->Yuv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y) ->Yuv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.
Proof.
intros D Start main M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt G Ready Layout Logs Sep Bank Run W Case Rest.
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Ma.
destruct(YhEK(dec_clock x)y j Ma Run W Case)as[Finish|(pc&b&u&Pc&Fetch&Price&Kind&Site&Call&End)].
{ exact(Rest Finish). }
set(en:=Ybg(YaX(dec_clock x))pc)in*.
destruct(Ye8 x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(proj2(proj2(Earlier x Pr On Lt)))as Joint.
assert(Fund:Yve start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,x;exact(conj Le(conj Pr(conj On(conj Lt(conj eq_refl(conj Earlier Past)))))). }
rewrite Start in M,U,P,Sys,Input,Layout,Fund,Nib.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:destruct(classic(w2n b=241 \/w2n b=242))as[Paid|Last].
all:apply(Y39 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u y End).
3:{ assert(Create:w2n b=240 \/w2n b=245)by lia.
destruct Bank as(ev&rec&tail&root&stack& (St&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Sub.
pose proof(YpD _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)as J.
pose proof(YjF _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)as L.
pose proof(Ywm bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as H.
assert(Floor:w2n YG<=w2n bs)by lia.
refine(creation_dispatch_reads cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yab guestAst _ s0 D)U P Sys Path Hit Time Fund Floor KeyGap Create Fetch Call After B J(Y8a msg tx x en eq_refl(proj1(proj2 G))) (Yn6 bs tx msg fence first x en eq_refl Ready)L H SP PL ltac:(lia)ltac:(lia)BA Bo Nib(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G)_).
refine(YhJw head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(Yj3 input ctxt s0 k sys _ head D Sys Path)SP Bo _).
refine(YhJy head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(Yj3 input ctxt s0 k sys _ head D Sys Path)SP Bo(ex_intro _ ev(ex_intro _ rec(Yra y u ev rec(eq_sym End)St)))_).
refine(YhK1 head cell dir floor packet stop input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf address msg fence first lo kb D U P Sys Sub Time Floor SP B After L H _ eq_refl PL O BA Low Nib(Yj3 input ctxt s0 k sys _ head D Sys Path)Input Pl Bo).
destruct J as(_& (c&r&a&d&Fr&Lo&Gap&Stack&_) &_).
exists c,r;auto. }
2:{
destruct Bank as(ev&rec&tail&root&stack& (St&_) &_).
exact(YhIP cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yab guestAst _ s0 D)U P Sys Path(reached_trans _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Paid Fetch Call After B(YpD _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint) (Y8a msg tx x en eq_refl(proj1(proj2 G))) (Yn6 bs tx msg fence first x en eq_refl Ready) (YjF _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout) (Ywm bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)SP eq_refl PL O BA Low Nib Input Pl Bo(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G) (ex_intro _ ev(ex_intro _ rec(Yra y u ev rec(eq_sym End)St)))). }
destruct Bank as(ev&rec&tail&root&stack& ((E&R&_) &_) &Nest&Spill&_).
destruct(proj2 Sep ev rec tail(conj E(conj R Spill)))as(owns& (hp&_&_&_&Ptr&Al&Cap&_) &_).
assert(Hp:Yn u hp)by(change(Yn(Yl u)hp);rewrite<-End;exact Ptr).
exact(YhHt(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yab guestAst _ s0 D)U P Sys Path(reached_trans _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Quiet Fetch Call After B(YpD _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint) (Y8a msg tx x en eq_refl(proj1(proj2 G))) (Yn6 bs tx msg fence first x en eq_refl Ready) (YjF _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)SP(ex_intro _ hp(conj Hp(conj Al Cap)))PL Input).
Qed.
End Switch.
End Qbzf.
Module Qbzg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbvr QbRv Qbfw Qgi Qaa QfI QbR QaG QbF Qbd QAk Qcp QN Qa3 Qae Qru Qbvq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Qbvt Qbgd QbxQ QbxP Qt4 QQ QZ Qao Qad Qb9 Q3U QbxR Qab QgB.
Import QbxS QbwJ QX2 QbxT Qtn.
Definition YhK3(s t:S):Prop:=forall child rec p r tail,YaI s child rec((p,r)::tail) ->Ya6 t p r/\ Yu8 t p r/\YcC t p r/\Yzu t tail/\ exists l,YDI t p r l/\Yj t p 88=panSem.Word l.
Lemma YhK4(start s en z t:S)child top ev rec tail bs tx msg fence first hp:Yv6 start s bs tx msg fence first ->YhK3 s t ->YaI s child top((ev,rec)::tail) ->YkO s en ->YeW bs tx msg fence first s ->Ysp s ->Yn s hp ->w2n msg+176<=scratchStart ->mapped z -> (Yl t=Yl z \/exists h u,Yl h=Yl z/\ evaluate(YxA,h)=(None,u) /\Yl t=Yl u) ->YJm en z ev rec bs tx msg fence first -> (return_view z ev rec ->YhGX s z ev hp) ->YuS t ev rec tail.
Proof.
intros(((c&r&frames&root&stack&Live&Nest&Ch&_) &X) &CR)Next Current(High&_)Read Old Hp Low M End Exit Origin.
destruct(Next child top ev rec tail Current)as(New&Ex&Full&Tail&l&Place&Slot).
pose proof Current as(E&R&Chain).
pose proof(proj1 Live)as(V&C&_);unfold YE in V,E.
rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
pose proof(Ymq s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
destruct(X c r _ Current)as((old&_& (_&Tl&_) &_) &_).
pose proof(YhDb s c r _ bs tx msg fence first hp Current Read(CR c r _ Current)Hp)as Below.
inversion Nest as[|root' stack0 p' pr' tl ch rc NP Frc BelowC Gapc];subst.
destruct(YaM _ _ _ NP)as((Fr&Gap&_) &_).
pose proof(proj1 Frc)as Bottom.
assert(St:Ycp t).
{ exists ev,rec;refine(conj Fr(conj _(conj Gap New)));lia. }
destruct(YgjU en z t ev rec bs tx msg fence first Low M St End Exit)as((_&Obs&_) &_).
assert(Post:forall a,YhGT ev rec a ->memory t a=memory z a).
{ intros a Watch.
destruct End as[F|(h&u&H&Run&U)].
- now rewrite(f_equal(@memory 64 _)F:memory t=memory z).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(L:Ya6 u ev rec)by(change(Ya6(Yl u)ev rec);now rewrite<-U).
rewrite(f_equal(@memory 64 _)U:memory t=memory u),<-(f_equal(@memory 64 _)H:memory h=memory z).
exact(proj2(proj2(YhGU h u ev rec Mh Fr Gap L Run))a Watch). }
specialize(Origin(ex_intro _ t(ex_intro _ l(conj Full(conj Slot(conj Place Post)))))).
split;[exact Full|split;[exact Tail|]].
refine(YhEQ t ev rec tail _ Full Tail).
refine(YhDc s t ev rec tail hp(proj1(proj1(Old c r _ Current)))_ _ _).
- intros p q I;exact(Below p q(or_intror I)).
- intros p q I.
destruct(Ymt _ _ _ _ _ NP p q I)as(Above&Fp).
refine(Y3U s t ev p q _ Fp Above(Tl p q(or_intror I))).
intros a A;rewrite Obs;[apply High;change(w2n Yy)with scratchStart;lia|].
split;[now right|intro Bad;subst a;rewrite Yo in A by(pose proof(w2n_lt ev);lia);lia].
- intros b len Alloc;apply Origin.
exact(proj1(YhGS z t ev rec Fr Full(fun a W=>Post a(or_introl W)))b len Alloc).
Qed.
End Qbzg.
Module Qbzh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QeR Q9c QgT QZ QT Qaa Qao QaG QaU QaY QQ QdO Qef Qcp QJ QB8 Qmn QN Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qtn.
Definition YYK(s t:S)ev:Prop:= (forall i,i=8 \/i=88 \/i=232 ->Yj t ev i=Yj s ev i) /\ exists sp cap,Yj t ev 16=panSem.Word sp/\Yj t ev 232=panSem.Word cap/\w2n sp<=w2n cap.
Lemma push_slots(s t:S)ev r:mapped s ->YH ev ->YE s ev ->Yg1 s ev ->YiV s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r -> (exists rv,r=Some(panSem.Return rv)) /\globals t=globals s/\YYK s t ev.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top)Fit Width Run Flow.
unfold YiV,Ybk in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YQ9 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(Full&_);lia. }
destruct(Ydex s t ev base sp cap fp top rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)Low Gap Hi Lo Floor Ordered Top Width Run)as(G&_).
split;[now exists rv|split;[exact G|split]].
- intros i I;unfold Yj;apply(Y0f s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
+unfold Ymu;rewrite Yo by(pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->|[->| ->]];discriminate Eq.
- destruct(Yd8d s t ev base sp cap fp top rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)Low Gap Hi Lo Floor Ordered Top Width Run)as(b&h&c&_&_&_&H&C&L&_).
exists h,c;auto.
Qed.
Lemma YhK5(s t:S)args ev rec r:mapped s ->YH ev ->Ya6 s ev rec ->YiV s ev ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->r=None/\globals t=globals s/\YYK s t ev.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YEa s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
split;[reflexivity|exact(proj2(push_slots en z ev _ M Fr Ev Stack Bank Width Body Logic.I))].
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
destruct(push_slots en z ev _ M Fr Ev Stack Bank Width Body eq_refl)as((rv&Bad) &_);discriminate Bad.
Qed.
End Qbzh.
Module Qbzi.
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
Import panSem.
Import lemmas.
Import SourceSemantics Parameters.
Import asm.
Import alignment.
Import ffi.
Import Qtn QX2 QZ Qgi Qhv QZ5 Qaa QbR QaG QQ QbF QCZ QAk Qai QbE2 QA7 Qcp QN QG Qa3 QC1.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma YhK6 {F}(start s y:state 64 F)lower ev rec parent prev rest:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->clock y<=clock s ->Yvh start s ->YaI s ev rec((parent,prev)::rest) ->Yd9 s y parent prev ->Ya6 y parent prev ->Yu8 y parent prev ->YuS y parent prev rest -> (exists l,YDI y parent prev l/\Yj y parent 88=panSem.Word l) ->Yvh start y.
Proof.
intros M Base U0 P0 Low Clk((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&L&PB) &X)Chain Obs St Ex Packet(l&Place&Slot).
assert(U:YC QG.entry_call start(lower+1)).
{ intros p s0 f args b ls sh Ok At C Q Time;exact(U0 p s0 f args b ls sh Ok At C Q ltac:(lia)). }
assert(P:YB QG.entry_call start(lower+1)).
{ intros tag a scratch frame At Time;exact(P0 tag a scratch frame At ltac:(lia)). }
pose proof St as(Act&Cur&_).
destruct(X ev rec _ Chain)as((old&_& (_&Tl&_) &_) &_&_&Parked).
destruct Chain as(E&R&Chain).
unfold YE in E,Ec;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
pose proof(Ymq _ _ _ _ Sp _ Chain)as Eq;injection Eq as Eq;subst frames.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Sp as[|e r p0 q0 kind msg tl Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0&Ht);injection Ht as<- <- <-.
inversion L as[|r p1 kind1 st1 R8 R16 K1 Launched LP];subst.
assert(Ep:p1=prev).
{ destruct Link as(_&V&_);unfold Yj in*;congruence. }
subst p1.
destruct(YaM _ _ _ NP)as((FrP&GapP&_) &_).
assert(Obs16:forall i,List.In i[16;48;56] ->Yj y prev i=Yj s prev i).
{ intros i I;unfold Yj;apply Obs;apply(Y6W parent prev prev i GapP(or_introl eq_refl)); [destruct I as[<-|[<-|[<-|[]]]];lia|destruct I as[<-|[<-|[<-|[]]]];discriminate]. }
pose proof(YfDo start s y lower root stack0 ev rec parent prev rest M Base U P Low N LP Act Cur Obs16)as Rec.
destruct(YWY start s y root stack0 parent prev rest NP SpP LP Clk(fun a A=>Obs a A))as(SpY&LY).
assert(High:forall a,w2n parent+280<=w2n a ->memory y a=memory s a).
{ intros a Hi;apply Obs;split;[right;exact Hi|].
intro Collision;subst a;rewrite Yo in Hi by(pose proof(proj1(proj2 FrP));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(PBy:parked_banks(memory y)rest=true).
{ rewrite(YfDe s y root stack0 parent prev rest NP High).
cbn[parked_banks]in PB;apply andb_true_iff in PB as(_&Ok);exact Ok. }
split.
- exists parent,prev,rest,root,stack0.
exact(conj(conj St(conj Ex Rec))(conj NP(conj SpY(conj LY PBy)))).
- intros q v tail(Q&V&Ch).
unfold YE in Q,Act;rewrite Act in Q;injection Q as<-;rewrite Cur in V;injection V as<-.
pose proof(Ymq _ _ _ _ Ch _ SpY)as Eq1;injection Eq1 as ->.
split;[exists l;exact(conj(conj St(conj Ex Rec))(conj Packet(conj Place Slot)))|].
exact(YfQf s y root stack0 parent prev rest NP(fun p b I=>Tl p b(or_intror I))Parked High).
Qed.
End Qbzi.
