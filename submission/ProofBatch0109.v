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
Module Qbxe.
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
Import QZ QeU QYz QbxT Q9e QgP QT Qaa Qao QaG QaU QaY QQ QdM Qej Qcn QJ QCf QmL QN Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhHU(s t:S)ev rec l r:mapped s ->YH ev ->YF s ev ->Yg8 s ev ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->YDQ t ev rec l -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall p,YhHB ev rec l p ->memory t p=memory s p.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Rest)Bound(Fit&Side)Bank Width Run Flow p Small.
unfold YhHB in Small.
specialize(Side base cap B Cap);unfold Yi5,Ybn in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- assert(Same:forall i,i=8 \/i=232 ->Yl t ev i=Yl s ev i).
{ intros i I;unfold Yl;apply(Y0z s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
- destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
unfold YmA;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
specialize(Bank base cap);rewrite !Same in Bank by auto;specialize(Bank B Cap).
apply(Y0z s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
+unfold YmA;lia.
+intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YRt s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq).
now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma YhHV(s t:S)args ev rec l r:mapped s ->YH ev ->Ya7 s ev rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->YDQ t ev rec l ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall p,YhHB ev rec l p ->memory t p=memory s p.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bound Bank Place Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YEj s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(YhHU en z ev rec l _ M Fr Ev Stack Bound Bank Place Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(YhHU en z ev rec l _ M Fr Ev Stack Bound Bank Place Width Body eq_refl).
Qed.
End Qbxe.
Module Qbxf.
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
Import QYz QcD QbWX QbxT Qbxd QbxS Qbxe Q9e Qbis QbWU Qas QZ QBm Qa2 Q7t QC5 Qyh Qaa Qao QqO QaE QaY Qbn QQ QWx QzF QuO QbEA QN QLm Qae QR7 QbxO QbxR.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhHW(s t:S)p ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:let builder:=BuilderKeyBuffer buf in let Good:=fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (p=YBc \/p=YuW) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->return_view t ev rec -> (exists ws item,Yaz s ws item) ->Good s ->Good t.
Proof.
intros builder Good Before After Q M Fr Low Gap Bank Ix Zero Run Flow(z&l&Pz&Slot&Place&Post)Old G.
assert(Shape:p=Seq YpF(YAl p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqv YpF(YAl p)s t r ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(YhHT s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp&top&Step&Saved).
pose proof(YfRg s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as Scratch.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bu:Yl3 u ev rec).
{ apply(YAq s u ev rec);[|exact Bank].
intros i I;unfold Yl;apply Scratch.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(YdfG s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yub(YAl p)u t ev rec 1 r(Ydez p Q)Mu Fr(proj1 Iu)Push Flow')as((Et&Ct&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(PlaceT:YDQ t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->Yl z ev i=Yl t ev i).
{ intros i I;unfold Yl;apply Post;unfold YhH0;right.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-!K by auto;apply Place. }
assert(High:forall a,YhHB ev rec l a ->memory t a=memory s a).
{ intros a Small;transitivity(memory u a).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YZ3 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YZ3 1],u)=(r,t))in Push];exact(YhHV u t _ ev rec l r Mu Fr(proj1 Iu)Gap Bu PlaceT Push Flow a Small).
- unfold YhHB in Small;apply Scratch;[lia|].
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;refine(YbN k _(YbK k 8)(YAl p)_ u t _(proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
refine(YhHA bs pl rows n bo arr tx log buf address msg fence first lo s t ev hp top Before After(proj1(proj1 Ix))Et _ _ Old(YhHC s t z ev rec l Fr Pz Slot(fun a W=>Post a(or_introl W))High)G).
- destruct Step as[Ptr Hb Al Span BG TG Du Bu0 W].
constructor;[exact Ptr|unfold Yn;rewrite K by(cbn;tauto);exact Hb|exact Al|exact Span|rewrite K by(cbn;tauto);exact BG|rewrite K by(cbn;tauto);exact TG|congruence|congruence|].
intros a A;rewrite Keep;[now apply W|change(w2n hp<=w2n top<=scratchStart)in Span;lia].
- intros k I;rewrite K;[now apply Saved|destruct I as[<-|I];[now left|right;apply in_or_app;now right]].
Qed.
End Qbxf.
Module Qbxg.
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
Import QbWW QbbX QbWV QDp QbbS QbbV Q97 Qas Qjm Qb0 QU QC5 Qmo Qao QfC QaG QqO QaE Qos QQ QuO QX4 QeC QN QcN.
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
Lemma YhHX(s u a c:state 64 F)child parent:Yfk bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->mapped u ->Ya u(strlit "child")child ->YH parent ->YF c parent -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->Layout u ->evaluate(Yiw,u)=(None,a) ->evaluate(YoR,a)=(None,c) ->Layout a/\Layout c.
Proof.
intros Joint Ch M Name Fr Ac View Cu Roll Account.
injection View as Mem Dom Be.
pose proof(YI _ _ _ _ Roll M)as Ma.
assert(Act:YF a parent).
{ unfold YF;rewrite<-(Y95 a c None _(proj1 Ma)Account);exact Ac. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:Yfs u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfs;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yij s u bound x Mem Dom Be Ra)(conj(Yij s u bound y Mem Dom Be Rb)Sep)))))). }
pose proof(YgW7 start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT u a child bound x y M Name Fc Ru(Yox s u child msg Mem Links)Roll Cu)as Ca.
pose proof(YgW8 start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT a c parent Ma Act Fr Account Ca)as Cc.
exact(conj Ca Cc).
Qed.
Lemma YhHY(u c:state 64 F)child parent previous:mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx u bs tx msg fence first[(parent,previous)] ->YcF u parent previous ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo ->Layout u ->evaluate(Ydm,u)=(None,c) ->Layout c \/YgLN u parent msg.
Proof.
intros M Fr Above Ch Ix Chain Pk Logs Floor(Ready&Safe)Lu Succ.
destruct(classic(YgLN u parent msg))as[Bad|Clear];[now right|left].
pose proof(proj1(proj1 Ix))as A.
refine(YgWD start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb M Fr Above Ch Ix Chain Pk Logs Floor LT _ Succ).
refine(YgWE start u parent bs pl rows n bo arr tx log buf address msg fence first lo kb Lu(Safe parent A)_).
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
End Qbxg.
Module Qbxh.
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
Import QbbR QmC QcD QEg Qjo QFj QDp Qas Qjm Qb0 QH5 QT Qa2 QU QxH Qvx Qao QaE QQ QuO QbDo Qaz QN Qap Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Storage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma YhHZ(s t:state 64 F)child bound account storage ws item L:let Rows:=fun x=>YbL x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in mapped s ->Ya s(strlit "child")child ->YH child ->Yfs s bound child account storage ->Ybh s child msg ->evaluate(Yiw,s)=(None,t) ->YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Rows s ->Yaz t ws item/\Rows t.
Proof.
intros Rows M Ch Fr Access Links Call C R0.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YXH s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Entry:YbS en ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ exact(YcT s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C). }
pose proof(Yi2 s en bound child account storage eq_refl Access)as Ra.
assert(R1:Rows en)by exact(YcX s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl R0).
split.
2:{ refine(YcX last(set_locals(locals s)last)bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl _).
exact(YgW5 en last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L child bound account storage ret M After R1 Name Fr Ra Links Body). }
apply(Yp4 last(set_locals(locals s)last)ws item);try reflexivity.
pose(O:=Ynn ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YF6 en ws item kb bs pl rows n bo arr tx log builder msg fence first Entry)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YaB YE(Yh guestFn_rollback_child_access)en)as(k&Debit).
destruct(YfQj en last bs tx msg fence first O child bound account storage ret k M Name Fr Ra Links Tables BsR TxR MsgR Body Debit)as(_&Own&Keep&_).
assert(Keys:forall key,FLOOKUP(globals last)key=FLOOKUP(globals en)key).
{ intro key;refine(YbN key _(YbK key 12)_ _ en last _(proj1 M)Body);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(proj1 Entry)as(hp&H&A&Cap&Low&R).
exists hp;split;[unfold Yn;rewrite Keys;exact H|].
refine(conj A(conj Cap(conj Low(YiZ en last hp hp ws item R(N.le_refl _) (Keys _)D B _)))).
intros b len a Seg;exact(Keep b len a(or_intror Seg)).
Qed.
End Storage.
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
Import Qfg QbWX QbxT QbxN QbSI QbxS Qbxh Qbiu QDp Qas Qjm Qb0 QU QC5 QbQw Qaa Qao QfC QaG QqO QaE QQ Qjh QuO QN Qae.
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
Let Good:=fun s:state 64 F=>YfY s bs pl rows n bo arr tx log buf address msg fence first lo.
Lemma YhHa(u a c:state 64 F)parent previous:YH parent ->scratchStart<=w2n previous ->YcF u parent previous -> (forall p,scratchStart<=w2n p ->memory a p=memory u p) ->mapped a ->YF a parent ->evaluate(YoR,a)=(None,c) ->Layout a ->Good a ->Good c.
Proof.
intros Fr Low Full High M A Account(ws&item&L&_&_&_&_& (Cache&_) &_)Ga.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Full as(_&_&_&_&_&_&_&_&_&_& (l&_&_&_&Slot&_) &_).
assert(K:forall p,YQU parent previous p ->memory c p=memory a p).
{ intros p W;apply(YNF a c parent None(proj1 M)A Account).
intros i I E;unfold YQU in W;apply(f_equal w2n)in E;cbn in I;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Head:YhH9 a c parent).
{ refine(YhHC a c u parent previous l Fr Full Slot _ _).
- intros p W;rewrite K by exact W;rewrite High by(unfold YQU in W;lia);reflexivity.
- intros p W;apply K;unfold YhHB in W;unfold YQU;lia. }
pose proof Cache as(hp&H&Al&Max&_).
pose proof(Y95 a c None)as Key.
assert(Keys:forall k,FLOOKUP(globals c)k=FLOOKUP(globals a)k)by(intro k;exact(Key k(proj1 M)Account)).
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
refine(YhHA bs pl rows n bo arr tx log buf address msg fence first lo a c parent hp hp BL LT A _ _(fun k _=>Keys k) (ex_intro _ ws(ex_intro _ item Cache))Head Ga).
- unfold YF;rewrite Keys;exact A.
- constructor;[exact H|unfold Yn;rewrite Keys;exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys|apply Keys|exact D|exact B|].
intros p Bound;apply(YNF a c parent None(proj1 M)A Account).
intros i I;apply Yq3;[exact Fr|cbn in I;lia|change(w2n hp<=scratchStart)in Max;lia].
Qed.
Lemma YhHb(u a:state 64 F)child parent previous bound x y:YH parent ->scratchStart<=w2n previous ->YcF u parent previous -> (forall p,scratchStart<=w2n p ->memory a p=memory u p) ->mapped u ->Ya u(strlit "child")child ->YH child ->Yfs u bound child x y ->Ybh u child msg ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->YF a parent ->evaluate(Yiw,u)=(None,a) ->Layout u ->Good u ->Good a.
Proof.
intros Fr Low Full High M Name Fc Ru Links Iu Aa Roll(ws&item&L&_&_&_&_&C&_) ((Logs&Active) &Clear&Capacity).
pose proof(proj1(proj1 Iu))as A.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Full as(_&_&_&_&_&_&_&_&_&_& (l&_&_&_&Slot&_) &_).
assert(Head:YhH9 u a parent).
{ refine(YhHC u a u parent previous l Fr Full Slot _ _).
- intros p W;symmetry;apply High;unfold YQU in W;lia.
- intros p W;apply High;unfold YhHB in W;lia. }
destruct Head as(Alloc&Header).
destruct(YgpY u a bs pl rows n bo arr tx log builder msg fence first child bound x y M Name Fc Ru Links Roll(proj1(proj1(proj2 Iu))))as(Pres&_).
destruct(YMR u u parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Active parent A))as(R&Rows&Sep).
destruct(YhHZ bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT u a child bound x y ws item R M Name Fc Ru Links Roll C Rows)as(Cache&RowsA).
assert(Id:forall e,YF a e ->e=parent).
{ intros e Ae;unfold YF in Ae,Aa;rewrite Aa in Ae;now injection Ae. }
split;[split|split];intros e Ae;rewrite(Id e Ae).
- intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1&H2&H3).
destruct(Logs parent A v d c H1 H2 H3 Small Heap)as(Floor&owns&Rt&O).
exact(conj Floor(ex_intro _ owns(conj(Pres owns Rt)O))).
- refine(Y6g a parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo R RowsA _).
intros r I b len c k Hit;exact(Sep r I b len c k(Alloc b len Hit)).
- intros(w&q&b&len&c&k&Other&Hit&Rest).
destruct(live_cache_unique a ws item w q Cache Other)as(-> & ->).
apply(Clear parent A);exists ws,item,b,len,c,k;exact(conj(proj1 C)(conj(Alloc b len Hit)Rest)).
- intros v d S0 Data Size;destruct(Header v d 1 S0 Data Size)as(H1&H2&H3).
exact(Capacity parent A v d H1 H2 H3).
Qed.
End Result.
End Qbxi.
Module Qbxj.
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
Import QbWX Qbxi QDp Qas Qjm Qb0 QZ QU QC5 Qao QfC QaG QbE QqO QaE Qos QQ QuO Qaz QN Qap QUX QcN.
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
Let Good:=fun s:state 64 F=>YfY s bs pl rows n bo arr tx log buf address msg fence first lo.
Lemma YhHc(s u a c:state 64 F)child parent previous:Yfk bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->mapped u ->Ya u(strlit "child")child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->Yl u parent 216=Word(n2w 0) ->YcF u parent previous -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->Layout u ->Layout a ->evaluate(Yiw,u)=(None,a) ->evaluate(YoR,a)=(None,c) ->Good u ->Good c.
Proof.
intros Joint Ch M Name Fr Low Gap Parent Iu Buf Zero Full View Cu Ca Roll Account Gu.
destruct(YaB YE Yiw u)as(k&W).
destruct(Yf6M s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Iu Buf(or_introl Zero)View Roll W)as(_&_&Ia&_&High&_).
injection View as Mem Dom Be.
assert(Keep:forall p,scratchStart<=w2n p ->memory a p=memory u p)by(intros;rewrite Mem;now apply High).
refine(YhHa start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT u a c parent previous Fr Low Full Keep(YI _ _ _ _ Roll M) (proj1(proj1 Ia))Account Ca _).
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:Yfs u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfs;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yij s u bound x Mem Dom Be Ra)(conj(Yij s u bound y Mem Dom Be Rb)Sep)))))). }
exact(YhHb start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT u a child parent previous bound x y Fr Low Full Keep M Name Fc Ru(Yox s u child msg Mem Links)Iu(proj1(proj1 Ia))Roll Cu Gu).
Qed.
End Result.
End Qbxj.
Module Qbxk.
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
Import QcD Qfg QbSI QbWV QbbV Q97 QbbU Qas QZ Qa2 QU Qmo QbQw QmN Qao QfC QqO QaE Qng QeG QQ QX4 QeC Qbi QN Qat Qau QbAC Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YhHd {F}(s t:state 64 F)parent:Prop:=forall hp,Yn s hp ->forall b len,YcH t parent b len ->YcH s parent b len \/w2n hp<=w2n b.
Theorem YhHe {F}(start s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Yex s parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx s bs tx msg fence first[(parent,previous)] ->YcF s parent previous ->YJ8 s parent bs pl rows n bo arr tx log builder msg fence first ->Yvl s parent fence ->w2n log+YP<=w2n tx ->YgWC start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb ->evaluate(Ydm,s)=(None,t) ->YhHd s t parent ->packet_live t t parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\ ~YgLN t parent msg.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After(ws&item&L&Work&PW&Placed&Loc&Prefix&Gap&Rows&ItemAway&RowAway)E Growth.
pose proof Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
pose proof(YgWA s t child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor hp old fresh warm(conj Lay(proj2 Ix))E)as Keep.
destruct(Yf6W s t hp M H A Max E)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Keys:forall k,List.In k[strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(YbN k _(YbK k 12)_ _ s t _(proj1 M)E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,Yav(YcH s parent)r ->forall b len a,YV r b len ->YC b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold YC in Cell;split;[lia|].
intros p k Alloc;pose proof(Away p k b len Alloc Seg)as Clear;unfold YU in Clear;lia. }
split.
- refine(Y6g t parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ _).
2:{ intros r Inner b len q k Hit Seg.
destruct(Growth hp H b len Hit)as[Old|New];[exact(RowAway r Inner b len q k Old Seg)|].
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base&Width&Wide&Rep) &_).
right;pose proof(proj2(proj2(YcI s hp _ _ _ _ Rep Base Wide q k Seg)));lia. }
refine(YgWB s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L Rows Lay After Dom Byte _(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))_ Pt Al Span).
+intros k I;apply Keys;cbn in I|-*;tauto.
+intros a[[B|[T|[Msg|(r&b&len&I&S&W)]]]|J].
*apply Early;unfold YC in B;lia.
*apply Early;unfold YC in T;lia.
*apply LK;right;right;now left.
*apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base&Width&Wide&Rep) &_).
exact(Protected r(RowAway r Inner)b len a S W(proj2(proj2(YcI s hp _ _ _ _ Rep Base Wide b len S)))).
*apply Early;unfold YC in J;lia.
- intros(w&q&base0&len0&c&k&Other&Alloc&Seg0&_&_&Bad).
pose proof Cache as(h&H0&_&_&Low&C0).
assert(h=hp)by(unfold Yn in H,H0;rewrite H in H0;injection H0;auto);subst h.
assert(NewCache:Yaz t ws item).
{
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(YiZ s t hp top ws item C0(proj1 Span) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
*pose proof Placed as(_&_&_&tab&_&_&_&_&Id&End&_).
pose proof C0 as(_& (_&Slot) &_&Earlier&_).
unfold Yl in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
apply Early;unfold YC in Cell;lia.
*exact(Protected item ItemAway b len a Seg Cell(proj2(proj2(YlJ s hp ws item Low C0 b len(or_intror Seg))))).
}
destruct(live_cache_unique t ws item w q NewCache Other)as(-> & ->).
apply Bad;destruct(Growth hp H base0 len0 Alloc)as[Old|New];[exact(ItemAway base0 len0 c k Old Seg0)|].
right;pose proof(proj2(proj2(YlJ s hp ws item Low C0 c k(or_intror Seg0))));lia.
Qed.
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
Import QblH QbWX QbbX Qbxk Qbix QDp QbbV Q97 Qas QU Qmo Qao QfC QaG QqO QaE QQ QX4 QeC QN Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhHf(start u c:S)child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in let Good:=fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx u bs tx msg fence first[(parent,previous)] ->YcF u parent previous ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->evaluate(Ydm,u)=(None,c) ->YF c parent ->Good u ->~Good c ->exists hp,Yn u hp/\~YgtP u c bs tx msg fence first parent hp.
Proof.
intros builder Good BL LT M Fr Above Ch Ix Chain Pk Logs Floor Lu Succ Et Old Lost.
pose proof(proj1(proj1 Ix))as A.
pose proof Old as((Ready&Safe) &Away&Capacity).
pose proof(Away parent A)as Clear.
assert(Layout:YgWC start u parent bs pl rows n bo arr tx log buf address msg fence first lo kb).
{
refine(YgWE start u parent bs pl rows n bo arr tx log buf address msg fence first lo kb Lu(Safe parent A)_).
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
assert(Growth:YhHd u c parent).
{ intros h Ptr b len Alloc.
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct Alloc as[D|(l&cap&S0&Data&Size&Small&Heap&Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Vector l b cap S0 Data Size Small)as[(P&B&C)|(New&_)];[left;right;exists l,cap;auto 8|now right]. }
destruct(YhHe start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb M Fr Above Ch Ix Chain Pk Logs Floor LT Layout Succ Growth)as(Live&Clean).
pose proof(proj1(Ygpc u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor Succ))as Pres.
assert(Id:forall e,YF c e ->e=parent).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
split;[split|split];intros e Ae;rewrite(Id e Ae);[|exact Live|exact Clean|].
- intros l data cap Slot Data Size Small Heap.
destruct(Vector l data cap Slot Data Size Small)as[(A0&B&C)|(New&_&Own)].
+destruct(Ready parent A l data cap A0 B C Small Heap)as(Fit&owns&T&O).
split;[exact Fit|exists owns;exact(conj(Pres owns T)O)].
+split;[lia|exact Own].
- intros l data Slot Data Tiny.
destruct(Vector l data 1 Slot Data Tiny ltac:(change(dimword 64)with 18446744073709551616;lia))as[(A0&B&C)|(_&Impossible&_)];[exact(Capacity parent A l data A0 B C)|lia].
Qed.
End Qbxl.
Module Qbxm.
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
Import QYz QbxT QbxN QbxS Qbxe Q9e Qbis QbWU Qas QZ QBm QC5 Qyh Qaa Qao QfC QqO QaY QQ QWx QzF QuO QbEA QN Qae QR7 QbxO QbxR.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbxT QbxN QbxS Qbxh Qas QU QC5 Qaa Qao QfC QaG QqO QQ QuO QN Qae QbxQ QbxY QbxP Qmo QbAC Qad.
Import alignment.
Lemma YhHg(u a c:S)parent previous:YH parent ->scratchStart<=w2n previous ->YcF u parent previous -> (forall p,scratchStart<=w2n p ->memory a p=memory u p) ->mapped a ->YF a parent ->evaluate(YoR,a)=(None,c) ->YhH9 u c parent.
Proof.
intros Fr Low Full High M A Account.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Full as(_&_&_&_&_&_&_&_&_&_& (l&_&_&_&Slot&_) &_).
assert(K:forall p,YQU parent previous p ->memory c p=memory a p).
{ intros p W;apply(YNF a c parent None(proj1 M)A Account).
intros i I E;unfold YQU in W;apply(f_equal w2n)in E;cbn in I;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YhHC u c u parent previous l Fr Full Slot _ _).
- intros p W;rewrite K by exact W;rewrite High by(unfold YQU in W;lia);reflexivity.
- intros p W;assert(B:YQU parent previous p)by(unfold YhHB in W;unfold YQU;lia).
rewrite K by exact B;apply High;unfold YQU in B;lia.
Qed.
Theorem YhHh(s t:S)p ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in(p=YBc \/p=YuW) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->return_view t ev rec ->YhH9 s t ev.
Proof.
intros builder Q M Fr Low Gap Bank Ix Zero Run Flow(z&l&Pz&Slot&Place&Post).
assert(Shape:p=Seq YpF(YAl p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqv YpF(YAl p)s t r ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
pose proof(YfRg s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as Scratch.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bu:Yl3 u ev rec).
{ apply(YAq s u ev rec);[|exact Bank].
intros i I;unfold Yl;apply Scratch.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(YdfG s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(PlaceT:YDQ t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->Yl z ev i=Yl t ev i).
{ intros i I;unfold Yl;apply Post;unfold YhH0;right.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-!K by auto;apply Place. }
assert(High:forall a,YhHB ev rec l a ->memory t a=memory s a).
{ intros a Small;transitivity(memory u a).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YZ3 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YZ3 1],u)=(r,t))in Push];exact(YhHV u t _ ev rec l r Mu Fr(proj1 Iu)Gap Bu PlaceT Push Flow a Small).
- unfold YhHB in Small;apply Scratch;[lia|].
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YhHC s t z ev rec l Fr Pz Slot(fun a W=>Post a(or_introl W))High).
Qed.
Lemma YhHi(s t:S)parent prec hp0 child:mapped s ->YH parent ->w2n child+280<=w2n parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->Yn s hp0 ->w2n hp0<=w2n Yy ->aligned 3 hp0 ->YcF s parent prec ->evaluate(Ydm,s)=(None,t) ->YhH4 s t parent hp0.
Proof.
intros M Fr Gap E Ch H Lim Al Full Run.
destruct(Yf6W s t hp0 M H Al Lim Run)as(top&P&_).
exact(YhH5 s t parent hp0 top P(YhHI s t parent prec hp0 child M Fr Gap E Ch H Lim Al Full Run)).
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
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qbm5 QzT QbRb Qui Qbxf QbmJ QbxR Q9e Q97 Qb2 Qyh Qc5 QbN QLb QP8 QzF QX4 Qab QsB Qds QdS Qbxg QbWU Qbxj Qbxl QbxP QbxY Qae Qbm6 QbWX Qbxi Qas QZ QU Qao QfC QaG QbE QqO QaE Qos QQ QuO QN QUX QbxQ Qbxm QmN Qma QeC Qaz Qap QbxS Qbxa Qbit QbxZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhHj(u s:S)parent b len:memory s=memory u ->YcH u parent b len ->YcH s parent b len.
Proof. unfold YcH,YeO,Yl;intros E;now rewrite E. Qed.
Theorem YhHk(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop hp:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBM bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaH x child rec((parent,previous)::rest) ->YkR x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg8O bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjk s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfO s parent previous) ->Ya u(strlit "child")child -> (p=Ykj \/p=YlU) ->evaluate(p,u)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->Yn s hp ->YhHM s v parent hp bs tx msg fence first.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Which Arm Flow ViewEnd Hp.
pose proof Stack as(Ev&Rc&_);unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yv2;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yex u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YR2 s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yae u parent).
{ apply(Yjs s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGm;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcF u parent previous).
{ apply(Yop s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvl u parent fence)by(unfold Yvl,Yl;rewrite Mem;exact Floor).
pose proof(Ygvf start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yl u parent 216=Word(n2w 0))by(unfold Yl;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- destruct(Ygvg s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
intros b len Alloc.
pose proof(proj1(YhHh c v YBc parent previous o bs pl rows n bo arr tx log buf msg fence first(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd)b len Alloc)as AtC.
destruct(YaB YE Yiw u)as(k&W).
destruct(Yf6M s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_&_&Ia&_&High&_).
assert(Keep:forall p,scratchStart<=w2n p ->memory a p=memory u p)by(intros;rewrite Mem;now apply High).
left;apply(YhHj u s parent b len(eq_sym Mem)).
exact(proj1(YhHg u a c parent previous Fr Low Pu Keep(YI _ _ _ _ Roll Mu) (proj1(proj1 Ia))Account)b len AtC).
- destruct(Ygvh head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
intros b len Alloc.
pose proof(proj1(YhHh c v YuW parent previous o bs pl rows n bo arr tx log buf msg fence first(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd)b len Alloc)as AtC.
destruct(proj1(proj1(proj2 Iu)))as(h&_&_&_&Ptr&Al&Max&_).
assert(Hu:Yn u hp)by(unfold Yn;rewrite Keys by(right;now left);exact Hp).
unfold Yn in Ptr,Hu;rewrite Hu in Ptr;injection Ptr as<-.
assert(R:YhHM u c parent hp bs tx msg fence first).
{ apply YhHN.
- exact(YhHi u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch Hu Max Al Pu Succ).
- exact(YhHL u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ). }
destruct(YgpW bs pl rows n bo arr tx log builder msg fence first c v YuW parent previous o(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow)as(_&_&_&Pass&_).
destruct(YhHO u c v parent hp bs tx msg fence first R Pass b len AtC)as[Old|New];[left|now right].
exact(YhHj u s parent b len(eq_sym Mem)Old).
Qed.
End Return.
End Qbxn.
Module Qbxo.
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
Import QcD Qbm5 Qbj2 Q34 QbOX Qfg QzT QbWV Qbgc QbQu Q63 QJD Qui QbmJ Qbgb Q9e Qbis QXd Qbj5 QbgJ Q97 Qbm7 Qb2 Qas QZ Qaa QfC QaG QqO QQ QLb QP8 QX4 Qab QaS QsB QeC QaQ QN Qds Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YhHl(x en mid u:S)child rec parent previous message rest msg:YsA x en child rec parent previous(n2w 2)message rest ->Yx0 x msg ->YkR x en -> (forall a,w2n rec<=w2n a ->YgkH child a ->memory mid a=memory en a) ->Yj u=Yj(YfO mid parent previous) -> (exists ws item,Yaz x ws item/\Yaz mid ws item) ->YF u parent ->YcF u parent previous -> ~YgLN u parent msg/\Yfz7 u.
Proof.
intros(Chain&_&_&Child&Base&R&Gap& (Floor&Roof&_) &Top&_)Clear(Keep&_)Deposit Frame(ws&item&Old&New)Active(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_).
enough(Safe:(YgLN u parent msg \/ ~Yfz7 u) ->False).
{ split;[intro O;apply Safe;now left|apply NNPP;intro N;apply Safe;now right]. }
intros Bad;refine(Clear rec parent _ _).
{ exists child,rec,((parent,previous)::rest);split;[exact Chain|now left]. }
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yl u p i=Yl x p i).
{ intros p i H Bound;unfold Yl;rewrite(f_equal(@memory _ _)Frame:memory u=memory mid).
assert(BoundA:w2n previous<=w2n(p+n2w i)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Deposit by(first[apply YMZ;[exact Child|right;lia]|lia]).
apply Keep;change(w2n Yy)with scratchStart;lia. }
assert(Slot:Yl x parent 88=panSem.Word l)by(rewrite<-High by lia;exact L).
destruct Bad as[(w&q&b&len&c&j&Live&Alloc&Rest)|Tiny].
- left;pose proof(YgLM mid mid u parent previous ws item w q eq_refl Frame New Live)as Eq;subst q.
exists ws,item,b,len,c,j;split;[exact Old|split;[|exact Rest]].
destruct Alloc as[T|(l' &z&P&Data&Cap&Small&Heap& ->)].
+left;refine(YCc x u parent tab b len(eq_trans(eq_sym(High parent 136 ltac:(lia)ltac:(lia)))Tab)_ _ T).
*apply(High parent 136);lia.
*intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
+rewrite L in P;injection P as<-.
right;exists l,z;rewrite<-High by lia;rewrite<-High by lia;rewrite<-High by lia;auto 8.
- right;exists l;split;[exact Slot|].
rewrite<-High by lia;apply NNPP;intro Wide;apply Tiny.
intros e Ev g d P Data;unfold YF in Active,Ev;rewrite Active in Ev;injection Ev as<-.
rewrite L in P;injection P as<-;exact Wide.
Qed.
Definition YhHm(head x:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent prev:Prop:=let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in G x/\Yex x parent prev bs pl rows n bo arr tx log builder msg fence first/\ Yl3 x parent prev/\Ycx x bs tx msg fence first[(parent,prev)] /\ YcF x parent prev/\YJ8 x parent bs pl rows n bo arr tx log builder msg fence first/\ Yvl x parent fence/\Ykq x bs tx msg fence first parent/\ ~YgLN x parent msg/\Yfz7 x.
Lemma YhHn(start before s mid x:S)head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->YkR before s ->Yx0 before msg -> (exists ws item,Yaz before ws item/\Yaz s ws item) -> (exists ws item,Yaz s ws item/\Yaz mid ws item) ->mapped s ->mapped mid ->G mid ->YCH mid child rec bs tx msg ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest -> (forall a,w2n rec<=w2n a ->YgkH child a ->memory mid a=memory s a) ->YFO s mid bs tx msg fence first -> (forall low,YaK low(globals s) ->YaK low(globals mid)) ->Yj x=Yj(YfO mid parent prev) ->YJv s x parent prev bs tx msg fence first ->YhHm head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent prev.
Proof.
intros G builder Bx Prot Safe(ws&item&Old&New) (w&q&Now&Post)M Mid Gm(St&Bm&Links&Reads)Parked Return High LowCells Grow X Ix0.
destruct(live_cache_unique s ws item w q New Now)as(-> & ->).
pose proof Return as Target.
pose proof(Ygvf start before s s child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Bx(proj1 Return)Prot eq_refl(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Return)))))))))as Bank.
assert(Domain:memaddrs mid=memaddrs s)by now rewrite(proj2 M),(proj2 Mid).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YMZ child a Fc(or_intror L)))).
pose proof(Yqg mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg5r mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YWm mid parent).
{ apply(Ydev s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YR2 mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yex x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:Yl3 x parent prev).
{ apply(YAq s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::Yjb) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply Yv2;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
assert(GrowX:forall low,YaK low(globals s) ->YaK low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(Ygpi s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&warm&_&_&Lim&_&_&FM&MF&FH&_).
change(w2n h<=scratchStart)in Lim.
destruct(Yfz3 x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
refine(conj Gx(conj Ix(conj Rx(conj Cx(conj Px(conj Own(conj Fl(conj Lx _)))))))).
exact(YhHl before s mid x child rec parent prev message rest msg Target Safe Prot High X(ex_intro _ ws(ex_intro _ item(conj Old Post))) (proj1 Ix0)Px).
Qed.
End Qbxo.
Module Qbxp.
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
Import QYz Qbc7 Qbxo QbxT QbxQ QbxO Qbxm QbxS Qbxe QbxR Q9e Qbis QbOU Q97 Qas QZ QBm QU QC5 QXw Qmo Qaa Qao QaG QqO QQ Qcn QN Q8T Qbc6 Qae QeC QX4 QzT QfC Qbxa QbxZ Qbj0 Qbbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhHo(s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJR,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->return_view t ev rec ->YhH9 s t ev.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow(v&l&Pz&Slot&Place&Post).
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgY9 s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yl x ev i=Yl s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yo in Eq by lia;lia. }
pose proof(YAq s x ev rec Slots Bank)as Bk.
assert(Sx:Ya7 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(PlaceT:YDQ t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->Yl v ev i=Yl t ev i).
{ intros i I;unfold Yl;apply Post;unfold YhH0;right.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-!K by auto;apply Place. }
assert(High:forall a,YhHB ev rec l a ->memory t a=memory s a).
{ intros a Small;rewrite(f_equal(@memory _ _)End:memory t=memory z).
transitivity(memory x a).
- refine(YhHV x z[Var Local(strlit "av")]ev rec l r Mx Fr Sx Gap Bk _ Push Flow a Small).
unfold YDQ in*;unfold Yl in*;rewrite<-(f_equal(@memory _ _)End:memory t=memory z);exact PlaceT.
- apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;unfold YhHB in Small;rewrite Yo in Eq by lia;lia. }
exact(YhHC s t v ev rec l Fr Pz Slot(fun a Q=>Post a(or_introl Q))High).
Qed.
Theorem YhHp(head u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop hp:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yl3 u parent previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycx u bs tx msg fence first[(parent,previous)] ->YcF u parent previous ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->evaluate(YAx,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->Yn u hp ->YhHM u v parent hp bs tx msg fence first.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok ViewEnd Hhp.
pose proof(Y9B u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqv Ydm YJR _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yfz0 head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:Yl3 c parent previous).
{ apply(YAq u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YBp;cbn in Hit|- *;tauto. }
pose proof(YI _ _ _ _ Succ Mu)as Mc.
destruct(proj1(proj1(proj2 Iu)))as(h&_&_&_&Ptr&Al&Max&_).
unfold Yn in Hhp,Ptr;rewrite Hhp in Ptr;injection Ptr as<-.
intros b len Alloc.
destruct(creation_result c v parent previous o bs tx msg fence first Mc Fr(proj1 Ic)Low Gap Bc(YgWU bs pl rows n bo arr tx log builder msg fence first c(proj1(proj1(proj2 Ic))))Tail Ok)as(((_&_&_&Pass&_) &_) &_).
refine(YhHO u c v parent hp bs tx msg fence first _ Pass b len _).
- apply YhHN.
+exact(YhHi u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch Hhp Max Al Pu Succ).
+exact(YhHL u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu Succ).
- exact(proj1(YhHo c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok ViewEnd)b len Alloc).
Qed.
End Qbxp.
Module Qbxq.
Import QcY Qd1.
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
Import QtN Qbj2 Qbgi QnK QbsY Qbsc QzT Qbgc QbQu QdA Q63 QJD Qbgb Q9e Qbis QXd Qb2 Qas QZ QT Qcu Qan Qaa QaG QqO QaE QQ QLb QP8 Qa9 Qai QJ Qab QaS QsB QaQ QN Qds QG Qa3 Qd3 QbxR Qbxc Qbxn QbxN Qae Qao QsL Qad Qbxp Qbxa Qb3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhHq input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YcC bs tx msg fence first s child ->Yl s child 112=panSem.Word message ->Yvi s child rec ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest ->YRZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->Yl3 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->return_view z parent prev ->forall hp,Yn s hp ->w2n hp<=w2n Yy ->YhHM s z parent hp bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow.
destruct(Yh7Y input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)as(mid&u&last&ChildPay&_&LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YMZ child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yqg mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg5r mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YWm mid parent).
{ apply(Ydev s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YR2 mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Zero. }
intros LastView hp Hp Cap0.
assert(Vlast:return_view last parent prev).
{ refine(YhH7 last z parent prev _ LastView).
intros;rewrite(f_equal memory End:memory last=memory z);reflexivity. }
intros base0 length0 Alloc0.
refine(YhHO s last z parent hp bs tx msg fence first _(Ya4 last z _ _ _ _ _(eq_sym End))base0 length0(YhHj z last parent base0 length0(f_equal memory End)Alloc0)).
refine(YhHS s u last s result parent prev child ew hp bs tx msg fence first Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch Vlast _).
intros p0 x y o Eq Name Which Seen Arm Ok V.
destruct Which as[(Ne&_)|(_& ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yex x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:Yl3 x parent prev).
{ apply(YAq s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::Yjb) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply Yv2;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(Ygjz s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaK low(globals s) ->YaK low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(Ygpi s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&FM&_).
destruct(Yfz3 x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
destruct(GrowX(w2n hp)(ex_intro _ hp(conj Hp(conj(N.le_refl _)Cap0))))as(h0&Ptr&Bound&_).
intros b len Alloc.
destruct(YhHp head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h0 Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok V Ptr b len Alloc)as[Old|(New&Safe)];[left|right;split;[lia|exact Safe]].
refine(proj1(YhGz s x parent prev Fr Px _)b len Old).
intros a W;rewrite MemX;apply Hi;unfold YQU in W;lia.
Qed.
End Qbxq.
Module Qbxr.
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
Import QbsI Q9e Qbis Qas Qb0 QZ QT QBm QVc QU QC5 Qaa Qao QaG QbE QqO Qos QQ QuO Qaz QN Qap Qa3 QPy QUX QR7 Qbxm QbxR QbxN QbxT QfC QbxS.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Theorem YhHr(s u t pre:state 64 HostMemory.HostMemory)child parent previous r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in Yfk bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->mapped u ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->Yl3 u parent previous ->Yl u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Ykj,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->w2n child+280<=w2n parent ->YcF pre parent previous -> (forall a,YQU parent previous a ->memory u a=memory pre a) ->return_view t parent previous ->YhH9 pre t parent.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow Above Full Prev EndView.
assert(Valid:Yzp u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Yqv Yiw _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaB YE Yiw u)as(k&W).
destruct(Yf6M s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqv YWO _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqv Yqz _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydf1 a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf64 a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yl c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yl c parent i=Yl u parent i).
{ intros i I;unfold Yl;rewrite(YNF a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Word:forall q,scratchStart<=w2n q ->YB9 parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(YNF a c parent None(proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bc:Yl3 c parent previous).
{ apply(YAq u c parent previous);[|exact Bank].
intros i J;unfold Yl;apply Word.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
pose proof(YhHh c t YBc parent previous r bs pl rows n bo arr tx log buf msg fence first(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC End Flow EndView)as(Alloc&Cells).
assert(H:forall p,YQU parent previous p ->memory c p=memory pre p).
{ intros p Band;rewrite Word,Prev by(unfold YQU in Band|-*;try lia;try exact Band;intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
pose proof Full as(_&_&_&_&_&_&_&_&_&_& (l&_&_&_&Slot&_) &_).
destruct(YhHC pre c pre parent previous l Fr Full Slot(fun p Band=>eq_sym(H p Band))ltac:(intros p Band;apply H;unfold YhHB in Band;unfold YQU;lia))as(A0&C0).
split;[intros base0 len I;exact(A0 base0 len(Alloc base0 len I))|].
intros v d cap T1 T2 T3;destruct(Cells v d cap T1 T2 T3)as(E1&E2&E3);exact(C0 v d cap E1 E2 E3).
Qed.
End Qbxr.
Module Qbxs.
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
Import Qbiv Qbgi QbsL QbsS Qbgc QbQu Q63 Qui Qbgb Q9e Qbis QXd Qas QZ Qaa QaG QbE QqO Qos QQ QLb QP8 Qcn Qab QaQ QN Qa3 QdS QbxQ QbxR Qbxc Qbxn QbxN Qae Qao QsL Qad Qbxr Qbxa Qb3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhHs(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest:mapped s ->Yl3 s parent prev ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Yh7J head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result -> ~YRZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->return_view z parent prev ->forall hp,Yn s hp ->w2n hp<=w2n Yy ->YhHM s z parent hp bs tx msg fence first.
Proof.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&_&Pk&_) (_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(ChildPay&Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
pose proof(Ygka s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YMZ child a Fc(or_intror L)))).
assert(St:Ya7 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygkc s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YAX s en mid bs tx msg(Yz1 s en bs tx msg Frame)Replay(YRR s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:Yfk bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqg mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg5r mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Ygkd s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Ygkd s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YI _ _ _ _ Pre ltac:(change(mapped(Yj en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YWm mid parent).
{ apply(Ydev s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YR2 mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160<>panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Flag. }
intros LastView hp Hp Cap0.
assert(Vlast:return_view last parent prev).
{ refine(YhH7 last z parent prev _ LastView).
intros;rewrite(f_equal memory End:memory last=memory z);reflexivity. }
intros base0 length0 Alloc0.
refine(YhHO s last z parent hp bs tx msg fence first _(Ya4 last z _ _ _ _ _(eq_sym End))base0 length0(YhHj z last parent base0 length0(f_equal memory End)Alloc0)).
refine(YhHS s u last s result parent prev child ew hp bs tx msg fence first Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch Vlast _).
intros p0 x y o Eq Name Which Seen Arm Ok V.
destruct Which as[(_& ->)|(Ze&_)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yex x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yae x parent).
{ apply(Yjs mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:Yl3 x parent prev).
{ apply(YAq s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yl x parent 216=panSem.Word(n2w 0)).
{ unfold Yl;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
assert(H:forall a,YQU parent prev a ->memory x a=memory s a).
{ intros a Band;rewrite MemX;apply Hi;unfold YQU in Band;lia. }
intros b len Alloc;left.
exact(proj1(YhHr mid x y s child parent prev o bs pl rows n bo arr tx log buf msg fence first Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Above Pk H V)b len Alloc).
Qed.
End Qbxs.
Module Qbxt.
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
Import QbxN QbxO Qyh Qaa Qao Qb9 QbA QaG QQ QJ QN QSd Qcs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Example release_writes_checked:Yqo YjE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhHt {F}(x s t:state 64 F) (ev rec:word 64)r:mapped x ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->YxU x scratchStart(w2n rec) ->evaluate(Ytj,x)=(None,s) ->evaluate(YjE,s)=(r,t) ->forall p,YhH0 ev rec p ->memory t p=memory x p.
Proof.
intros Mx Fe Ev Gap Range Copy Run.
pose proof(YI _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yde9 x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yft YjE s a).
{ destruct Yaxd as(Calls&Glob&Body).
apply(YCY _ _ _ _ _ _(proj1 M)Ev(Yz6 _ _ Glob)(Yxj _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhE YjE s a(proj1 M)Safe(YjE,s)(reached_root _ _)release_writes_checked r t Run). }
intros p H;unfold YhH0,YQU in H;rewrite HK by lia;apply K;right;lia.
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
Import QbxT QbxQ QbxN Qbxt QbxS QbxR QBm Qag QU Qck Qcu QsL Qyh Qmo Qao QaG QK6 QQ QzF QuO QJ QN QBx QSd QcG Qbxa Qb3 Qbxb.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhHu(en s last origin:S)result parent prev kind hp bs tx msg fence first:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached Qcu.finish_body en Yeo s ->YH parent ->w2n prev+104<=w2n parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yeo,s)=(Some result,last) ->return_view last parent prev -> (forall p v,(p=Ykj \/p=YlU) ->evaluate(p,s)=(None,v) ->YxU v scratchStart(w2n prev)) -> (forall p v o,(p=Ykj \/p=YlU) ->evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent prev ->YhHM origin v parent hp bs tx msg fence first) ->YhHM origin last parent hp bs tx msg fence first.
Proof.
intros M A Cur K NC At Fr Gap Result Dispatch View Range Account.
assert(Split:exists t r,evaluate(YjG,s)=(r,t) /\ ((r=None/\evaluate(YjE,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq YjG YjE,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YjG,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Yno YjE ltac:(unfold Ynb;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold YjG in Run;apply(YaxU _ _ _ _ _ _ G)in Run.
pose proof(YbO3 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists p,(p=Ykj \/p=YlU) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Ykj;now split;[left|].
- exists YlU;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Arm).
exact(Account p u _ Which Arm Flow View).
- destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(Yno Ytj ltac:(unfold Ynb;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_&Release&rv& ->)|(E&_)];[|discriminate E].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
pose proof(YhHt u t last parent prev _(YI _ _ _ _ Pick M)Fr Ev Gap(Range p u Which Arm)Run Release)as Keep.
pose proof(Account p u None Which Arm(or_introl eq_refl) (YhH7 u last parent prev Keep View))as O.
destruct View as(z&l&Pz&Slot&Place&Post).
assert(B:YhH9 u last parent).
{ refine(YhHC u last z parent prev l Fr Pz Slot(fun a W=>Post a(or_introl W))_).
intros a W;apply Keep;left;unfold YhHB in W;unfold YQU;lia. }
intros b len Alloc.
refine(YhHO origin u last parent hp bs tx msg fence first O _ b len(proj1 B b len Alloc)).
refine(Yfc u t last _ _ _ _ _ _(YhHR _ _ _ _ _ t last parent _(YI _ _ _ _ Prefix M)Fr Ev Release)).
refine(YhHQ _ _ _ _ _ u t parent prev Gap Fr(YI _ _ _ _ Pick M)_(Range p u Which Arm)Run).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qbxu.
Module Qbxv.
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
Import Qbm5 QbxA Qbxu Qbxn QbxQ QzT QbRb Qui QbxR QXd Qcu QaE QQ QbRf QN Qae Qbxa Qb3.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YhHv(start head x en z:S)child rec parent prev kind message rest result cell dir floor packet stop hp:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBM bs pl rows n bo arr tx log buf address msg fence first lo start x ->YsA x en child rec parent prev kind message rest ->YkR x en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped en ->G en ->Yg8O bs pl rows n bo arr tx log buf msg fence first en ->kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->return_view z parent prev ->Yn en hp ->YhHM en z parent hp bs tx msg fence first.
Proof.
intros G Bx(Chain&Link&NZ&Child&Low&Gap&Ahead&Fr&Room&Act&Cur&LinkEn)H Before After M Ge Entry Other Pl Bo Run Flow View Hp.
assert(Ok:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8Z en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)as(u&last&Site&Ev&Rc&Ch&K&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Vlast:return_view last parent prev).
{ refine(YhH7 last z parent prev _ View).
intros;rewrite(f_equal memory End:memory last=memory z);reflexivity. }
assert(Orig:YhHM en last parent hp bs tx msg fence first).
{ refine(YhHu en u last en result parent prev kind hp bs tx msg fence first Mu Ev Rc K Other Site Fr Room Flow Dispatch Vlast _ _).
- intros p v Which Arm.
exact(YhGX head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm ViewArm.
exact(YhHk bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop hp Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm ViewArm Hp). }
intros b len Alloc;refine(YhHO en last z parent hp bs tx msg fence first Orig(Ya4 last z _ _ _ _ _(eq_sym End))b len _);exact(YhHj z last parent b len(f_equal memory End)Alloc).
Qed.
End Return.
End Qbxv.
Module Qbxw.
Import QcY Qd1.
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
Import QbsG QbsS QLN Qbgi QnK QzT Qbgc QdA Qui Q9e QXd QcI QZ QT Qcu Qan Qaa QaG QaE QQ Qa9 Qai QJ QN QG Qd3 Qad Qbxq Qbxs Qbxv Qbm5 QbRb QbxR Qae Qbxa Qb3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhHw input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YbZ start before ->YkR before s ->YfW before s tx msg ->Ycb before s bs tx msg fence first ->YcC bs tx msg fence first before child ->Yl before child 112=panSem.Word message ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest ->YRZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->Yl3 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->return_view z parent prev ->forall hp,Yn s hp ->w2n hp<=w2n Yy ->YhHM s z parent hp bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow LastView hp Hp Cap.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YF in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yl s child i=Yl before child i).
{ intros i Small;unfold Yl;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia. }
assert(LocS:YcC bs tx msg fence first s child).
{ refine(YghT bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
refine(YhHq input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow LastView hp Hp Cap).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
Theorem YhHx input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YbZ start before ->YkR before s ->YfW before s tx msg ->Ycb before s bs tx msg fence first -> (kind=n2w 2 ->YcC bs tx msg fence first before child/\Yl before child 112=panSem.Word message) ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev kind message rest ->mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->evaluate(finish_body,s)=(Some result,z) ->Yl3 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->return_view z parent prev ->forall hp,Yn s hp ->w2n hp<=w2n Yy ->YhHM s z parent hp bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow Boundary View hp Hp Cap.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ refine(YhHv bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head before s z child rec parent prev kind message rest result cell dir floor packet stop hp Boundary Return Protection Before After M Gs _ Other Pl Bo Run Flow View Hp).
destruct Parked as(J&e&r&p&pr&tag&m&Stack&Link&Fields).
pose proof Return as(_&_&_&_&_&_&_&_&_&A&R&EnLink).
pose proof Stack as(Ev&Cur&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite R in Cur;injection Cur as<-.
pose proof Link as(_&_&P16&_);rewrite(proj1(proj2(proj2 EnLink)))in P16;injection P16 as<-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))]. }
destruct(classic(YRZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target&Msg).
exact(YhHw input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Target Msg Parked Return Normal Room Pl Bo Flow View hp Hp Cap).
- pose proof Return as(Chain&_&_&_&Lo&_).
destruct(Yh6s start before s child rec _ Bank Chain Lo Protection)as(Cs&Geo).
refine(YhHs before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest M Room Parked Return Flow _ Fail View hp Hp Cap).
exact(Yh7K head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End Qbxw.
Module Qbxx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbYk QbxQ Qui QXd Qbd Q4y QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma YhHy(start x en z:S)child rec parent prev kind message rest bs tx msg fence first hp:Ywj start x bs tx msg fence first ->YsA x en child rec parent prev kind message rest ->YkR x en ->Yn x hp ->w2n hp<=w2n Yy -> (forall h,Yn en h ->YhH4 en z parent h) ->YhH4 x z parent hp.
Proof.
intros((_&X) &_) (Chain&_&_&_&_&_&_&Fr&_) (High&_&_&Floor)H Bound Origin.
destruct(X child rec _ Chain)as((l&_& (_&Tail&_) &_) &_).
destruct(Floor(w2n hp) (ex_intro _ hp(conj H(conj(N.le_refl _)Bound))))as(h&Ptr&Le&_).
intros b len Alloc;destruct(Origin h Ptr b len Alloc)as[Old|New];[left|right;lia].
refine(YgRH x en parent prev Fr(Tail parent prev(or_introl eq_refl))_ b len Old).
intros p _ W;exact(High p W).
Qed.
End Qbxx.
Module Qbxy.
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
Import Qbs1 QbY1 QnK QzT Qui Qbgb QXd QcI Qgj Qcu QlE Qcp FrameIterationWork Qa4 QaE QaR QQ Qbz QJ Qab QN.
Import QfK Qbm5 QbxR QbxQ QbsC Qbvp Qbfu Q4y Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhHz(x y:S)hp j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbZ start x ->Ywj start x bs tx msg fence first ->YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start y ->Ye2 bs tx msg fence first x ->Ysx x ->Yn x hp ->Yh6f head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->YbH(dec_clock x)y j -> (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlL=Some(ValWord(n2w 0)) ->reached Ybo mid Ygg ep ->Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en ->mapped en ->G en ->YkR x en ->YsA x en child rec p r kind m tail ->evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->return_view z p r ->YhH4 x z p hp) ->Ysx y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Old Heap Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yj mid=Yj x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Eq).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YpB x mid en(Ynr x mid Eq) (YpB mid ep en Prot(Ynr ep en Same)))as Protection.
destruct(Y0H start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yj y=Yj fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(YxM,h)=(None,u) /\Yj y=Yj u) ->Ysx y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
assert(View:return_view z p r).
{ refine(YhH8 start y z bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Next _ p r(proj1 Exit) (proj1(proj2 Exit))).
destruct Suffix as[EndZ|(h&u&H&Catch&U)];[now left|right].
exists h,u;refine(conj _(conj H(conj Catch U))).
change(mapped(Yj h));rewrite H;exact(YI _ _ _ _ Call Me). }
exact(YhH6 start x en z y child rec p r tail bs tx msg fence first hp Full(proj1(proj1 Next)) (proj1 Parent)Protection Read Old Heap Small(YI _ _ _ _ Call Me)Suffix Exit(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow View)). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qbxy.
Module Qbxz.
Import QcY Qd1.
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
Import QLN Qbm5 QbsC Qbbo Qbju Qbsg QnK QzT Qbfu Qui QT Qan FrameIterationWork QaE QQ Qa9 Qac Qai QJ QY QN QG Qd3.
Import Qbsh Qbxw Qbxx Qbxy Qbvp Qcp Qa4 QaR Qae Qbxa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhI0 input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->Ye2 bs tx msg fence first pre ->w2n msg+176<=scratchStart ->Ysx pre ->YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start post ->evaluate(YR,dec_clock pre)=(None,post) ->Yan Yar post=true ->YbH(dec_clock pre)post j ->Ysx post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Old Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh7d input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
destruct(proj1(proj1(proj1 Joint)))as(hp&o&f&w&Ptr&_&Cap&_).
refine(YhHz start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post hp j Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Next Ready Old Ptr Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow View.
refine(YhHy start pre en z child rec parent prev kind message rest bs tx msg fence first hp(proj1 Sep)Return Protection Ptr Cap _).
intros h H.
destruct(Yh7c bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop child rec parent prev kind message rest Mp(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(Ygqw bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site) (YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(Yho pre mid en tx msg(YgV pre mid tx msg X) (Yho mid ep en tx msg Restore(YgV ep en tx msg Same)))as Calls.
apply(YhHP en z parent h bs tx msg fence first).
refine(YhHx input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind D Map Base Sys(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary View h H _).
2:{ destruct(proj1(proj1(proj1(proj1 Entry))))as(h0&_&_&_&H0&_&Limit&_);unfold Yn in H,H0;rewrite H in H0;injection H0 as<-;exact Limit. }
intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgX1 pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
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
Import asm.
Import Ast.
Import lemmas.
Import Qho QaD QaHE QAF QaXM Qb8 Qdb Qcb QbY QZ QT Qag QU QaNG QaV9 QaVG Qbx Qaw Qan Qaa Qah QafP QaJ Qa7 Qb1u QaVF QaUj Qb1o QaX7 Qbg Qbp QaHb QaHe QaUo Qd1 QaUt Qcr QaX QbH Qke QaUl QaUk QQ Qac Qai Qef Qb68 QaZ Qaf QaZ6 QaHg QJ QaS QaYp Qks QN QaW7 QaVH QaYq QaW8 QaVo QaVp QaW9 Qgu QG Qae QaHx Qh9 QaA Q8E Qar Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Definition Y3M {F}(start:state 64 F)(si:word 64):=exists d hp,reached QG.entry_call start Yga d/\Yn d hp/\w2n hp<=w2n si.
Local Lemma setup_key_workspace input ctxt s0 k d c p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yga d ->evaluate(Yga,d)=(None,c) ->reached YnX c p u ->Yea p=true ->exists si pl fin key b,Y3M start si/\reached attempt_body b p u/\mapped b/\YaK(w2n fin)(globals b) /\ Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\ FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YcwH(memory b)pl/\Yci2 b pl fin/\YZ b/\Yb6 b Yc1 Yc0 YG/\ (exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\ (exists n m,Yl b si 48=Word(n2w n) /\n<1073741824/\Yl b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YciL input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(Ycgm input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yn in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaK(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(YciS c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yai _ _ Post YnX c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(Ycgp h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(Ycgn _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3n input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaK(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(Ycgr h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yac _ _ _ D).
destruct(Ych5 start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc3Z input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yo in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAI si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YyI _ _ _ _ Hash));exact Sih).
pose proof(YI _ _ _ _ Hash Mh)as Mt.
destruct(Ycii _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split.
{ exists d,base;split;[exact At|split;[exact Hp|lia]]. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(Ycgr h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(YcwJ input ctxt s0 k d c base D At Dec Hp)as Slice;apply(YcwK(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yo by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(Yci3 c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold YZ,YaI in*;rewrite Gb;exact AtArena|split;[unfold Yb6 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcFN start d Yga M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(Yga,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yai _ _(proj1 mpt_scratch_checks)YnX c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+destruct(YchI input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(YchI input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yl in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yo;pose proof(w2n_lt fin);lia);auto.
Qed.
Local Lemma initialized_setup_key_workspace input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH u ->exists si pl(fin bs:word 64),Y3M start si/\Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\ w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n fin/\YaK(w2n fin)(globals u) /\YcwH(memory u)pl/\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yea YeH=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(YciR HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(setup_key_workspace input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(Yckn b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:YrB v(w2n fin)Yc1 Yc0 out)by(unfold YrB;change(YrB b(w2n fin)Yc1 Yc0 out);unfold YrB;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Yckp v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(YclR h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yl db si 48=Word(n2w n))by(unfold Yl;rewrite Slots;[exact N0| |];rewrite Yo by lia;lia).
assert(Cdb:Yl db si 64=Word(n2w m))by(unfold Yl;rewrite Slots;[exact M0| |];rewrite Yo by lia;lia).
destruct(YclS db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(YcwN z u _ Mz Fz Rz)as(bs&Bstate&Bfloor).
destruct(YclT z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(YclU last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(YcwK(memory b)(memory u)pl Slice);intros off[->| ->];apply Keep;rewrite Yo by lia;lia.
Qed.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import extra.
Import SourceSemantics.
Local Lemma prior_input_slot {F} (start:state 64 F)ds mark base goal t si:unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=Yi ->reached QG.entry_call start goal t ->Ya t(strlit "si")si ->exists b,reached QG.entry_call start base b/\Ya b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(YeW _ _ _ _ _ _ U C Hit)as(b&R&Steps).
exists b;split;[exact R|];unfold Ya in Si|-*;rewrite<- (Ym5 _ _ _ _ _ _ _ U Frame(YJ _ _ C _ _ R)Steps);exact Si.
Qed.
Theorem YhI1 input ctxt s0 k s si:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yny s ->Ya s(strlit "si")si ->Y3M start si.
Proof.
intros D start R S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1(proj2 count_validation_path))eq_refl C R S)as(v&V&Sv).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1 allocated_hash_route)eq_refl C V Sv)as(a&A&Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h&H&Sh).
destruct(YeW _ _ _ _ _ _(proj1 header_scan_checked)C H)as(st&Reach&Route).
destruct(YcoO input ctxt s0 k st D Reach)as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YJ _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&_&_&_&_&Loc).
destruct(initialized_setup_key_workspace input ctxt s0 k st D Reach)as(ptr&pl&last&bs&Digit&Ptr&Rest).
unfold Ya in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as<-;exact Digit.
Qed.
Local Lemma execute_si_key_order input ctxt s0 k t si:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yzy t ->Ya t(strlit "si")si ->Y3M start si.
Proof.
intros D start Root S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_&U&Ch&SlotCheck).
destruct(YeW _ _ _ _ _ _ U C Root)as(s&Site&Path).
assert(MsCode:code s=Yi)by exact(YJ _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y49)YoD s Yzy t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(YavI,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y49(YkZ "execute_block")YavH Yzy)by(exact(proj2(proj2 U))).
rewrite(Ym5 _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode)Rest0),(YavF _ _ _ _ _ Alloc);reflexivity. }
unfold Ya in S;rewrite SiT in S.
destruct(YeW _ _ _ _ _ _(proj1 count_validation_path)C Site)as(v&At&q&endp& [= <-] &Edge&_& <-).
assert(Normal:evaluate(YIV,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(YbM _ _ _ _ _ Normal Logic.I)as(_&_&_&_&_&mid&_&_&_&_& ->).
exact(YhI1 input ctxt s0 k v si D At S).
Qed.
Theorem YhI2 input ctxt s0 k lower out pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->lower<=clock out ->Ya out(strlit "pl")pl ->w2n YG<=w2n pl/\Y3M start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeW _ _ _ _ _ _(proj1 count_read_path) (proj1 M)Root)as(en&Entry&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
assert(Path:reached Yi8 en Yas v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(Yehn input ctxt s0 k en lower D U P ltac:(pose proof(Yay _ _ _ _ Path);lia)Entry)as(si&p&bs&_&_&Si&Sponge&Gap&Obj&_).
destruct(ProofBatch0075.Qb1u.timed_execute_caller start en M Entry)as(c&Call&Time&G&Mem&Slots&Same).
destruct(YeW _ _ _ _ start c(proj1 execute_from_setup)(proj1 M)Call)as(z&Z&q&endp& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:Ya c(strlit "si")si)by(unfold Ya in Si|-*;rewrite<-Same;exact Si).
pose proof(execute_si_key_order input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yg4 _ _ _ V)as(w& ->);destruct(YMK en(strlit "si")0 w V)as(ptr&B&W);unfold Ya in B;rewrite Si in B;injection B as<-;unfold Yl in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
unfold Ya in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as<-.
split;[lia|].
destruct Digit as(d&hp&AtD&Hp&Le);exists d,hp;split;[exact AtD|split;[exact Hp|lia]].
Qed.
Local Opaque evaluate Yi guestAst.
Theorem YhI3 input ctxt s0 k b lower pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->w2n YG<=w2n pl/\Y3M start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct beacon_payload_route as(Route&Slot).
destruct(YeW _ _ _ _ start b Route(proj1 M)At)as(out&Visit&Path).
pose proof(YL1 _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(YhI2 input ctxt s0 k lower out pl D U P Visit).
- pose proof(Yay _ _ _ _(YdH _ _ _ _ _ Path));lia.
- unfold Ya in*;rewrite<-Keep;exact Pl.
Qed.
End Qby0.
Module Qby1.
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
Import QbdX Q19 QT Qag QQ0 Qao QQ Qbz Qab QN Qk5 Qb2 QeD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") ||bool_decide(key=strlit "ts")then YeX4 else YhP.
Local Example stable_keys:forallb(fun key=>forallb(Qag.entry_ok key(allowed key))(functions guestAst) &&keeps_key key(allowed key)Ybl)stable=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhI4(s t:S)r:mapped s ->evaluate(Ybl,s)=(r,t) ->forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Run key I.
pose proof(proj1(forallb_forall _ _)stable_keys key I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yap _ _ Closed(Ybl,s)(proj1 M)Checked _ _ Run).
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
Import Ast.
Import SourceSemantics Parameters.
Import QY2 QbWT Qas QT QU QbF9 QaF Qfo QaU QbF6 QQ Qbd Qaz QJ Qab QgH QN Qap QzT Qui Qjl QbHN QbHl.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhI5(s u:S)op bs pl rows n bo arr tx log builder msg fence first:let Q:=YuC bs pl rows n bo arr tx log builder msg fence first in mapped s -> ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) -> (forall h t r,reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->(forall v,r=Some(panSem.Return v) ->Yj u=Yj t) ->Q t) ->Q u.
Proof.
intros Q M K Fetch Call Step.
destruct(YaB YE Yz s)as(j&W).
pose proof(YiG _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(Yg2 s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYD _ s _ z op rv C Cen Hop DL Run)|exact(YfXv _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(Y4x bs pl rows n bo arr tx log builder msg fence first t(set_locals(locals s)z)Fin(Step h t _ At En Hr I(fun _ _=>Fin))).
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYE _ s _ z op exn C Cen Hop DL Run)|exact(YfXw _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
pose proof(Y4x bs pl rows n bo arr tx log builder msg fence first t z Fin(Step h t _ At En Hr eq_refl ltac:(intros;discriminate)))as(Ix&Warm).
pose proof(YI _(YaY s(n2w op))_ _ Run M)as Mz.
split;[|exact(Yfdz s z u exn bs pl rows n bo arr tx log builder msg fence first Mz Warm Handler)].
destruct Warm as(ev&rec&a&b&Fr&Lo&Gap&St&_).
refine(proj1(YfdU s z u exn bs pl rows n bo arr tx log builder msg fence first Mz(conj Ix _)Handler)).
exists ev,rec;auto.
Qed.
End Qby2.
Module Qby3.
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
Import Qbr Qb8T Qpa Qx6 Qag Qav QbGr QaxN Qbp QQ Qaq QJ QaS QaxM Qks QN QG QlJ Qvk Qar.
Open Scope N_scope.
Local Example header_kept:keeps_key header_key(sallow header_key)YFi=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YhI6 {F}(s t u:state 64 F)p:mapped s ->YZ s ->evaluate(YSK,s)=(None,t) ->reached YFi t p u ->YSC p=true ->exists hdr,FLOOKUP(globals u)header_key=Some(ValWord hdr) /\YaK(w2n hdr+96)(globals u).
Proof.
intros M A Run At Mark;destruct(Yfco s t M A Run)as(key&hp&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;split.
- rewrite(proj2(Yai _ _(YHI header_key 96(or_intror(or_intror(or_introl eq_refl))))_ _ _ _ Ct header_kept At));exact K.
- refine(YnQ YFi t(w2n key+96)Ct _ YSC(proj2 input_key_marks)Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaU _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Lemma YhI7 {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YSC Y3T a&&arena_check YAe a)xs=true ->mapped e ->YZ e ->YSC p=true ->reached(YRV xs)e p u ->exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaK(w2n key+96)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(Yf04 YSK YFi e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
exact(YhI6 e t u p M A Run R Mark).
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(Yf04 a(YRV rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
exact(IH mid Rest(YI _ _ _ _ Run M)(Yv0 YAe YJO _ Good e mid None M A Run Logic.I)Mark R).
Qed.
Theorem YhI8 {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YSC p=true ->reached QG.entry_call start p u ->exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaK(w2n key+96)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq YgB(YRV YeJ0))en p u)in Tail.
destruct(Yf04 YgB _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
exact(YhI7 YeJ0 mid u p ltac:(vm_compute;reflexivity)(YI _ _ _ _ Mem M)(Yy6 en mid M Base Mem)Mark Rest).
Qed.
End Qby3.
Module Qby4.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb8T Qt1 Qpa QT Qag QbG6 Qav Qan Qch QbI QkC QbG8 QQ Qfe Qfj QuP QaZ Qaf Qaq QJ QaS QlY QN QlJ Qvk Qgy Qae.
Open Scope N_scope.
Import panLang.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import alignment.
Local Definition before_ripe:=fst(split_sequence 6 YFj).
Local Definition from_ripe:=snd(split_sequence 6 YFj).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "ripemd160_init")|_=>false end.
Local Example late_checks:forallb(YaF YSC YRJ)(functions guestAst)=true/\ init_spine YSC YRJ 6 YFj=true/\ init_spine YSC YRJ 2 from_ripe=true/\ forallb(YaF ripe_mark writer_family)(functions guestAst)=true/\ forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)YYy=true/\ excludes_site YmI YmR after_blake=true/\ check_marks[]after_blake=true/\Yg5 after_blake=true/\ forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 Yqd)) && (snd gc<=?w2n YG))YYy=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Theorem YhI9 {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase -> (forall key span,In(key,span)YYy ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->YSC p=true ->reached Yqd s p u ->exists hp,Yn u hp/\YHZ u(w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed&First&Next&Ripe&Keeps&NoInit&Marks&Pure&Old).
change(reached(Yh guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(Yf04 YgB _ s u p(proj1 M)eq_refl Mark Path)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M)as Ma.
destruct(Yf04 Ynl _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(Yf04 YnR _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YbxI s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(YI _ _ _ _ Sponge Mb))as Cc.
destruct(YbdV _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d&Before&T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(YcRt 6 YFj c d Before)as ToD.
pose proof(YJ _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem&Early&Mk&Wr).
assert(Heap:YaK(w2n YG)(globals d)).
{ refine(YnQ YFj c(w2n YG)Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(YaU _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex. }
destruct Heap as(hd&Ptr&Low&High).
assert(Members:forall key span,In(key,span)YYy ->In(key,span)statT).
{ unfold YYy,statT;cbn[In];tauto. }
assert(Initial:YHZ d(w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K&Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 Yqd),s)=(None,d))by exact(join_none _ _ _ _ _ Mem(join_none _ _ _ _ _ Sha(join_none _ _ _ _ _ Sponge Before))).
rewrite(Yap _ _(YHI _ _(Members _ _ I)) (fst(split_sequence 9 Yqd),s) (proj1 M)K _ _ Run)in G;cbn[snd]in G;rewrite(Zero _ _ I)in G.
injection G as<-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(YbdV _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e&Both&Tail).
change(evaluate(Seq Yfaa(Seq Yfab panLang.Skip),d)=(None,e))in Both.
destruct(Ya2 _ _ _ _ Both)as(mid&R&Rest).
destruct(Ya2 _ _ _ _ Rest)as(last&B&Stop).
rewrite evaluate_eqn in Stop;injection Stop as<-.
destruct(Yfae d mid last hd CodeD Ptr High Initial R B)as(he&Pe& (_&Max) &Rooms).
pose proof(YJ from_ripe d CodeD _ _(YcRt 2 from_ripe d last Both))as Ce.
assert(End:YaK(w2n he)(globals u)).
{ refine(YnQ after_blake last(w2n he)Ce _ YSC(proj2 input_key_marks)Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(YaU _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp&Q&Le&_);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(Yai _ _(YHI _ _(Members _ _ I))after_blake last p u Ce(proj1(forallb_forall _ _)Keeps(key,span)I)Tail))in G.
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
Import Qke QT Qag QbG6 Qaw Qah Qbp QlG QrX QbG8 QQ Qaf QJ QN QG Qvk Qae.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YhIA input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yga u ->exists hp,Yn u hp/\YHZ u(w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in*.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(Yac _ _ _ D).
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)YYy ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold YYy in I;unfold statT;cbn[List.In]in*;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(YbfA key(n2w 0)guestAst _ _ false(fun Bad=>False_rect _(Bool.diff_false_true Bad))D(proj1(proj1(andb_true_iff _ _)Check))). }
destruct(YhI9 entry u Yga M Base Zero eq_refl Tail)as(q&Hq&Room).
exists q;auto.
Qed.
End Qby4.
Module Qby5.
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
Import Qav QaH QG.
Import asm.
Import QbL QhS QaM QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Import asm.
Import QbL QhS QaM QbH Qav Qdy QaX Qbp.
Import QLe Qb8T Qke.
Definition sys_bad:=[strlit "main"].
Definition sys_allowed f:=negb(existsb(fun g=>bool_decide(f=g))sys_bad).
Example sys_closed:forallb(YaF YSC sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Strategy opaque[sys_allowed].
Fixpoint rel_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with|[],panLang.Call(Some(_,Some(_,(_,q))))f _=>YSC p&&sys_allowed f&&excludes_site YSC sys_allowed q|seq_first::r,Seq a b=>negb(YSC p) &&excludes_site YSC sys_allowed b&&rel_check r a|seq_second::r,Seq a b=>negb(YSC p) &&excludes_site YSC sys_allowed a&&rel_check r b|declaration_tail::r,Dec _ _ _ b=>negb(YSC p) &&rel_check r b|binding_tail::r,DecCall _ _ f _ b=>negb(YSC p) &&sys_allowed f&&rel_check r b|_,_=>false end.
Theorem rel_sound {F} ds:forall p(s w:state 64 F)q,rel_check ds p=true ->code s=Yi ->reached p s q w ->YSC q=true ->follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[rel_check]in Chk;try discriminate Chk.
repeat match type of Chk with context[match ?v with _=>_ end]=>is_var v;destruct v;try discriminate Chk end.
repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end.
destruct(Ya5 _ _ _ _ R)as[(-> & ->)|(a&t&Step&More)];[split;reflexivity|exfalso].
pose proof(YfB _ _ _ _ C Step)as Ct.
inversion Step;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(YaU _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence.
+match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaU _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(Ya5 _ _ _ _ R)as[(<- & <-)|(a&t&Step&More)].
{ exfalso;destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];repeat match type of Chk with(_&&_)%bool=true=>apply andb_true_iff in Chk as[Chk _]end;apply negb_true_iff in Chk;congruence. }
pose proof(YfB _ _ _ _ C Step)as Ct.
destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end;inversion Step;subst;try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;pose proof(YaU _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence end);try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaU _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Definition sys_route_edges:=List.app(spine_route(fun p=>match p with Seq a _=>YSC a|_=>false end)(Yh guestFn_main)) [seq_first].
Example sys_route_checked:rel_check sys_route_edges(Yh guestFn_main)=true/\ route_distinct sys_route_edges(Yh guestFn_main)=true/\YSC Yga=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem YhIB {F}(sys w1 w2:state 64 F):code sys=Yi ->reached(Yh guestFn_main)sys Yga w1 ->reached(Yh guestFn_main)sys Yga w2 ->w1=w2.
Proof.
intros C R1 R2;destruct sys_route_checked as(Chk&Dst&Mk).
exact(Yed6 _ _ _ _ _ _ C Dst(rel_sound _ _ _ _ _ Chk C R1 Mk)(rel_sound _ _ _ _ _ Chk C R2 Mk)).
Qed.
Lemma YhIC {F}(s t:state 64 F):code s=Yi ->reached QG.entry_call s Yga t ->reached(Yh guestFn_main)(set_locals FEMPTY(dec_clock s))Yga t.
Proof.
intros M Path;destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite M,entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
exact Tail.
Qed.
End Qby5.
Module Qby6.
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
Import QT Qag QtE QbG6 Qaw Qah QbGr Qa7 Qbp QlG QQ Qaf QJ QN QG Qvk Qae Qeq Qby3 Qby4 Qby0 Qby5 QaVG QaVk Qke.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example input_globals:root_keeps Yga=true/\root_keeps YnX=true/\ keeps_key Yib(sallow Yib)Yga=true/\keeps_key Yib(sallow Yib)YnX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhID input ctxt s0 k st pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH st ->Y3M start pl ->exists digits hdr,FLOOKUP(globals st)(strlit "u256_ws")=Some(ValWord digits) /\w2n digits+640<=w2n pl/\ FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n pl/\YHZ st(w2n pl).
Proof.
intros D start Site(d0&hp&Entry&Ptr&Bound).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac guestAst _ s0 D)as Base.
pose proof(YhIC _ _(proj1 M)Entry)as Main.
destruct(Ya5 _ _ _ _ Site)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Path:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YciR HostMemory _ start _ st _ M Path Tail eq_refl)as(d&c&At&Run&Suffix).
pose proof(YhIC _ _(proj1 M)At)as Main2.
pose proof(YhIB _ _ _(proj1 M:code(set_locals FEMPTY(dec_clock start))=Yi)Main Main2)as ->.
destruct(Yckk start d Yga M Base(YHh _ _ D)eq_refl At)as(dg&_&GD&base&H&DigitBound&_).
destruct(YhI8 start d Yga M Base eq_refl At)as(hdr&GH&base2&H2&Bound2&_).
destruct(YhIA input ctxt s0 k d D At)as(base3&H3&Rooms).
unfold Yn in Ptr,H3;rewrite Ptr in H,H2,H3;injection H as<-;injection H2 as<-;injection H3 as<-.
destruct input_globals as(G1&G2&D1&D2).
pose proof(YJ _ _(proj1 M)_ _ At)as CodeD.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)CodeD)as Cc.
assert(Keep:forall key span,List.In(key,span)statT ->FLOOKUP(globals st)key=FLOOKUP(globals d)key).
{ intros key span Member.
unfold root_keeps in G1,G2;rewrite forallb_forall in G1,G2.
rewrite(proj2(Yai _ _(YHI _ _ Member)_ _ _ _ Cc(G2 _ Member)Suffix)).
exact(Yap _ _(YHI _ _ Member)(Yga,d)CodeD(G1 _ Member)_ _ Run). }
exists dg,hdr;refine(conj _(conj(N.le_trans _ _ _ DigitBound Bound)(conj _(conj(N.le_trans _ _ _ Bound2 Bound)_)))).
- rewrite(proj2(Yai _ _ YeOn _ _ _ _ Cc D2 Suffix)).
rewrite(Yap _ _ YeOn(Yga,d)CodeD D1 _ _ Run);exact GD.
- rewrite(Keep header_key 96 ltac:(right;right;left;reflexivity));exact GH.
- intros key span value I G.
rewrite(Keep key span ltac:(unfold statT;cbn[List.In]in I|-*;tauto))in G.
exact(N.le_trans _ _ _(Rooms key span value I G)Bound).
Qed.
End Qby6.
Module Qby7.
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
Import Qby6 Qby0 QbGF QbGV QbGQ QbBa QT QbGI Qag QtE QbG6 Qan Qao QbA QaW QaG QbGr QMG QbGB Qbg QrX QbGP QbGO QbGq QbGW QbGY QbGi QbGj QbGt QbG5 QbG1 Qf2 QZj QIB Qko QbGJ QbFw Qaf Qaq QJ QbGZ QbGc QL6 QMW QY QN QbGC QG Qvk Qae Qcs Qwc.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma remaining_cases name:List.In name Yfb9 ->name=YfbO \/List.In name YfbT \/name=Y0a \/name=YYT \/name=pR \/name=mR.
Proof.
unfold Yfb9,YfbO,YfbT,Y0a,YYT,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.
  Theorem YhIE input ctxt s0 k f s head child bs hp a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh f)s -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached(Yh f)s(Yh guestFn_frame_start)head ->YF head child ->YH child ->w2n YG<=w2n bs ->Y3M start bs ->Yn head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->YfaA head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Front Name Ptr High Above Bound.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbGB.quiet_after_init as(Closed&Init&Static&Delegate&K).
assert(Bad:Yfu Yea ProofBatch0085.QbGB.Yfai ProofBatch0085.QbGB.Yfaj(Yh f)=false)by(destruct Kind as[->| ->];assumption).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&Q&InitAt&Path).
pose proof(Yc3 Yea _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YhID input ctxt s0 k st bs D InitAt Name)as(ws&hdr&Dig&Fit&Header&Limit&Rooms).
pose proof(YJ _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YHZ head(w2n a)).
{ refine(YfaV _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(Yfcu head hp a(YJ _ _ C _ _ Root) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)High)))_).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:YF entry child)by(unfold YF;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YHZ handler(w2n a))by(unfold YHZ;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply reached_trans;[exact Site|];eapply reached_trans;[exact Reach|].
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(call_child site u _ args _ ls rt Here Dispatch))At). }
assert(Mark:YNT p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeOg input ctxt s0 k p entry D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qf2.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfaI entry actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yh guestFn_frame_start)head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(YeRg input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(YfaW head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YFa entry h x pad)by(unfold YFa;rewrite G;exact RG).
assert(B:Qf2.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfaT entry actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Yft(Qf2.bodyof b2R)handler a).
{ refine(Yfb3 entry actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof b2R,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(YfbA name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yai _ _ YeOn _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,reached(Qf2.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yn z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YfbN YfbR kzg_in entry actual als art child a(proj1 kzg_check)YfbS M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(Yfbl entry name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof name,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Yfbx entry actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeOk input ctxt s0 k p entry D Caller Mark)as(_&Layout).
exact(Yfc9 entry actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YfcR entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfFA input ctxt s0 k p entry D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p entry) (call_child p entry _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yai _ _(YHI _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(Yfcm entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold YlA;lia. }
assert(Full:Yft(Qf2.bodyof name)handler a).
{ refine(Yfb8 entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof name,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End Qby7.
Module Qby8.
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
Import Qbdl Qby7 Qby0 QZ QT Qan Qaa Qfo Qah QbJ QQ Qac QbFw QJ Qbu QY QN QG Qk5 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhIF input ctxt s0 k op h en t ev rec tail root stack ws hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yh(Yax op))h -> (op=244 \/op=250) ->reached(Yh(Yax op))h Ybl en ->Ygci en t ev rec tail root stack ->Y3M(set_clock k s0)ws ->w2n YG<=w2n ws ->Yn en hp ->w2n hp<=scratchStart ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros D Site Op Path(entry&last&child&cr&cm&out&At&Run&Back&Active&Cur&Fr&Lo&Gap&_&_&Ptr&Q&_&_&_&_&_&_&_&_&_&_&Keys&Low)World Front Heap Hi a Above Below.
rewrite(f_equal fst Back:memory t=memory last),<-(Low a ltac:(lia)).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YeV input ctxt s0 k _ _ _(strlit "evm_empty")D Root(or_introl eq_refl))as Empty.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
assert(Hp:Yn entry hp)by(unfold Yn;rewrite Keys;[exact Heap|left;reflexivity]).
pose proof(YhIE input ctxt s0 k(Yax op)h entry child ws hp a D Site Kind Reach Active Fr Front World Hp Hi Above Below)as Keep.
assert(Link:Y8(memory entry)child 112=cm).
{ unfold Y8;unfold Yl in Ptr;rewrite Ptr;reflexivity. }
refine(YfaC entry last child cr out a(path_mapped _ _ _ _ M Root)Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base&Fit&_);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yo in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yo in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qby8.
Module Qby9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QT QiP QkC QQ QJ QN QG.
Open Scope N_scope.
Import Qcn QaG Qao Qab QaH QY QZ Qk2 QmG QQa Qjr Qcl Qbu.
Local Opaque evaluate Yi guestAst.
Import Qnw.
Theorem YhIG input ctxt s0 k head last child rec ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yh guestFn_frame_start)head ->mapped head ->Ya7 head child rec ->YH child ->w2n rec+104<=w2n child ->YiQ head(Y8(memory head)child 112) ->evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->forall off,off=168 \/off=176 ->Yl last child off=Yl head child off.
Proof.
intros D Root M(Ev&Cur&Em&Placed)Fr Gap Quiet Run off Off.
destruct(YfRZ child rec off Fr Gap Off)as(Away&High).
set(a:=(child+n2w off)%w)in*.
refine(proj2(Y2U head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
assert(Active:YF en child)by(change(YF(Yj en)child);now rewrite Frame).
set(msg:=Qbu.Y8(memory head)child 112)in*.
assert(Ptr:Yl en child 112=panSem.Word msg).
{ change(Yl(Yj en)child 112=panSem.Word msg);rewrite Frame;exact(Qcl.Ybt head child 112). }
assert(Q:YiQ en msg)by(change(YiQ(Yj en)msg);now rewrite Frame).
refine(YfX9 input ctxt s0 k en child msg a r t D(reached_trans _ _ _ _ _ _ Root Site)Active Fr _ _ Ptr Q Body Flow).
*exact(N.le_trans _ _ _(proj1 Fr)High).
*right;exists off;auto.
Qed.
End Qby9.
Module QbyA.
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
Import QaC Qjl Qjm Qb0 QZ Ql3 Qcl Qaa QLE Qby9 QbFr QdH Qlb QQ QeY Qac Qbm Qqp Qcn QJ QAs Qbu QY QvW Qbi QadD QN Qau QG Qk5 Qae Qfk QcN Qar Qad.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import lemmas.
Local Opaque evaluate Yi guestAst.
Theorem YhIH input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder msg fence first a b hp top:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybl s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->YjY ev rec tail ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->mapped s ->Ymv s ->Ye0 s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall q,w2n bs<=w2n q ->w2n q+8<=w2n hp ->memory t q=memory s q) ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site Ev Arenas Ar Geo G Run M Q Ix Hp Pt Al Span Bs Ts Keep.
destruct(YdDs input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder msg fence first a b D Site Ev Arenas Ar Geo G Run)as(head&last&out&child&cr&Reach&Fr&Sep&Low&Gap& (St&_& (hx&A&B&_) &_) &Body&End&_&AtStart).
pose proof(path_mapped _ _ _ _ M Reach)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
pose proof(Yfa4 input ctxt s0 k head last child cr out D Root Mh St Fr Gap(AtStart Q)Body)as New.
pose proof(YhIG input ctxt s0 k head last child cr out D Root Mh St Fr Gap(AtStart Q)Body)as Slots.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(YfZB s t bs pl rows n bo arr tx log builder msg fence first hp top Ix Hp Pt Al Span Bs Ts Dom Byte Keep)|].
exists child,cr,a,b;refine(conj Fr(conj Low(conj Gap(conj(YiI last t child cr End New)_)))).
destruct G as(Tables& (floor&Rows) &Links).
pose proof Rows as(A0&B0&_).
assert(Handles:forall i,i=168 \/i=176 ->Yl t child i=Yl s ev i).
{ intros i I;unfold Yl at 1;rewrite(f_equal fst End:memory t=memory last).
fold(Yl last child i);rewrite Slots by exact I;rewrite !Ybt.
destruct I as[->| ->];[now rewrite<-A,<-A0|now rewrite<-B,<-B0]. }
split;[exact(proj1(proj1(YfZB s t bs pl rows n bo arr tx log builder msg fence first hp top Ix Hp Pt Al Span Bs Ts Dom Byte Keep)))|].
assert(Le:w2n hp<=w2n child).
{ destruct Fr as(Lo&_);change(w2n Yy)with scratchStart in Span;lia. }
clear A B.
rename Tables into G,Rows into R,Links into L.
destruct(YFI s bs pl rows n bo arr tx log builder msg fence first ev floor a b G R(proj1 L)(proj2 L))as(h&H&Al0&Lim&R').
assert(h=hp)by(unfold Yn in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(YdBa s bs pl rows n bo arr tx log builder msg fence first ev floor a b G R(proj1 L)(proj2 L))as(A&B).
pose proof G as(h&_&_&_&Ptr&_&_&BT&TF&Fence&Top&First&_).
assert(h=hp)by(change(Yn s h)in Ptr;unfold Yn in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(YkX bs pl rows n bo arr tx log builder fence first)as Prefix.
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(P:forall r,YaS s hp r ->Yav owns r ->YaS t hp r).
{ intros r Row Apart;apply(YeU s t hp r Row Dom Byte);intros base len addr Seg(Start&End0).
pose proof(proj1 Row)as Ready.
pose proof Row as((Base&Width&Wide&Rep) &_).
pose proof(YcI s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound).
pose proof(YerA s hp r bs base len Ready Seg(Apart _ _ base len Prefix Seg)).
apply Keep;lia. }
assert(C:forall i,i=168 \/i=176 ->Y8(memory t)child i=Y8(memory s)ev i)by(intros i I;unfold Y8;f_equal;exact(Handles i I)).
assert(Msg:forall i,i=152 \/i=160 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i I;unfold Y8;f_equal;apply Keep;rewrite Off by lia;lia. }
destruct R' as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
split.
- exists hp;unfold Yfs;rewrite !C by auto.
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj(YdAv s hp a child(proj1 Ra)Le) (YdAv s hp b child(proj1 Rb)Le))))))))).
- unfold Ybh in*;rewrite !C,!Msg by auto;exact L.
Qed.
End QbyA.
Module QbyB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QbwV QbYf Qbbr QbWk Q7I QbcB QPb QYM Qbd3 QXm QbdY QFa QVX Qbmv QI2 QbYd QbYe QSu QN5 QbwZ QDp QbWT QbYr Qas QZ QT QkX Q0w QDd QbW Qao Qb9 QbE QaE Qfs Qbn Qqh QdH Qml QQ QfP QeY Qac Qaq QJ Qab Qaj Qly QN QG QCI Qak QAR QbS4 Qar Qa6.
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
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhII start h pre f0 r ev rec kb: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yh f0)h ->Yj h=Yj s ->evaluate(Ydw(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->YgRv s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Ygc5 bs pl rows n bo arr tx log buf msg fence first h f0 ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in(forall site args x p ls rt v z,YaC x ev rec ->Ye0 x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydw(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGc bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\(Layout x ->Layout z)) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack LayoutS Init Safe Price Layout Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSl x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyt _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzV x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>Layout x/\Links ev x/\Tables x/\Ymq s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Y0u start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ylr s pre bs tx msg fence first ev rec a/\Extra pre) /\Yae pre ev/\YZ pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z -> ((Ylr s z bs tx msg fence first ev rec a/\Extra z) /\Yae z ev/\YZ z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgX YgC _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YhFX start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yrd s x z rec Rx(Y6w start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YY3 start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y6i _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yq4 s x z ev msg Saved(conj Low High))).
- exact(proj2(YGO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ym0 in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeZ f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(Ydw(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YGc bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygc7 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YGu(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\YfX opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgRX opcode h x site args Op Mh Visit Here _).
destruct(wmark(Yhu opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y82 x ev ls Fr(proj2(proj2 I0))).
exact(YgR0 opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6N s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgRd x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ exact(YhFY start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(Yrd s x z rec Rx(YTp x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yq4 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(Ydw(Yh f0))h Yjt en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(Y4q en z val(fun y=>Live ev rec a y/\record_words s y rec/\Layout y)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(Y0u start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yl;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(YgYQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YhFO start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)].
destruct Fresh as(_&_&_&_&Hi).
exact(Yrd s u y rec Ru(YTp u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjt en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yrd s x y rec Rx Kp)(Pass(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yrd s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(YjO start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyt _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC7 s h H));split;auto|].
exact(YP2 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QbyB.
Module QbyC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7I QPb QbdY QbyB QbwW QFa QDp Qas QT QbW Qan Qao QbE Qah QaE Qbn Qml QQ Qa9 Qai QJ Qab Qly QY QN QG Qay Qar.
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
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhIJ input ctxt s0 k sys lower h pre f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->evaluate(Ydw(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\ storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YPT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ygc6 s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
refine(YhII s bs pl rows n bo arr tx log buf address msg fence first lo start h pre f0 r ev rec kb Kind(reached_trans _ _ _ _ _ _ Sys Hit)H Exec Flow Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing _ Seed).
intros site args x p ls rt v z.
exact(YhFP address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Hit U P Time Sponge Order Before KeyGap After Gap).
Qed.
End Loss.
End QbyC.
Module QbyD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QI2 Qas QN QLm QzT Qbmv QsB Qb2 QQ.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.
Import panLang.
Section Transport.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Lemma YhIK(head s t:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->refund_path s t ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->G t.
Proof.
intros G M Gs Path StKey.
assert(Frame:memaddrs t=memaddrs s/\be t=be s/\ forall k,List.In k Yjb ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ clear M Gs StKey.
induction Path as[x y(Gl&D&B&_)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- split;[exact D|split;[exact B|intros;now rewrite Gl]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact D|split;[exact B|]].
intros key I;apply(proj1(proj2(Yub stmt x y ev rec fuel r Check M Fr St Run Flow))).
apply in_or_app;now right.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact D|split;[exact B|]].
intros key I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- destruct IH as(D&T&K);destruct J as(E&V&L).
split;[exact(eq_trans E D)|split;[exact(eq_trans V T)|]].
intros key I;exact(eq_trans(L key I)(K key I)). }
destruct Frame as(D&B&Keys).
exact(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t M D B Keys StKey(Ygx9 s t Path)Gs).
Qed.
End Transport.
End QbyD.
Module QbyE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QI2 Qas QN QLm QzT Qbmv QsB Qui Q7I Qjl Qao QPb Qos.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.
Import panLang.
Section Transport.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Lemma YhIL(s t:S):refund_path s t ->memaddrs t=memaddrs s/\be t=be s/\ forall k,List.In k Yjb ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Path.
induction Path as[x y(Gl&D&B&_)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- split;[exact D|split;[exact B|intros;now rewrite Gl]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact D|split;[exact B|]].
intros key I;apply(proj1(proj2(Yub stmt x y ev rec fuel r Check M Fr St Run Flow))).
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
Lemma YhIM(origin pre:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo ev rec a:YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yfy origin bs pl rows n bo arr tx log buf address msg fence first lo ev rec a pre ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first pre.
Proof.
intros Fr Low Gap(((_& (St&_) &_) & (_&aa&ak&Linked) & (Ix&_) &_) &Buf&_).
split;[exact Ix|split].
- exists ev,rec,aa,ak;exact(conj Fr(conj Low(conj Gap(conj St Linked)))).
- exists ev,rec;exact(conj Fr(conj Gap(conj St Buf))).
Qed.
End QbyE.
Module QbyF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfs Qaa Qao QbW Qkj QZ.
Import Parameters.
Import QbyE QbYc QCi Q62 Q7I QPb QdH Qjl Qbmv Qas Qds.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhIN(s t:S)ev rec i(bs tx msg fence first:word 64):YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec -> (i=168 \/i=176) ->YsR s t ev ->Yl t ev i=Yl s ev i/\YaC t ev rec/\QI2.refund_path s t.
Proof.
intros Fr Gap Live I Tail.
pose proof Fr as(_&Roof&_).
set(a:=(ev+n2w i)%w).
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
assert(Clr:YeR ev rec a).
{ split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[apply Ne;lia|lia]|split;[lia|split;apply Ne;lia]]. }
assert(Cell:cellP s ev rec a(memory s a)).
{ split;[exact Live|split;[|reflexivity]].
pose proof Live as((_&_&_&base&sp&cap&fp&top&B&_&C&_&_&_&Fit&_) &_).
intros b c Hb Hc;rewrite B in Hb;injection Hb as<-;rewrite C in Hc;injection Hc as<-;right;lia. }
destruct(Tail s bs tx msg fence first rec a Fr Gap Clr ltac:(intros j J;apply Ne;unfold Ykh in J;cbn in J;lia) (conj(fun owns R=>ex_intro _ owns(conj R(fun _ _ H=>H)))Cell))as((_&St&_&Same) &Path).
exact(conj Same(conj St Path)).
Qed.
Lemma YhIO(origin pre t:S)bs pl rows n bo arr tx log buf address msg fence first lo ev rec a:YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yfy origin bs pl rows n bo arr tx log buf address msg fence first lo ev rec a pre ->YsR pre t ev ->YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first t.
Proof.
intros Fr Low Gap(((_&St&_) & (_&aa&ak&Linked) &Tables&_) &Buf&_)Tail.
pose proof(YhIN pre t ev rec 168 bs tx msg fence first Fr Gap St(or_introl eq_refl)Tail)as(A&New&Path).
pose proof(proj1(YhIN pre t ev rec 176 bs tx msg fence first Fr Gap St(or_intror eq_refl)Tail))as B.
destruct(YhIL pre t Path)as(D&Byte&K).
pose proof(Ygx9 pre t Path)as Keep.
assert(Keys:forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals pre)k).
{ intros k I;apply K;apply in_or_app;now left. }
split.
- exact(proj1(Yyt bs pl rows n bo arr tx log buf msg fence first pre t Tables Keys D Byte Keep)).
- exists ev,rec,aa,ak;refine(conj Fr(conj Low(conj Gap(conj(proj1 New)_)))).
exact(YzV pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Keys D Byte Keep ltac:(intros i[->| ->];assumption)).
Qed.
End QbyF.
Module QbyG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPc Qbbr Q7I QPb QbyC QFa Qbmv QbYc QbYb QDp QbWT QbYi Qas QT Qe0 QbW Qan Qao QaG QbE QFI QaE QbJ QaU QbDw Qbn Qml QaM QQ QbM Qjy Qa9 Qac Qai Qqp QJ QaV Qab Qaj Qly QY QN QG Qay Qk5 Qar Qa6 QzT QbyD Qui Qjl QbyF.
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
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhIP input ctxt s0 k sys lower h t f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in let Qr:=YuC bs pl rows n bo arr tx log builder msg fence first in(forall pre en mid,evaluate(Ydw(Yh f0),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f0)h Ybl en ->Ymv en ->evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yj t=Yj mid ->Qr mid) ->Qr t.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Qr Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YhIJ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(Ydw(Yh f0),h)=(result,pre) ->YaZ result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->YsR pre t ev ->Qr t).
{ intros pre L Tail;exact(YhIO s pre t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Gap L Tail). }
assert(Args:exists op,(op=244 \/op=250) /\fst(Ylp(Yh f0))=fst(Ylp(Ypv op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target YgC[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Yh f0)))QFI.after_started))by(destruct Kind as[->| ->];reflexivity).
pose proof(YaP _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- destruct(YfR2 op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(Y4x bs pl rows n bo arr tx log builder msg fence first mid t(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeV input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YgQt en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(Reject pre LiveP(YgQz h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit)).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YfR3 op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L);exact(Reject t LiveP(Y0w t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeV input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya8 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Ywc input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP(YgR5 h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End QbyG.
Module QbyH.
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
Import Qbdl QbdX Qb8R Qby1 Qby2 QPc Qbms QbTj Qbd8 Q19 Qby0 Qby8 QbYu QbdA QbyA QbyG Qjl Qbfu QbYl QSu Qbee QDp Qbdi Qas QZ QT QbW Qan QaF Qbj QbN QaG Qfo Qzy QaE Qos QdH Qyl QQ QaH Qbd Qac QhM Qai QJ QaV Qab QY QN QG Qay Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhIQ op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Ysd msg tx s ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl -> (exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->w2n pl+64<=w2n bs ->Y3M start pl ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)Layout SP(stop&Hstop&Al&Lim)PL Input.
destruct(Ygx5 start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhI5 s t op bs pl rows n bo arr tx log builder msg fence first Ms ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YhIP s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h y(Yax op)r ev rec kb D Root(reached_trans _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))_).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre(value&Result)ReturnFrame.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(reached_trans _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygau input ctxt s0 k sys s s op lower bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(Ygar s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YgRp s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YgRZ s bs pl rows n bo arr tx log buf address msg fence first lo start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout(ex_intro _ aa(ex_intro _ ak L))h(Yax op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Mark) &Msg&High) &_).
pose proof(YgcU s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo N X Hp Hi Ok High Record Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(Ywc input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(YeB pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:YpD en ev rec).
{ unfold YpD,Yl;rewrite<-(f_equal fst Data:memory pre=memory en).
exact(YUn _ _ _ _ Up(YQK _ _ _(proj1(proj1(proj2 X))))). }
pose proof(Ygc4 en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaH en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (YhF pre en ev rec _(eq_sym(f_equal fst Data)) (Y9m s pre ev rec tail root stack Chain N Up)))). }
pose proof(Ygcj en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(YhI4 en mid _ Men Launch)as Keys.
pose proof LayoutPre as(w&q&items&_&PW&_&_&Cache&_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yn en top)by(unfold Yn;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yn mid stop).
{ change(Yn(Yj mid)stop);rewrite<-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Ygf7 en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
assert(Keep:forall p,w2n pl<=w2n p ->w2n p+8<=w2n top ->memory mid p=memory pre p).
{ intros p Above Below.
rewrite(f_equal fst Data:memory pre=memory en).
exact(YhIF input ctxt s0 k op h en mid ev rec tail root stack pl top D GlobalHit Op Reach Entry Input SP He HighTop p Above Below). }
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be en=be pre)by(rewrite B0;exact(reached_byte_order _ _ _ _ Reach)).
refine(YhIH input ctxt s0 k en mid ev rec[]bs pl rows n bo arr tx log builder msg fence first a b top stop D Here(proj1(proj1 St))Aen _(conj Fr(conj Sep _)) (YnM pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Data)Dom Byte New)Launch Men Args(lookup_handles_data pre en _ _ _ _ _ _ _ _ _ _ _ _ IxPre(eq_sym Data)Dom Byte)He Hz Al(conj Growth Lim) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))_).
- destruct Aen as(hp0&fp&sp& (_&Fp&Sp) &_&_&_&Fit&_).
pose proof(proj1(proj2 St))as(base&cap&top0&_&_&T&Bound&_).
rewrite Sp in T;injection T as<-.
exists fp,sp;exact(conj Fp(conj Sp(conj Fit Bound))).
- intros word0 I0;inversion I0.
- intros word0 A0 B2;rewrite<-(f_equal fst Data:memory pre=memory en);apply Keep;lia.
Qed.
End QbyH.
Module QbyI.
Import QcY Qd1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QBJ Qdw QgL QHM Qb3 QbnI QEj Qf7 Qez QZ QT Qag Qaw QcF Qao Qbj QaW QaG Qah Qa7 Qm2 QaE QwL Qcg Qbg QaU QQ QbM Qa9 Qac Qai Qbm Qdh QdK QdC Qyt Qaf Qaq QsE QJ QY QN Qdf QG Qay Qby Qas Qbl3 Qbkk QDp Qan QbrV QbrW QzT QbWX Qbkj Qd3 Qui.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
  Theorem YhIR head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yof origin y bs pl rows n bo arr tx log buf address anchor fence first lo kb in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys prologue en ->storage_layout start origin bs pl rows n bo arr tx log buf address anchor fence first lo kb ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Ybu en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yl en msg 16=panSem.Word sender ->Yl en msg 32=panSem.Word recipient -> (YcG bs sender \/Ycj en bs tx anchor fence first sender) -> (YcG bs recipient \/Ycj en bs tx anchor fence first recipient) ->YF origin parent ->YfY origin bs pl rows n bo arr tx log buf address anchor fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir anchor fence first floor packet stop en ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Ybz head bs pl rows n bo arr tx log buf cell dir anchor fence first floor packet stop t/\ YrV(set_locals ls(dec_clock s))t bs tx anchor.
Proof.
intros builder Step D start U P Sys ProSite Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR Parent Packet L0 PL Out BA Low SP Nib OriginHead FP FB Ge.
pose proof(reached_trans _ _ _ _ _ _ Sys ProSite)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good Qdw.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YA3 input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YFw input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YzB start st M(Yac _ _ _ D)Init)as(buf' &log' &jstop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlI;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yai _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite(proj2(Yai _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QHM.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y2n en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycn en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcN s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbD _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yef en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya8 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YtW en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycb en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,YcG block key \/Ycj en block tx anchor fence first key ->YcG block key \/Ycj m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yci en m _ _ _ _ _ _ Preserve K)]. }
refine(Yh5I head cell dir floor packet stop parent input ctxt s0 k sys origin m t v lower buf address lo kb block pl rows n bo arr tx j anchor fence first sender recipient D Sys(reached_trans _ _ _ _ _ _ ProSite Move)Layout AfterKey _ Initial U P Run Time Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)Parent Packet PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead FP FB _ _).
- apply(YgsP origin block pl rows n bo arr tx j buf address anchor fence first lo kb Before BeforeTx en m);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))).
- refine(Yv2 head block pl rows n bo arr tx j buf cell dir anchor fence first floor packet stop en m Me Dom(reached_byte_order _ _ _ _ Visit)_ _ _ Ge).
+intros;now rewrite G.
+now rewrite G.
+intros a _;exact(f_equal(fun d=>fst d a)Same).
- intros u last rv key Seen Su Ready Gu A Read Commit.
destruct(Y9Z origin block pl rows n bo arr tx j buf address anchor fence first lo start parent kb Layout Packet Parent)as(ws&item&items&Placed&Gap&Seed&Prefix).
destruct(Su ws item items Placed Gap Seed Prefix)as((prior& (rn&State) &Fl) &_).
refine(Yh5J input ctxt s0 k head u last block pl rows n bo arr tx j buf cell dir floor packet stop anchor fence first address key rv D M(reached_trans _ _ _ _ _ _ At Seen)Gu _ PL Before BeforeTx Out BA Low Order Read A Commit).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl].
Qed.
End QbyI.
Module QbyJ.
Import QcY Qd1.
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
Import QCT QzY QJL QEk QEE Qb3 QZ QT Qao QaG Qah QaU QQ Qac Qai QdC Qaq QJ Qab Qaj Qpz QY QN Qdf QG Qk5 QDp Qbkj Qas QbyI Qan QzT QbWX Qd3 QaE Qui.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yys pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yof origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhIS head cell dir floor packet stop parent sys input ctxt s0 k lower(en entry p:S)child cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybl en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step p ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybl en(Yh guestFn_frame_start)entry -> (forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->Y0n pre en bs tx msg fence first ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YF entry child ->YH child ->Yl entry child 112=panSem.Word cm ->reached(Yh guestFn_frame_start)entry prologue p ->Yj p=Yj entry ->lower<=clock(snd(evaluate(prologue,p))) ->YF origin parent ->YfY origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop p ->forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\ YrV(set_locals ls(dec_clock s))t bs tx msg.
Proof.
intros D start U P Sys Main Layout Old Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time Parent Packet L0 PL Out BA Floor SP Nib OriginHead FP FB Ge.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ygia pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YQW pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.
destruct Seed as(Tp&R&K&Links).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
exact(YhIR head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main(reached_trans _ _ _ _ _ _ At Pro))Layout Old Whole Time ltac:(unfold YF;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgL entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A) (YgL entry p _ _ _ _ _ recipient(Ya4 entry p _ _ _ _ _ E)C)Parent Packet L0 PL Out BA Floor SP Nib OriginHead FP FB Ge site s args body ls rt Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End QbyJ.
Module QbyK.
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
Import QCT QbrC Qbev QEk Qb8t Qas Qlb QeG Qaj QN Qdf Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yys pre bs pl rows n bo arr tx log builder msg fence first).
Definition YhIT(x:S):Prop:=Ready x/\YLD x bs tx msg.
Lemma YhIU(x y:S)hp stop:YhIT x ->Yn x hp ->Yn y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs") ->FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts") ->memaddrs y=memaddrs x ->be y=be x -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->YhIT y.
Proof.
intros(Init&Reads)H P Al Span BG TG D B Keep.
split;[exact(Ygfd pre bs pl rows n bo arr tx log builder msg fence first x y hp stop Init H P Al Span BG TG D B Keep)|].
destruct(proj1(proj1 Init))as(h&old&fresh&warm&L).
pose proof(proj1 L)as Eq;unfold Yn in H,Eq;rewrite H in Eq;injection Eq as<-.
refine(proj1(Yh4r x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L P(proj1 Span)D B _ Reads)).
intros a I;apply Keep;[exact(YJm x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a I)|exact(Yt4 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a I)].
Qed.
Lemma YhIV(x y:S):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YhIT x ->YhIT y.
Proof.
intros E D B R.
destruct(proj1(proj1(proj1 R)))as(h&old&fresh&warm&P&Al&Lim&_).
assert(G:globals y=globals x)by exact(f_equal snd E).
refine(YhIU x y h h R P _ Al(conj(N.le_refl _)Lim)_ _ D B _).
- unfold Yn;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros;now rewrite(f_equal fst E:memory y=memory x).
Qed.
End Prologue.
End QbyK.
Module QbyL.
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
Import QCT QbXC QbXE Qbew QbyK Qas Qcj QT Qag Qa2 Qcf Qaw QcF QiS Qaa Qao QaG Qah Qch Qg0 QQ Qac QfZ Qdh Qyo QVs QdC Qaf Qaq QJ QbD QY QN Qdf QG QjX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(YhIT pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YhIW input ctxt s0 k(p:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->sourceBase<=w2n bs ->forall site args,YN site(strlit "run_precompile")args ->YcR prologue p Ready site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Root)as Cp.
pose proof(YJ _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YhR)by(rewrite(Qcf.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
destruct(Y0e x y(strlit "run_precompile")args YhR ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(Range:YgH en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yac _ _ _ D)as Base.
assert(Pure:Yg5 YhR=true)by(vm_compute;reflexivity).
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base) (YhR,en)Hit Pure _ _ Run(Y1y r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YhIU pre bs pl rows n bo arr tx log builder msg fence first x y hp stop Init Ptr End Align Span _ _ Dom Byte _).
- exact(Yap _ _(proj1 block_pointer_after_init)(YhR,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yap _ _(proj1 message_transaction_pointer)(YhR,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Above Below.
exact(Ygfe input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim Above Below Run Flow).
Qed.
Lemma YhIX input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YF x child ->scratchStart<=w2n floor ->Yhw x child floor ->Ready x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ready y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgMv x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YhIU pre bs pl rows n bo arr tx log builder msg fence first x y hp top Init Ptr Stop Align Span _ _ Dom Byte _).
- exact(YbN _ _(YbK(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- exact(YbN _ _(YbK(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- intros a _ Low.
refine(Y1q input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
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
End QbyL.
Module QbyM.
Import Qbeu.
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
Import QCT QEk QbyK QbyL Qui Qas QfX QT Qag Qcf QcF QiS Qao Qjf QaG Qah QaU QQ Qac QdK Qjz QzE QdC QbBu Qaf Qaq QJ Q1c QY QN Qdf QG QjX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(head:S)(buf cell dir:word 64)(low:N)(packet stop:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(YhIT pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YhIY input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->scratchStart<=w2n floor ->Yhw p child floor -> (forall w,w2n floor<w2n w ->YxF p w) ->sourceBase<=w2n bs ->Ready p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z -> (forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Yys pre bs pl rows n bo arr tx log builder msg fence first t/\ YrV(set_locals ls(dec_clock s))t bs tx msg) ->Ready z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Low Init Run Flow Time Move.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Ygfa as Check.
refine(Yvj prologue p Ready(YhIV pre bs pl rows n bo arr tx log builder msg fence first)YHv _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y53 f Name)as[->|[->| ->]].
- intros x b ls rt v y At Prev Enter Body Good.
destruct(Move site x args b ls rt At Here Enter v y Body Good)as(H&Re).
exact(conj H(proj1(Re(proj2(YhIV pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))))).
- exact(YhIW pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Root Ev Fr Low site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:Yhw x child floor).
{ apply(Yuy p x child floor Fr Fresh).
intros w Later.
refine(YYX input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YJ _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcN x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcf.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(YhIV pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev)as TablesX.
exact(YhIX pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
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
Import QCT QEk QbyK Qui Qas QT Qag Qf6 QdZ Qhy Qck Qaa QbK Qao QaG QbJ QaU QQ QdC QJ Qab QN Qdf QbAj Qk2 QAb QfN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(YhIT pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YhIZ(x y:S):Yj y=Yj x ->Ready x ->Ready y.
Proof.
intros E(H&R);split.
- exact(YQW pre bs pl rows n bo arr tx log builder msg fence first x y E H).
- exact(proj1(Yz1 x y bs tx msg E R)).
Qed.
Lemma YhIa(x y:S)ev rec:Ready x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yd8j ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,Ye9 ev rec a ->memory y a=memory x a) ->Ready y.
Proof.
intros R Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1(proj1 R)))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
refine(YhIU pre bs pl rows n bo arr tx log builder msg fence first x y hp hp R Ptr _ Al _ _ _ Dom Byte _).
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
Lemma YhIb(s t:S)ev rec ret:mapped s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->Ready z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ready t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YVu _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Ready before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(YhIZ z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yie handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(Yiq z(strlit "evm_empty")).
refine(YtR _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YMF st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(YhIZ u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
exact(YhIa st u ev rec(YhIZ z st Hst(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R&Prev).
apply(YhIZ last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YLn _ _ _ _ R Tail)as(G&W).
refine(YhIa before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End QbyN.
Module QbyO.
Import QcY Qd1.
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
Import QCT Qbkj Qbkk QbrC QbWX QbyJ QE5 QbyM QEk QbyK QbyN QzT Qby0 Qb8t QbgD QEE Qbg7 Qui QDp QbnL Qb2 QeD Qas QT Qag QiS Qan Qaa Qbj QaG Qah QaE QbJ QeG QQ Qac Qai QJ QaV Qab Qaj QY QN Qdf QG Qk5 Qae Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yys pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yof origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhIc head cell dir floor packet stop parent sys input ctxt s0 k lower(en t:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybl en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybl,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->Y0n pre en bs tx msg fence first ->Ygxw en t rec ->memaddrs t=memaddrs en ->be t=be en ->let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped pre ->G pre ->YF origin parent ->YfY origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Y3M start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YLD pre bs tx msg ->YhIT pre bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&Keys&Older&Globals)Dt Bt G Mpre Gpre Parent Packet L0 PL Out BA FL Nib OriginHead Input FP FB Reads.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
refine(YhIV pre bs pl rows n bo arr tx log builder msg fence first final t End(eq_trans Dt(eq_sym(eq_trans Df Di))) (eq_trans Bt(eq_sym(eq_trans Bf Bi)))_).
refine(YhIb pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygic pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yj p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
assert(Initial:Step p).
{ apply(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E).
pose proof(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&_).
assert(H:Yn entry hp).
{ unfold Yn;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(Ygxu origin pre entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr0 H Al(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte)_ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros ws item _ _ a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
assert(Gp:G p).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E).
refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre entry Mpre(eq_trans Di Dom) (eq_trans Bi Byte)_ _ _ Gpre).
- intros key I0;rewrite(Keys key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- assert(Check:forallb(Qag.entry_ok(Yag true)YhP)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(K:keeps_key(Yag true)YhP Ybl=true)by(vm_compute;reflexivity).
rewrite(proj2(Yai _ _ Check _ _ _ _(proj1 Me)K At)),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros a Bound;rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(YhIS pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first head cell dir floor packet stop parent sys input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
assert(ReadP:YLD p bs tx msg).
{ refine(proj1(Yz1 entry p bs tx msg E _)).
destruct(proj1 T)as(hp&old&fresh&warm&L).
assert(H:Yn entry hp).
{ unfold Yn;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact(proj1 L). }
refine(proj1(Yh4r pre entry bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm L H(N.le_refl _) (eq_trans Di Dom) (eq_trans Bi Byte)_ Reads)).
intros a I.
pose proof(Yt4 pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a I)as Bound.
pose proof(proj1(proj2(proj2 L)))as Lim;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
refine(YhIY pre bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Low(conj Seed ReadP)Body Flow TimeP _).
- change(Yhw(Yj p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y2p input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
exact(proj2(Frame site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
End Prologue.
End QbyO.
Module QbyP.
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
Import QDp Qas Qv8 Qlb QeG QN Qat Qae Qad Qb9D QzT QZ Qaa Qb2 QnO QdJ Qw1 QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
  Lemma YhId {F}(head start x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir address msg fence first floor packet stop lo kb:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped x ->Yn x hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs x ->be t=be x -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence -> (forall a,(w2n bs<=w2n a \/w2n YG<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory x a) ->Yl t pl 48=Yl x pl 48 ->Yl t pl 56=Yl x pl 56 ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem P48 P56(ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows) (Pair& (Warm&Fields) &Early).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&_).
pose proof(Ydf x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[left;exact(YJm x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(Yt4 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(Yf2S x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia)After _ LK).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros[];apply Keys;cbn;tauto.
+intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+split.
*apply(Yr2 x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(Yih x t tx Fields);intros spec I;pose proof(YDe spec I).
unfold Yl;apply LK;right;left;unfold YC;rewrite Yo by lia;lia.
+intros a Hit;rewrite<-(Early a Hit).
destruct Hit as[Hit|(_&Bound&LowWord&_)];[|apply Mem;lia].
destruct Hit as[<-|[<-|[<-|[<-|[]]]]];[exact P48|exact P56| |];apply Mem;rewrite Yo by lia;lia.
Qed.
End QbyP.
Module QbyQ.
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
Import QDp Qas Qv8 QN QzT QZ Qaa QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
Import QbyP QXm QNq.
Section Catalog.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
  Definition YhIe(x:state 64 F):Prop:=forall y,YlS x y ->G y.
Lemma YhIf x:mapped x ->G x ->YhIe x.
Proof.
intros M Gx y(Gl&D&B&Low).
refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M D B _ _ Low Gx).
- intros;now rewrite Gl.
- now rewrite Gl.
Qed.
Lemma YhIg x y:YlS x y ->YhIe x ->YhIe y.
Proof.
intros(Gl&D&B&Low)Old z(Gz&Dz&Bz&Lz).
apply Old;refine(conj(eq_trans Gz Gl)(conj(eq_trans Dz D)(conj(eq_trans Bz B)_))).
intros q L;exact(eq_trans(Lz q L)(Low q L)).
Qed.
Lemma YhIh x:YhIe x ->G x.
Proof. intro H;apply H;repeat split;intros;reflexivity. Qed.
Lemma YhIi start x y address lo kb:mapped x ->mapped y ->fresh_step x y ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhIe x ->YhIe y.
Proof.
intros M My(hp&top& [P T Al Span _ _ D B Old] &Keys&_)PL Before After Low O BA FB Layout Q.
apply(YhIf y My).
refine(YhId head start x y hp top bs pl rows n bo arr tx log buf cell dir address msg fence first floor packet stop lo kb M P T Al Span D B _ Before After Low O BA FB(fun a _=>Old a)_ _ Layout(YhIh x Q)).
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- destruct Layout as(_&_&_&_&_&_&_& (_&_&_&p&_&_&_& (H&_&_&_&TF&FM&MT&FH&_) &_) &_).
pose proof(Ydf x hp p P H)as ->;pose proof(w2n_lt hp).
unfold Yl;apply Old;rewrite Yo by lia;lia.
- destruct Layout as(_&_&_&_&_&_&_& (_&_&_&p&_&_&_& (H&_&_&_&TF&FM&MT&FH&_) &_) &_).
pose proof(Ydf x hp p P H)as ->;pose proof(w2n_lt hp).
unfold Yl;apply Old;rewrite Yo by lia;lia.
Qed.
End Catalog.
End QbyQ.
Module QbyR.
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
Import Qbc QDd QQ Qax Qac QJ Qab Qaj QN Qbs QeA Qar.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi guestAst.
Import QXm.
  Lemma YhIj {F}(s t:state 64 F)ret(P:state 64 F->Prop):mapped s ->evaluate(Yjt,s)=(Some(panSem.Return ret),t) -> (forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall x,P x ->YZ x) ->(forall x y,mapped x ->mapped y ->fresh_step x y ->P x ->P y) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->P t.
Proof.
intros M Run Keep Arena Fresh Code.
assert(Same:forall x y:state 64 F,Yj y=Yj x ->P x ->P y).
{ intros x y E;exact(Keep x y(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(YdD _(Yb3 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Keep x y G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdF7,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yaod _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdF8,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(Yb3 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
assert(Py:P y)by(exact(Keep mid y Ec D B(Same z mid eq_refl Pz))).
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YI _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YTZ YdF9,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YTZ,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read YTZ gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard).
- pose proof(Read YTZ gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YI _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(YgRk after fin(strlit "da")YdFB YdFA ret Ma(Arena _ Pa)Decision)as(u&out&Step&R&Q&Eq).
apply(Same out fin Eq);exact(Read YdFA u out _(path_mapped _ _ _ _ Ma R) (Fresh _ _ Ma(path_mapped _ _ _ _ Ma R)Step Pa) (proj2(proj2 delegation_readers))Q).
Qed.
End QbyR.
Module QbyS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYd Qq0 Qas QiH Qao QbE Qzn QaU QQ QhK Qaq QJ QN Qds QG Qak Qar QzT Qb2 QeD Qag.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YhIk(head start x t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site args p ls rt r:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaC x ev rec ->Yae x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->G x ->G t.
Proof.
intros G Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl Gx.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x t M Dom Be _ _ Low Gx).
- intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try(apply K;cbn;tauto).
+refine(Yap(strlit "bal_accounts")YhP _(Ydc,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
+refine(Yap(Yag false)YhP _(Ydc,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
- refine(Yap(Yag true)YhP _(Ydc,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
Qed.
End QbyS.
Module QbyT.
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
Import QaD QzT Qui QbNo Qas QZ QT QU QCb Qcl Qao QaG QQ Qbz Qbm Qab Qbu Qbk QN Qau Qc2 QiF Qae QcN Qad Qak Qa8 Qx7 Qml QSu QAs QJ.
Import lemmas.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Lemma YhIl {F}(head s t:state 64 F)ev r hp addr ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yq r) ->YaS s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yq r) ->YLp(Yq r)(array_order(table_arrays_at r))(Yc5(table_arrays_at r))addr hp(Yau r) ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 Ready Before Low O After Init.
set(tab:=Yq r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycn s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(Y8(memory s)ev 168))by apply Ybt.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgZ 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 s ev 168(Y8(memory s)ev 168)Ev D(Ybt s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t(eq_trans EndFrame Inner)).
exact(Yfwi head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp addr(n2w 1)rv Men(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)Before Low O After(or_introl S152) (Yij s en hp r eq_refl eq_refl eq_refl Row)Hp Ready eq_refl eq_refl eq_refl SetCall).
Qed.
Lemma YhIm(head x z:state 64 HostMemory.HostMemory)ev args p ls rt v bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet stop:w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->mapped x ->YH ev ->YF x ev ->YkB x bs pl rows n bo arr tx log builder msg fence first ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGu(set_locals ls(dec_clock x))ev ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros Before Low O After M Fr Act Root Enter.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(s:=set_locals ls(dec_clock x)).
intros Run(addr&Key&start&Start&Rel)Old.
destruct(YP2 x s bs pl rows n bo arr tx log builder msg fence first ev eq_refl Root)as(a&b&Tables& (fl&Rows) &A&B).
destruct(YFI s bs pl rows n bo arr tx log builder msg fence first ev fl a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yq a=Y8(memory s)ev 168)by congruence.
assert(Field:Yl s msg 152=panSem.Word(Yq a))by(rewrite Addr,A;apply Ybt).
assert(Slot:Yl s ev 168=Word(Yq a))by(rewrite Addr;apply Ybt).
rewrite<-Addr in Rel;pose proof H as H0;unfold Yn in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Y8 in Rel;unfold Yl in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
exact(YhIl head s z ev a hp addr v bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr M Act Slot Ra H0 Limit Key Run Field Rel Before Low O After(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x s eq_refl Old)).
Qed.
End QbyT.
Module QbyU.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qxx Qjc QbNO QbjL QzT Qui Qas QT QU QbI1 Qan Qah QaE Qgo QtD QQ QbM Qa9 Qbz Qac Qai QJ Qeh QgT Qab QY QaK QN QG Qay Qak Qd3 QbYT QR0 QRg.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YhIn input ctxt s0 k sys ex ef v lower head buf cell dir floor packet stop bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Ygb ex tx(YD bs) ->Yb2 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ef.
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
destruct(Yiz _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb2 en bs tx)by exact(Yd1 ex en _ _ eq_refl Idx).
assert(Key:Yem en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YLM true ex en tx target eq_refl A)(YE0 ex en bs target eq_refl B)). }
destruct(Ygr en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(VisitEn:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)en).
{ exact(QY.reached_trans _ _ _ _ _ _ Visit ltac:(rewrite Sh;exact In)). }
pose proof(YgqA input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target v1 D M0 Sys VisitEn U P(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ex en eq_refl Prefix)PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb Kaddr Body ltac:(lia))as CacheZ.
destruct(Y5H input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjJ ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Ygb u1 tx(YD bs))by exact(YjJ z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yiz _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Ygb en2 tx(YD bs))by exact(YjJ u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPJ input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Yfvz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en2 z2 v2(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z en2 eq_refl CacheZ)C2 PL(proj1 Order)Gap ltac:(lia)O BA Low Me2 Sk Body2)as Cache2.
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 last2 Final(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z2 u2 eq_refl Cache2)).
Qed.
End QbyU.
Module QbyV.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFa QVX QDp QbWT Qas QT QkX QbW Qan Qah QaE Qyl QQ Qa9 QeY Qac Qai Qaq QJ QaV QY QN QG Qay Qak QbdB Q7I Qao QyV Qbo Qbwd QbyQ QbyU QzT Qui Qd3.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhIo head cell dir floor packet stop address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YH ev ->w2n rec+104<=w2n ev ->YaC x ev rec ->Ye0 x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(before_mark Yb5(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGc bs tx(set_locals ls(dec_clock x)) ->let L:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YhIe head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y in record_words x z rec/\(L x ->L z).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After SP Nib OriginHead PL O BA Low Fr Gap St Handles Here At Enter Run Key L.
destruct(YhFd address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Sponge Order Before KeyGap After Fr Gap St Handles Here At Enter Run Key)as(Rec&Pass).
split;[exact Rec|intros(Lay&Cat);split;[exact(Pass Lay)|]].
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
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
apply(YhIf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(YI _ _ _ _ Run M)).
exact(YhIn input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first target D Sys Path U P ltac:(lia)Sponge KeyGap After SP Nib OriginHead PL O BA Low(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl(YhIh head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x Cat))RM C Idx Order Addr Mode Run).
Qed.
End QbyV.
Module QbyW.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVy QCi QFG Q7I QbcB QPb Qbfw Qbg8 QdA QFa QKN QSu QDp Qas QyV QT QU QkX Qan Qaa Qao Qbo QaG Qfo Qah QaE Qgo Qfs Qml QQ Qa9 QYK Qac Qai Qaq QJ Qab QY QN QG Qak Qar Qad Qbg9 QgL Qbn7 QaV QjI QbjL QbjT QbrB Qui QzT QbWX Qbkj QbWT Qd3.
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
Theorem YhIp head cell dir floor packet stop input ctxt s0 k sys h op ev rec a lower kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb -> (op=241 \/op=242) ->mapped h ->YF h ev ->Yj h=Yj s ->YZ s ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->YkO bs pl rows n bo arr tx log buf msg fence first s ->YcC bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->cellP s ev rec a(memory s a) ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb5(Yh f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) -> (f=strlit "get_account" ->sender_site site=true) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell Packet PL O BA Low SP Nib OriginHead site f args x p ls rt val z Names Here At LiveX Enter Run Sender LayoutX Gx.
destruct Names as[->| ->].
- destruct(YgiS bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter(Y1X s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yem en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YpT en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygr en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgqA input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val D M0 Sys Path U P(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
+assert(Held:Ycj en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YhO x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YlY en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
refine(proj1(YgqK input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val D M0 Sys Path U P(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)_ PL Before After O BA Low SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T))).
destruct(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl LayoutX)as(ws&it&items&_&_&_&_&_&_&prior& (rn&State) &Base).
exists prior;split;[exists rn,items;exact State|exact Base].
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YYl op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Le as((_& ((Rz&Cz) &_) & (Ix&_) &_) &_).
refine(Yh4p input ctxt s0 k sys head cell dir floor packet stop en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys Path U P Time Floor Before After Layout(proj1 Ix)Addr KeyArg _ Run(Y9Z s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet(proj1(proj1(proj1 Cell))))PL O BA Low SP Nib OriginHead(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)).
intros w q list0 P0 G0 F0 C0;exact(conj(Rz list0 F0)(Cz w q kb C0)).
Qed.
End Loss.
End QbyW.
Module QbyX.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QbwV QuQ Qbwd Qbbr Qbwe QbWk Q7I QbcB QS9 QbdB QPb QYM Qbd3 Qbg9 QdA QFa QVX Qbmv QI2 QbYd QbYe QSu QN5 QbwZ QDp QbWT Qas QyV QZ QT QkX Q0w QDd QbW Qan Qao Qb9 Qbo QaG Qfo QbE Qah QaE Qfs Qbn Qqh QdH Qml QQ Qa9 QfP Qac Qai Qaq QJ Qab Qaj QY QN QG Qay QCI Qak QbS4 Qar Qa6 QbyQ QbyR QbyS QbyT Qui QzT QbyV Qd3 QbyW QbWX.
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
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhIq head cell dir floor packet stop input ctxt s0 k sys lower h pre op r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(before_mark Yb5(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->YgRv s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcC bs tx msg fence first s ev ->let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\ storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb/\YhIe head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target G0 SP Nib OriginHead PL FL O BA FB Gs Packet.
pose proof(YhIg head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as ShiftQ.
pose proof(YhIf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as SeedQ.
pose proof(YhIh head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as HereQ.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(Ygaw s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>YhIo head cell dir floor packet stop address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After SP Nib OriginHead PL O BA FL Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\YhIe head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x).
assert(M:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
assert(Ev:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(YgiU s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSl x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyt _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzV x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ymq s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0((Lx&Qx) &T);exact(conj(conj(Y0u start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(ShiftQ x z(proj1 D0)Qx))(Move x z D0 T)). }
enough(Result:((Ylr s pre bs tx msg fence first ev rec a/\Extra pre) /\Yae pre ev/\YZ pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YgXu s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z -> ((Ylr s z bs tx msg fence first ev rec a/\Extra z) /\Yae z ev/\YZ z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ split;[exact(YhFX start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX(proj1 Lx0))|].
exact(SeedQ z(YI _ _ _ _ Body Mx) (YhIk head start x z ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good(HereQ x(proj2 Lx0)))). }
2:{ exact(Yrd s x z rec Rx(Y6w start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YY3 start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y6i _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yq4 s x z ev msg Saved(conj Low High))).
- exact(proj2(YGO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ym0 in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeZ f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(before_mark Yb5(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YGc bs tx(set_locals ls'(dec_clock y)))as Key.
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
apply Join;[exact Lz|exact(Yrd s x z rec Rx W)|].
split;[exact(YhFe s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender(proj1 Lx0))|].
exact(SeedQ z(YI _ _ _ _ Body Mx) (YhIp s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell Packet PL O BA FL SP Nib OriginHead site f args x p ls rt val z Account Here Visit I0 Enter Body Sender(proj1 Lx0)(HereQ x(proj2 Lx0)))). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YGu(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgRh op h x site args Op Mh Visit Here _).
destruct(wmark(Yhu op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y82 x ev ls Fr(proj2(proj2 I0))).
exact(YgRg op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6N s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgRd x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ split;[exact(YhFY start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key(proj1 Lx0))|].
exact(SeedQ z(YI _ _ _ _ Body Mx) (YhIm head x z ev args p ls rt val bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet stop Before FL ltac:(lia)ltac:(lia)Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Enter Body Key(HereQ x(proj2 Lx0)))). }
2:{ exact(Yrd s x z rec Rx(YTp x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yq4 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb5(Yh f0))h Yjt en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(YhIj en z val(fun y=>Live ev rec a y/\record_words s y rec/\LayoutAt y)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ split;[|refine(ShiftQ u y _(proj2 Su))].
2:{ refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
refine(Y0u start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _) (proj1 Su)).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yl;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Mu My Fresh(Lu&Ru&Su);split.
-- exact(YgYQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(YhFO start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh(proj1 Su))|exact(YhIi head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop start u y address lo kb Mu My Fresh PL Before ltac:(lia)FL O BA FB(proj1 Su) (proj2 Su))]].
destruct Fresh as(_&_&_&_&Hi).
exact(Yrd s u y rec Ru(YTp u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjt en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yrd s x y rec Rx Kp)(Pass(conj(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl(proj1 Lx0)) (ShiftQ x en(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) (proj2 Lx0)))))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yrd s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(conj(YjO start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)(SeedQ h Mh(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h H Gs)))|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyt _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC7 s h H));split;auto|].
exact(YP2 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QbyX.
Module QbyY.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeS QbeU QPc QbWX QbyQ Q3q QbyX Q7I QPb QzT Qjl QdA QFa QbyF QbYc QDp QbYi Qas QyV QT Qe0 QbW Qan Qao Qbo QaG Qfo QbE QaE QaU Qbn Qml QaM QQ Qa9 Qai QJ QaV Qab Qaj QY QN QG Qay Qk5 Qd3 Qar.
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
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhIr head cell dir floor packet stop input ctxt s0 k sys lower h t op r ev rec kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo -> (forall pre u en mid val,evaluate(before_mark Yb5(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb5 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybl en ->YF en ev ->Yx en=Yx u ->evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->YFD u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->YuC bs pl rows n bo arr tx log builder msg fence first mid) ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout G SP Nib OriginHead PL FL O BA FB Gs Packet Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YPT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark Yb5(Yh f0),h)=(result,pre) ->YaZ result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre/\YhIe head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Run Fl;exact(YhIq s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target SP Nib OriginHead PL FL O BA FB Gs Packet). }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->YsR pre t ev ->YuC bs pl rows n bo arr tx log builder msg fence first t).
{ intros pre L Tail;exact(YhIO s pre t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Gap L Tail). }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(YgeN h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L&Q).
exact(Reject t LiveP(Y0w t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L&Q).
pose proof(YhIh head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q)as Gpre.
destruct(classic(YsR pre t ev))as[Tail|No].
{ exact(Reject pre LiveP Tail). }
assert(Arenas:forall en,reached(Yh f0)h Ybl en ->YZ en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(Ywc input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys A)_).
pose proof(YaP _ _ _ _ A)as T.
destruct(evaluate(Ybl,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Ygec f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
exact(Y4x bs pl rows n bo arr tx log builder msg fence first mid t Back(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L Gpre)).
Qed.
End Loss.
End QbyY.
Module QbyZ.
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
Import QbdX Q19 QJm QbtZ Qbg4 Qbg6 Qbdk QZ QT Qa2 QU QbW Qcl Qc5 Qaa QbK Qao Qjf Qbj QbN QaG Qah Quc QbJ QQ Qbz Qjv QGm QgM Qxz Qp2 Qac Qai QJ QaV Qab Qaj Qbu Qju Qk6 QY QN QG QwY Qnw Qk5 Qae Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma YhIs input ctxt s0 k s t msg kind ret hp fp sp hA hK:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_open)s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->YaI s hp fp sp ->YbA hp fp sp ->w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->w2n(Y8(memory s)msg 120)+63<dimword 64 ->Yl s msg 152=panSem.Word hA ->Yl s msg 160=panSem.Word hK ->w2n hA+32<=scratchStart ->w2n hK+32<=scratchStart ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ Yl t child 168=panSem.Word hA/\Yl t child 176=panSem.Word hK.
Proof.
intros D start R Kd Ms P O Low Fit F120 GA GK BA BK Run.
assert(LA:Y8(memory s)msg 152=hA)by(unfold Y8;unfold Yl in GA;rewrite GA;reflexivity).
assert(LK:Y8(memory s)msg 160=hK)by(unfold Y8;unfold Yl in GK;rewrite GK;reflexivity).
destruct(Yczw input ctxt s0 k s t msg kind ret hp fp sp D R Kd Ms P O Low Fit F120 ltac:(intros i[-> | ->];[rewrite LA;exact BA|rewrite LK;exact BK])Run)as(child& -> &Ev& (CA&CK) &_&_).
exists child;split;[reflexivity|split;[exact Ev|split]].
- rewrite Ybt,CA,LA;reflexivity.
- rewrite Ybt,CK,LK;reflexivity.
Qed.
Lemma YhIt input ctxt s0 k lower(s t:S)ev rec tail root stack aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybl s ->lower<=clock(snd(evaluate(Ybl,s))) ->Yl s ev 168=panSem.Word aa ->Yl s ev 176=panSem.Word ak ->w2n aa+32<=scratchStart ->w2n ak+32<=scratchStart ->YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->YpD s ev rec ->Ygc2 false s t ev rec ->YBk s ->exists child cr,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ Yl t child 168=panSem.Word aa/\Yl t child 176=panSem.Word ak.
Proof.
intros D start U Pairs Root Time HA HK BA BK.
intros Chain Nest Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_)Between(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len)Rows.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
destruct(Ygcc Ybl s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaI en hp fp msg)by(unfold YaI;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbA hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJ6;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbA;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YHC en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yq6 en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7W en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YH2 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVO en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ygcd Ybl s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5E en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YVt en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom(Ybt en msg 40)(Ybt en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YXc en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yl entry msg i=Yl site msg i).
{ intros i I;apply HighCell;rewrite Yo by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yl entry child 112=panSem.Word msg).
{ unfold Yl;rewrite Above;[exact Msg|rewrite Yo by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i&I& ->);rewrite Yo in H by lia;lia. }
pose proof(Ygce en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:YzI entry child cr msg).
{
- split.
+apply NNPP;intro Miss.
refine(YgiM s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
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
rewrite Gentry,(YbN _ _(YbK _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfRa en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(Yuy opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yo in Later by lia;lia. }
destruct(YbVY en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
destruct(YhIs input ctxt s0 k en opened msg(n2w 1) (ValWord child)hp fp msg aa ak D(reached_trans _ _ _ _ _ _ Root LocalOpen)K M P Ord(N.le_refl _)Room CodeRoom ltac:(unfold Yl;rewrite(f_equal fst Data:memory en=memory site);exact(eq_trans Addr HA))ltac:(unfold Yl;rewrite(f_equal fst Data:memory en=memory site);exact(eq_trans Stor HK))BA BK Open)as(c& [= <-] &_&AA&AK).
pose proof(reached_trans _ _ _ _ _ _ Root LocalStart)as Reach.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D Reach(or_introl eq_refl))as Empty.
assert(Mapped:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ LocalStart))as Tf.
rewrite Body in Tf.
destruct(Yh9b input ctxt s0 k lower entry final child cr out msg D Mapped Reach Empty Ev' Cur' Fr Gap Bottom Ptr Q U Pairs Tf Body)as(Ef&Cf&_&KeepF).
exists child,cr;unfold YF in*;rewrite(f_equal snd Final:globals t=globals final).
refine(conj Ef(conj Cf(conj Fr(conj Bottom(conj Gap _))))).
assert(L:forall i,i=168 \/i=176 ->Yl t child i=Yl opened child i).
{ intros i I;destruct(YfRZ child cr i Fr Gap I)as(Away&Hi).
unfold Yl;rewrite(f_equal fst Final:memory t=memory final).
rewrite KeepF by first[lia|now right|left;right;exists i;auto|exact Away].
apply Above;lia. }
rewrite !L by auto;auto.
Qed.
End QbyZ.
Module Qbya.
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
Import QbyK Qjl QbrZ QDY Qb0 QZ Qao QaG QdH QnO Qcn Qbu Qbi QaK QN Qau.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YhIu {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->w2n(Y8(memory s)ev 168)+32<=scratchStart/\w2n(Y8(memory s)ev 176)+32<=scratchStart.
Proof.
intros((hp&old&fresh&warm&H&_&Lim&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&R) &L).
destruct(YV8 s hp bound ev msg old fresh warm a b _ W Group R L)as(_&Ta&Tb).
destruct R as(A&B&_);rewrite<-A,<-B.
change(w2n hp<=scratchStart)in Lim.
assert(Bound:forall r,Ybi s hp r ->w2n(Yq r)+32<=scratchStart).
{ intros r(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str(Yq r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
lia. }
exact(conj(Bound a(proj1 Ta))(Bound b(proj1 Tb))).
Qed.
Lemma YhIv(pre t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ev child cr:YhIT pre bs pl rows n bo arr tx log builder msg fence first t ->YbG pre msg ->Ybh pre ev msg ->YF t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl t child 168=panSem.Word(Y8(memory pre)ev 168) ->Yl t child 176=panSem.Word(Y8(memory pre)ev 176) -> (exists e r,Ya7 t e r) ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros(((T&_) &_&Slots&_) &Reads)Order(A&B)Ev Cur Fr Lo Gap AA AK(e&r&St).
pose proof St as(E&C&_);unfold YF in*;rewrite Ev in E;injection E as<-.
rewrite Cur in C;injection C as<-.
assert(M:forall i,i=152 \/i=160 ->Y8(memory t)msg i=Y8(memory pre)msg i).
{ intros i I;unfold Y8;f_equal;apply Slots;destruct I as[->| ->];cbn;auto. }
refine(Yh5O t child cr bs pl rows n bo arr tx log builder msg fence first T _ Reads Fr Lo Gap St _).
- unfold YbG;rewrite !M by auto;exact Order.
- unfold Ybh;rewrite !M by auto;rewrite<-A,<-B.
unfold Y8 at 1 3;unfold Yl in AA,AK;rewrite AA,AK;auto.
Qed.
End Qbya.
Module Qbyb.
Import Qno.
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
Import Qbdl QbdX Qbkj Qb8R Qby2 QPc Qbms QbTj QbWX Q19 Qbdv QbTy QbyO QbyY Qbdt QE5 Q7I QbcB QbyZ Qbya QPb Qbds QzT Qby0 QbQu Qjl Qbfw Qbg4 Qbfu QEE Qbg6 Qbg8 QbyE QbYl QDp Qbdi Qro Qas QZ QT QbW Qan Qcl QaF Qbj QbN QaG Qfo Qzy QaE Qos Qbn Qml QQ QaH Qbd Qac QhM Qai Qcn QJ QaV Qab Qaj Qbu QY QN QG Qay Qd3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhIw cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Ysd msg tx s ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd start pl ->Y3M start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s -> (exists e c,Ya7 t e c) ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)Layout Good SP L0 PL BO BA FL Nib Inp FP FB Gs Post.
destruct(Ygx5 start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhI5 s t op bs pl rows n bo arr tx log builder msg fence first Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):YkB s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkO bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(YhIr s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout Init Seed Target SP Nib(Yka input ctxt s0 k sys driver head D Root Path)PL ltac:(lia)ltac:(lia)BA FB Gs Good _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Gpre.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact E).
assert(Flow:YaZ(@None(result 64)))by exact Logic.I.
pose proof(YPT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygd3 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YgiT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(Ygd0 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Ygcy s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(YgYS s bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgRx s bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
pose proof(YhIM s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as JointPre.
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&MarkPre) &Msg&High) &_).
pose proof(YgcU s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo N X Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(reached_trans _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ AtEn))as Clock.
assert(Aen:YZ en).
{ refine(Ywc input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(YeB pre en ev rec Same Stack)as St.
pose proof(YUn _ _ _ _ Up(YQK _ _ _(proj1(proj1(proj2 X)))))as Log.
assert(PreChain:YaH pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Y9m s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws&item&labels&Work&PW&Placed&Loc&Prefix&Gap0&Regions).
destruct(Y6F pre bs pl rows n bo arr tx log buf address msg fence first lo labels Regions(proj1 IxPre)OrderPre MarkPre)as(Tables&Journal).
pose proof(Y1X s h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YBk en).
{ refine(Y5I _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(Y0m h pre u ev(Yax op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(YgiP pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YUw h pre u en ev(Yax op)target bs tx msg fence first Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.
assert(BaseLow:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Floor;lia).
assert(Initial:Yof s pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros w q list0 P0 G0 F0 C0;exact(conj(proj1(proj2 Ok)list0 F0)(proj2(proj2 Ok)w q kb C0)). }
pose proof(Ygxy pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(YhIc pre bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop ev sys input ctxt s0 k lower en mid rec D U P Root AtEn Before After SP Layout Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt(YI _ _ _ _ Exec Mh)Gpre E Good L0 PL BO BA FL Nib(Yka input ctxt s0 k sys driver head D Root Path)Inp FP FB(YRR pre bs pl rows n bo arr tx log builder msg fence first JointPre))as Heap.
destruct(YhIu pre bs pl rows n bo arr tx log builder msg fence first ev a b New)as(BA0&BK0).
assert(LenLog:YpD en ev rec).
{ unfold YpD,Yl;rewrite(f_equal fst Same:memory en=memory pre);exact Log. }
assert(Cen:YaH en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (YhF pre en ev rec _(f_equal fst Same) (proj2(proj2 PreChain))))). }
assert(K:forall i,Yl en ev i=panSem.Word(Y8(memory pre)ev i)).
{ intros i;unfold Yl;rewrite(f_equal fst Same:memory en=memory pre);exact(Ybt pre ev i). }
destruct(YhIt input ctxt s0 k lower en mid ev rec tail root stack _ _ D U P Here Clock(K 168)(K 176)BA0 BK0 Cen N Men Aen Fr Sep St LenLog(Ygc3 false en mid ev rec(proj1 Men)Aen Fr Sep St LenLog Logic.I Gen)Rows)as(ch&cr&ActC&CurC&Fc&LowC&GapC&AA&AK).
refine(YhIv pre mid bs pl rows n bo arr tx log builder msg fence first ev ch cr Heap(proj1(proj1(proj2 Gpre))) (proj2(proj2 New))ActC CurC Fc LowC GapC AA AK _).
destruct Post as(e&c&S0).
exists e,c;exact(Yrh t mid e c(eq_sym(eq_trans(End value Ret)Out))S0).
Qed.
End Qbyb.
Module Qbyc.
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
Import QEg QY2 Qjo QgL QbfW Qbni Qbkj Qhc Qfg Qyu QFj QbNw QDp QbWT QE4 Qas QT Qan Qvx QaF Qbj QaE Qa9 Qai QJ Qab QN Qdf QG Qay Qae Qba.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhIx input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun x:S=>Yof s x bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(Yh guestFn_start_child)en ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yj d=Yj s ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->Ycj en bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->reached root a site en ->globals en=globals a|+ (strlit "scratch_ptr",ValWord m) ->scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->creation_trace en ca z ->Yj t=Yj z ->storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->storage_layout boot t bs pl rows n bo arr tx log buf address msg fence first lo kb/\Step t.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After Reach Gl Low Outside Trace End Stored Old.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall ws item L,Ych a ws bs ->Yhi bs pl bo tx log msg fence L item ->YbL a bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->YbS a ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\ YbS t ws item kb bs pl rows n bo arr tx log builder msg fence first/\Ych t ws bs).
{ intros ws item L Placed Gap Ra Ca.
pose proof Stored as(w&q&_&Work&_&_&_&C&_).
destruct(live_cache_unique a ws item w q(proj1 Ca)(proj1 C))as(-> & ->).
destruct(Ylq a ws bs item(proj1 Ca)Placed)as(Base&Span).
pose proof(YbJ _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(Ygyp input ctxt initial k sys d en z ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock(YjO boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Tables K Floor Order High After Work Base Span Gap _ _ Trace)as Result.
- pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YxE a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+constructor;[exact H|unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(Yy1 ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Outside;lia.
- destruct Result as(Rz&Cz&Band).
refine(conj(YcX z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End Rz) (conj(YcT z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Cz)_)).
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
End Qbyc.
Module Qbyd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi Qbc9 QW6 QUx Qbbr Q7I QbcB QFa QbwZ QDp QbWT Qas QT QU Qky QbW Qao QaE QaY QQ Qac QJ Qab Qaj Qbu Qadw QaQ QN Qa6.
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
Theorem YhIy(start x t:S)ev rec ca kb:let a:=(ev+n2w 112)%w in mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya x(strlit "contract_address")ca ->Yx5 x(Y8(memory x)ev 168)ca ->Live ev rec a x ->evaluate(YuG,x)=(None,t) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga)Write Layout.
destruct(YkM x ev rec 112 Fr Gap(proj1(proj2 Wa))eq_refl)as(_&_&_&_&Cell).
unfold YuG in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")Yo3 p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as<-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[Yo3 extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look]. }
exact(YjO start z(set_locals(locals x)z)bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl(YhFY start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a Yo3 p l sh _ M Fr Gap Cls Before After Lx Bf Ga Cell Enter Body I(ex_intro _ ca(conj Arg Safe))Layout)).
Qed.
Definition YhIz(start:S)kb(post last:S)ev rec ca o:Prop:=exists u w final,reached after_sender post Yhs u/\Yj u=Yj post/\ evaluate(YuG,u)=(None,w) /\reached after_sender post YgYU w/\ Ya w(strlit "contract_address")ca/\Live ev rec(ev+n2w 112)%w w/\ storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb/\ record_words post w rec/\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\ (exists owns,Y7 w bs tx msg fence first owns/\owns ca 24) /\ evaluate(YgYU,w)=(o,final) /\Yj last=Yj final.
Theorem YhJ0(start:S)kb(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya post(strlit "contract_address")ca ->Yx5 post(Y8(memory post)ev 168)ca ->Live ev rec(ev+n2w 112)%w post -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) -> (exists owns,Y7 post bs tx msg fence first owns/\owns ca 24) ->storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgYJ post last o ->YhIz start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Warm.
destruct(YgYY s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o M Fr Gap St Before After Key Safe L Flow Own Warm)as(u&w&final&At&Eq&Call&Site&Kw&Lw&Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YkM s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya in Kw;rewrite(Yig _ _ _ _ Call)in Kw;exact Kw).
assert(SafeU:Yx5 u(Y8(memory u)ev 168)ca).
{ change(Yx5(Yj u)(Y8(memory(Yj u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u Fr Gap Cls Before After(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
exact(YhIy start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call(YjO start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)).
Qed.
End Loss.
End Qbyd.
Module Qbye.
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
Import QCi QbcC QW6 Qbyd Qfg Qbbr Qyu Q7I QbcB QbcQ QbnY QbmS QDp QE4 Qas QT QU Qe0 QbW Qan Qao QaE QQ Qa9 QYK Qac Qai QJ Qab QY QaQ QN QG Qa6.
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
Definition YhJ1(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YU6 v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\ storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q ->memory v q=memory post q) /\ (exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YU6,v)=(o,final) /\Yj last=Yj final.
Theorem YhJ2 input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhIz s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->YhJ1 start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(u&w&fin&_&_&_&At&Key&L&LayoutX&_&High& (owns&R&Own) &Run&Exit).
destruct(YgYa w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(YkM s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YgYv input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(YhO w en bs tx msg fence first owns eq_refl R)Own))Le Read)as((more&Rz&Oz) &Lz&Keep).
exists v,final;refine(conj(reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq w ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:Yr8 en z ws bs).
{ exact(YgyL ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work(ex_intro _ owns(conj(YhO w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhn w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(YcS s ev rec St)Q))).
- exists more;exact(conj(YhO z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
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
Import alignment.
Import QbcS QFV QW6 Qbye QGM Qbbt Q7I Qbmv QI2 QDp Qas QZ QU Qao Q62 QaE QQ Qjh Qac QJ Qab QY QaQ QN.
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
Lemma YhJ3 x z ev:YH ev ->gas_step x z ev ->refund_path x z.
Proof.
intros Fr(G&D&B&W).
refine(refund_memory x z(conj G(conj D(conj B _)))).
intros a A;apply W;intros i I;apply Yq3;[exact Fr|cbn in I;lia|lia].
Qed.
Definition YhJ4(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YHi v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl v ev i=Yl post ev i) /\ (exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YHi,v)=(o,final) /\Yj last=Yj final.
Theorem YhJ5 start kb post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhJ1 s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl v ev i=Yl post ev i) /\YwW ev rec v last/\refund_path v last) \/YhJ4 start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&Lv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgZB ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YSO post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:YwW ev rec v final).
{ refine(YgXJ ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Ykh List.In]in*;tauto. }
split;[|exact(refund_trans v final last(YhJ3 v final ev Fr(conj G(conj D(conj B W))))(YC7 final last Exit))].
exact(YxD ev rec v final last Back(YLd ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YgYz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YSO post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(Y0u start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhJ3 v u ev Fr Move)Lv)as StoredU.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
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
Import QCi QbaF Qfg Qyu Q7I QbcB QbcX QbmX QDp QE4 Qas QT QU Qan Qao Qah QaE QQ Qa9 QYK Qac Qai QJ QaV Qab Qaj Qfn QY QaQ QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition deploy_checks:=match Yh guestFn_account_deployable with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YhJ6 input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->exists x last,reached(Yh guestFn_account_deployable)en deploy_checks x/\Ya x(strlit "addr")target/\ Held x/\C x/\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\ evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yj z=Yj last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YlG o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(YgZN input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys(reached_trans _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al(ex_intro _ owns(conj(YhO en e bs tx msg fence first owns eq_refl R)Own))Le Get)as((more&Rm&Om) &Lm&High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(YhO mid x bs tx msg fence first more eq_refl Rm)Om).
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
destruct(YWy e bs tx msg fence first target(ex_intro _ owns(conj(YhO en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk&Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaP _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
pose proof(Ygw4 input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.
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
Import QCi QbcS QFV QW6 Qbyf Qbyg QbcZ Qbbr Q7I QbcB QDp QbWT Qas QZ QT QU Qky QbW Qan Qao QaE QQ Qa9 QYK Qac Qai QJ Qab QY QaQ QN QG Qa6.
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
Definition YhJ7(start:S)kb(post last:S)ev rec ca o:Prop:=exists x exit z v final,reached after_sender post deploy_checks x/\Ya x(strlit "addr")ca/\ Live ev rec(ev+n2w 112)%w x/\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl x ev i=Yl post ev i) /\ (exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) /\ evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\ Yj z=Yj exit/\reached after_sender post gc_t2 z/\ Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\ evaluate(gc_t2,z)=(o,final) /\Yj last=Yj final.
Theorem YhJ8 input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhJ4 s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->YhJ7 start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(w&fin&At&Key&L&Stored&Rec&Fields& (owns&R&Own) &Run&Exit).
destruct(YgZQ w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YkM s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YhJ6 input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(QbWT.YjO start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored) (ex_intro _ owns(conj(YhO w en bs tx msg fence first owns eq_refl R)Own))Le Read)as(x&exit&SiteX&KeyX&Held&Lx&StoredX&Keep&Rest&Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YSO w x x ev rec Fr Gap Keep Self)as(Rx&Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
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
Import QCi QbcS QFV QW6 QbaF Qbyh Qbcg Qbna Qfg Qbbr Qyu Q7I QbcB Qbck QbmS QDp Qbcn QE4 Qas QZ QT QU Qky QbW Qan Qao QaE QQ QYK Qac Qai QJ Qab Qaj QY QaQ QN QG Qa6.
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
Definition YhJ9(start:S)kb(post last:S)ev rec ca o:Prop:=exists z v final,reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\ FLOOKUP(locals z)(strlit "deployable")=Some v/\ Live ev rec(ev+n2w 112)%w z/\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl z ev i=Yl post ev i) /\ (exists owns,Y7 z bs tx msg fence first owns/\owns ca 24) /\ evaluate(gc_t2,z)=(o,final) /\Yj last=Yj final.
Theorem YhJA input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->aligned 3 ca ->YhJ7 s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->YhJ9 start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al(x&exit&z&v&final&At&Key&L&Stored&Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End).
destruct(YkM s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q0&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q0(proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>Y7 u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u/\Hold u/\Yr8 x u ws bs/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yj b=Yj a ->Ok a ->Ok b).
{ intros a b E(I&H&Band&Keep).
refine(conj(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I) (conj(YhO a b _ _ _ _ _ _ E H)(conj _ _))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl)))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YgZy _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm&Rm&Bm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YWy m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
pose proof(YgyW ws m y ca r bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q))))).
destruct(Move y a Ea Oy)as(La&Ra&Ba&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)as(Held&Hb&Lb).
pose proof(YgyV ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q)))))). }
destruct(Move exit z Ez Result)as(Lz&Rz&Bz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YSO x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- pose proof Lz as((_& ((R1&C1) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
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
Import QbdE QCi QbdK QbnU QbdJ QB4 Qbwv QbeM QbdD Qfg Qyu QbWk Q7I QPb Qbcq Qbfx QdA QFa QVX Qbmv QI2 QbYd QbYe QSu QN5 QbwZ QDp QbWT QE4 Qas QZ QT Qag QkX Qaw QdZ QbW Qan QaF Qao QbE Qah QaE Qfs QbEx Qcr Q49 Qbn Qqh QdH Qml QQ Qa9 QfP Qac Qai Qaq QJ Qab Qaj QY QlY QN QG Qar.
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
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhJB input ctxt s0 k sys d lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yj h=Yj s ->evaluate(Qbcq.creation_cut early second,h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->YeR ev rec watch ->Ye9 ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->Live ev rec watch pre/\record_words s pre rec/\ storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(reached_trans _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
assert(Out:Ygb2 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(Ygb6 s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second Mh _ Floor YgbV YgbX).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yai _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yai _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb6;rewrite A,B;exact Scratch.
}
pose proof(YhG2 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSl x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyt _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzV x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ymq s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Y0u start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ylr s pre bs tx msg fence first ev rec a/\Extra pre) /\Yae pre ev/\YZ pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(Yga6 s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h early second Mh _ Pair h r pre(reached_root _ _)_ Run Flow).
2:{
split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(YjO start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyt _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC7 s h H));split;auto|].
exact(YP2 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z -> ((Ylr s z bs tx msg fence first ev rec a/\Extra z) /\Yae z ev/\YZ z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x/\YN q f args).
{ destruct early;[exact(YgX YNs _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeZ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(YgeD s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(Yghp s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body)as(Lz&W&_).
apply Join;[exact Lz|exact(Yrd s x z rec Rx W)|].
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
{ destruct(YgX YjF _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YhFX start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yrd s x z rec Rx(Y6w start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YY3 start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y6i _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yq4 s x z ev msg Saved(conj Low High))).
- exact(proj2(YGO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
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
Import QCi QB4 Qbyj Qbbr Q7I QPb Qbfu QFa QbYl Q8s QbYd QSu QDp QbdT Qbdi Qas QZ QT QdZ QbW QdU Qan QaF Qao QbN QbE QaE Qfs Qbn Qml Qa9 Qbz Qai QJ Qab QN QG Qae Qar Qa6.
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
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhJC input ctxt s0 k sys d lower h pre second r ev rec kb tail root stack l hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yj h=Yj s ->evaluate(creation_prefix second,h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->YaH s ev rec tail ->Yn s hp ->w2n hp<=scratchStart ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Ye2 bs tx msg fence first s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\YBT s pre ev rec/\ Ye2 bs tx msg fence first pre/\ storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow Before After Buf Arena Fr Gap St Nest Xs Chain Hp Hi LayoutTick Init Seed Old.
pose proof(proj1 Old ev(proj1 Chain))as Target.
destruct Init as(a0&b0&Linked).
pose proof(ex_intro _ a0(ex_intro _ b0 Linked):YkB s bs pl rows n bo arr tx log builder msg fence first ev)as Init.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->YeR ev rec' watch ->Ye9 ev rec' watch ->cellP s ev rec' watch(memory s watch) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre/\ QFa.record_words s pre rec' /\storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros rec' watch Gap' Cls Hand Cell.
exact(YhJB s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow Before After Buf Arena Fr Gap' (proj1 Cell)Cls Hand Cell LayoutTick Init Seed Target). }
destruct(YkM s ev rec 112 Fr Gap(proj1 Xs)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre&Keep&LayoutPre).
pose proof LivePre as(((Pres&Stack&_&Slot) & (Data&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_).
assert(Ok:YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
pose proof(YgcU s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yl pre msg i=Yl s msg i).
{ intros i[<-|I];[exact Msg|].
refine(YXu s pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
refine(conj LivePre(conj Keep(conj Up(conj _ LayoutPre)))).
refine(Yghg s pre ev rec tail root stack bs tx msg fence first Chain Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y4D _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
Qed.
End Setup.
End Qbyk.
Module Qbyl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QT Qa4 QaH Qbz Qbd QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
End Qbyl.
Module Qbym.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QhU QY2 Qyu QbNE QDp QbWT Qas QT Qag QU QbF9 Qf6 QaF Qfo QaE QaU QbF6 QQ Qbd Qaz Qb5 Qcn QJ Qab Qaj QsB QgH QN Qap Qad.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhJD(start s u:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) -> (forall h t r,reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->(forall v,r=Some(panSem.Return v) ->Yj u=Yj t) ->Q t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycr t)) ->Q u.
Proof.
intros Q M Before After K Fetch Call Step.
destruct(YaB YE Yz s)as(j&W).
pose proof(YiG _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(Yg2 s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYD _ s _ z op rv C Cen Hop DL Run)|exact(YfXv _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(YjO start t(set_locals(locals s)z)bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYE _ s _ z op exn C Cen Hop DL Run)|exact(YfXw _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout&Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YI _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YjO start t entry bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin Layout)as(ws&item&items&Work&PW&Placed&Loc&Cache&Sep&Rows).
destruct(YiI t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev&Cur&Empty&_).
destruct(Yux entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
apply(YjO start last u bs pl rows n bo arr tx log buf address msg fence first lo kb Before After End).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Sep _)))))).
+apply(Yhn entry last ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Words;change(w2n Yy)with scratchStart in Max;lia.
+refine(Yy1 ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first entry last _ _ D B _ Cache).
*intros key J0;apply Keys;apply in_or_app;now left.
*exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
*intros q Bound;apply Words;lia.
+apply(YfvO bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items Before After entry last(Yh guestFn_frame_exception)_ Rows Exec).
*intros key In;apply Keys;apply in_or_app;now left.
*intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _((Yh guestFn_frame_exception),entry)(proj1 Mz)_ _ _ Exec);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
*intros q Bound;apply Words;lia.
Qed.
End Qbym.
Module Qbyn.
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
Import QCi Qnd Qbc5 QB4 QXM Qbyj Qbyk Qb8R Qbym QbWX Qbbr Q7I QPb Qbcq QbgF Qbfu QFa QDp QbWT QbdT QRA Qas QT Qky QbW Qan QaF QbK Qao QaG Qfo Qzy QaE QaU Qos Q49 Qml QaM QQ QaH Qbd Qac Qai Qb5 Qcn QJ Qab Qaj QY QN QG Qay Qa6 QdA Q19 Qbz QbN QbTj Qbms.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhJE(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaC s ev rec ->YcC bs tx msg fence first s ev ->YpD s ev rec -> (exists tail root stack,YaH s ev rec tail/\nested_frames root stack((ev,rec)::tail)) -> (forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yj pre=Yj en ->caller_path YjF(YDn second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbU ls rt ->reached(creation_body second)h YbU en ->Y3p u en mid y r ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YBT s pre ev rec ->Ye2 bs tx msg fence first pre ->Q pre ->evaluate(YbU,en)=(o,mid) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygin en mid ev bs tx msg fence first o ->Q y/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycr y).
Theorem YhJF op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Ysd msg tx s ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->YhJE start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old Layout Good SP Next.
pose proof Old as(Target0&Marks&_).
destruct(Ygx5 start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhJD start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb Ms Before After ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yh(Yax op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):YkB s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkO bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Ms).
pose proof(YhJC s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
destruct(YRy h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_&St&_) &_) &_) &_&_&_&Y).
split;[exact Y|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAD _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yj pre=Yj en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Yog bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbU,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj y=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgY6 en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
split;[exact(YjO start pre y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Y LP)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(YiI pre y ev rec(f_equal(@Yx _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YkM s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.YdC in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhJB s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E) (YQK _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow _).
change(w2n hp<=scratchStart)in Hi.
exact(Ygio en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qbyn.
Module Qbyo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf3 Qbyi QbcS QFV QW6 Qbyf Qy3 Q7I QdA Qbmv QDp Qas QZ QT QU Qao QaE QQ Qac QJ Qab QY QaQ QN.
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
Definition YhJG(start:S)kb(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yh guestFn_increment_nonce)en/\ Ya en(strlit "addr")addr/\Yct bs tx msg fence first en addr/\ Live ev rec(ev+n2w 112)%w en/\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl en ev i=Yl post ev i) /\ (exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\ evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\ Yj after=Yj fin/\Ya after(strlit "contract_address")ca/\ Ya after(strlit "sender_address")addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem YhJH start kb(x z last:S)ls rt val addr ev rec ca o:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Yct bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhJ9 s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->YhJG start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&v&final&At&CA&Val&L&Stored&Rec&Fields& (owns&R&Own) &Run&End).
pose proof(Ygfv x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(Ygfy u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G) (conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D) (conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YgYz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(YSO p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
pose proof(Y0u start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhJ3 p en ev Fr G)Stored)as Storage.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ymo bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj Storage(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own)) (conj Body(conj Out(conj _(conj _(conj(reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End Qbyo.
Module Qbyp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI QCi Qbdp Qbc8 QgL Qfg Qbbr Qyu QFG Q7I QbcB QbgL QdA QbmX QbmS QDp QE4 Qas QT QU Qky QbW Qan Qao Qah QaE Qgo QQ Qa9 Qjh Qai QJ QaV Qab QY Qnl QN QG Qa6.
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
Theorem YhJI input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in reached QG.entry_call start main sys ->reached main sys YbU en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yj pre=Yj en ->Live ev rec a pre ->YJP en x ev ->reached YbU en(Yh guestFn_get_account)g ->Ya g(strlit "addr")target ->Yct bs tx msg fence first en target ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post.
pose proof(proj1(Ygj2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls z val target D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_& ((Rz&Cz) &_) &_) &_).
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YJP pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YJP;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en), (f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(Ygcs s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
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
enough(Band:Yr8 g z ws bs).
{ intros q0 Low0 High0;change(memory z q0=memory pre q0).
rewrite(Band q0 ltac:(lia)High0).
apply(proj2(proj2(proj2 Frame)));intros i I;apply Yq3;[exact Fr|cbn in I;lia|lia]. }
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yem g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YpT g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygr g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Ygvx input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Run(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Addr Low End(proj1(proj1 Ix))).
+assert(Key:Ycj g bs tx msg fence first target).
{ refine(Yci en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yje en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Yq3;[exact Fr|cbn in I;lia|lia]. }
destruct(YlY g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Ygw4 input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first target val D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
Qed.
End Loss.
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
Import Qjo QgL Qbkz Qbkj Qhc Qfg Qyu Q7I QdA QbNw QDp Q1B Qro QE4 Qas QT QEd QU Qvx QaF Qao Qzm QaE QQ Qa9 QJ QY QN QG Qay.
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
Theorem YhJJ input ctxt s0 k d kb ev rec(u t:S)v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)u ->mapped start ->w2n(YD bs)+64<=w2n log ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Yct bs tx msg fence first u addr ->Live ev rec(ev+n2w 112)%w u ->evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yof s t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run.
destruct LiveU as(((_&Stack&_) & ((Rows&Cache) &_) & ((Ix&_) &Fields&Links) &_) &_).
destruct Layout as(ws&item&L&Work&PW&Placed&LL&Cx&Sep&Seed).
destruct Stored as(w&q&items&_&_&Pu&_&Cu&_).
destruct(live_cache_unique u ws item w q(proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(Y6F u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)as((RM&Index&Floor&All) &J).
pose proof At as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(Yk2 input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
assert(Kind:Yos tx addr \/Ycj u bs tx msg fence first addr).
{ destruct Key as[[Older|Upper]|Made];[left;left;lia|left;right;exact Upper|now right]. }
destruct(Ygxq u t bs pl rows n bo arr tx log builder msg fence first v addr M RM Index Floor All Order K Before After J Cap Arg Kind Run)as(_&_&_&_&_&_&Band).
assert(Step:forall w q labels,Ych s w bs ->QbNw.Yhi bs pl bo tx log msg fence labels q ->Qvx.YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels ->YbS s w q kb bs pl rows n bo arr tx log builder msg fence first ->Qvx.YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels/\ YbS t w q kb bs pl rows n bo arr tx log builder msg fence first).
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
Import QjI Qlz QCi QgL QzY QTy QbcW Qfg Qbbr Qbf6 Qyu QFG Q7I QbcB QdA Qb3 QbcX QbmX QbgK QbmS QDp QE4 Qas QT QU QbW Qan Qao Qah QaE Qgo QQ Qa9 QYK Qai QJ QaV Qab Qaj QY QaQ QN Qkl QG Qae Qa6.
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
Theorem YhJK input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in reached QG.entry_call start main sys ->reached main sys nonce x ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->mapped x ->Ya x(strlit "addr")addr ->Yct bs tx msg fence first x addr ->Live ev rec a x ->(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->exists u last v,reached nonce x(Yh guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\ Yct bs tx msg fence first u addr/\Live ev rec a u/\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\(exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\ (forall q,w2n rec<=w2n q ->memory u q=memory x q) /\ evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yj t=Yj last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns&R&Own)Run.
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->Yj g=Yj x ->Ya g(strlit "addr")addr ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Live ev rec a z/\Yfm g z bs tx msg fence first/\ forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(Yci x g bs tx msg fence first addr(Ya4 x g _ _ _ _ _ E)Mode)as Key.
destruct(YgZN input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_&Lz&High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg&St&_) & (_&aa&ak&Linked) & (Ix&Fields&_) &_) &_).
destruct(YlY g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk&Bk).
destruct(Yfq g ev rec St)as(sp&Sp&Low&Cap).
destruct(Ygj1 input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_&_&_&_&Preserve&_).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:Yem g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpT g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(YgRy input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaP _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Reads).
destruct(Ygr g bs tx addr Reads KeyArg)as(Kp&Kb).
exact(Y9u input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(Ygg2 x t rv addr M Arg _ Run)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&Key&Out&Edit&End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid&Preserve&High).
destruct(YgZM s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(YhO x g bs tx msg fence first owns E R))as(more&Rz&Ext).
assert(KeyU:Yct bs tx msg fence first u addr).
{ apply(YgL z u _ _ _ _ _ addr Keep).
apply(Ymo bs tx msg fence first g z addr Preserve).
exact(YgL x g _ _ _ _ _ addr(Ya4 x g _ _ _ _ _ E)Mode). }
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
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_&_& (Ix&_) &_) &_).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
enough(Band:Yr8 g z ws bs)by exact(Band q0 ltac:(lia)High0).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yem g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(YpT g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(Ygr g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Ygvx input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Get(N.le_trans _ _ _ Time T)Work Floor addr Kp Kb Addr Low Top(proj1(proj1 Ix))).
+pose proof(Yci x g bs tx msg fence first addr(Ya4 x g _ _ _ _ _ E)Mode)as Held.
destruct(YlY g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Ygw4 input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))))).
destruct(Yfq s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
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
Import QLN QCT QW6 Qbyo Qbkj Qbkk QzY Qy3 Qbyq Qbyr QNq Q7I QbgM QdA Qb3 QDp QbWT Qas QZ QT QU QbW Qan QaF Qaa Qao QaE QQ Qa9 Qac Qai QJ Qab Qaj QY QaQ QN Qkl Qdf QG Qay.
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
Definition YhJL(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl u ev i=Yl post ev i) /\ (exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ YaC after ev rec/\ storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yof s after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q ->memory after q=memory u q) /\ Yn9 u after bs tx msg fence first/\ Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\ Yct bs tx msg fence first after addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem YhJM input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped start ->w2n(YD bs)+64<=w2n log ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->YhJG s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->exists hit,YhJL start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Stored&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(YhJK s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca D Sys(reached_trans _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run)as(u&t&v&At&A&KeyU&Lu&StoredU& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(YhJJ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT&Step).
destruct(Ygj4 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(Yfc u t after bs tx msg fence first Keep(Ya4 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yef t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(YeB t after ev rec Data St)|].
split;[exact(YjO start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(YgsP s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QNq.YlS(Yj t)(Yj after));rewrite E;repeat split;intros;reflexivity. }
split.
*destruct(Yfq s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(YgV t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yl st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgL u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End Qbys.
Module Qbyt.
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
Import Qbf8 QbnW Qbyi Qbcs QbdO QXM Qbyn QbdQ QgL Qbye Qbyf QbfL Qbyo QbnX Qbyp QbdS Qbyd Qbyh Qbkj Q19 Qy3 Qbys QbgL QdA Qbmv QDp Qas QZ QT QU Qaw Qhw QbW Qv8 Qan QaF Qaa QbK Qao QbN QaG Qfo QaE QaU QbEx Qcr Qbn QQ Qa9 Qbz Qbd Qac Qai Qb5 QJ Qab QY QN Qdf QG Qay Qio.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhJN(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec after stop o ca sender,Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->YggY y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaC after ev rec ->Ybu after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Yct bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Ycj after bs tx msg fence first ca ->YpD after ev rec ->Yl after ev 216=panSem.Word(n2w 0) -> (exists tail root stack,YaH after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Q after ->Yof s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->Q y/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycr y).
Theorem YhJO op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->YhJN start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhJE start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold YhJE.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit).
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YhJI s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
destruct(Ygj2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(YgyJ _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund&Steps)|Warm].
- assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YgyK u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St&Back).
split;[exact(Y0u start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Fresh)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(YgaC h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Ydf prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start _ Yz M Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb6 h Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(Ygbl h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(Ygbp h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(YhJ2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow(YhJ0 s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o Mp Fr Sep Stack Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm))as Alive.
destruct(YhJ5 s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o Mp Fr Sep Before After Flow Alive)as[(v&Lv&Sv&Rec&Handles&Reject&Path)|Deploy].
{ assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YgyK u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St&Back).
split;[exact(Y0u start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Sv)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:Yct bs tx msg fence first s addr).
{ destruct Target as(pm0&addr0&P0&A0&K0&Loc).
destruct Key as(_&pm&Ptr&MsgAt).
pose proof Live as(((_&_&_&Slot) &_&_&Msg&High) &_).
unfold Yl in P0,A0,Slot,Ptr,MsgAt.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
assert(F:Yl pre pm0 32=Yl s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yl in F;rewrite F,A0 in MsgAt;now injection MsgAt as<-. }
pose proof(YhJ8 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Deploy)as Checks.
pose proof(YhJA s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Before After Layout Mp Fr Sep Stack Align Checks)as Collision.
pose proof(YhJH s bs pl rows n bo arr tx log buf address msg fence first lo start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YhJM s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last s ca o D Sys Site(reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce)as(hit&entry&after&stop&sender&LiveU&Band&Slots&Held&Tables&St&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(Ygg4 after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(YgyI after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YgyK u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy&Back).
split;[exact(Y0u start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Stored)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgU8 prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yl after ev i=Yl entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(Ygga _ _ _ _ _ _ _ Out Body(eq_trans Exit Final)) (reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YUn _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(Ygbr _ _ _(proj1 Me)_ _ Caller).
*unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(Yqt s after ev rec _ _(proj2(proj2 Chain)) (proj1(YqG _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yo by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End Qbyt.
Module Qbyu.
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
Import QgL QbfD Qbfp Qbyc Qbnf Qbyt QHA QbfW Qblx Qbkj QzY Q19 QdA QDp QbWT Qas QZ Qhh QT QU QbW Qan QaF Qaa QbK Qao Qbj QbN QEK QaE QQ Qa9 Qbz Qac Qai QzQ QJ QaV Qaj QY Qnl QN Qkl Qdf QG Qay Qba.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhJP(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached Yz s Yfj z/\evaluate(Yfj,z)=(Some(panSem.Return v),last) /\ mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ YiW z(strlit "csnap"::YfT) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yl z m 16=panSem.Word sender/\Yl z m 32=panSem.Word ca/\ Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yct bs tx msg fence first z sender/\Ycj z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ scratchStart<=w2n rec/\YaC a ev rec/\YaC z ev rec/\ YpD a ev rec/\Yl a ev 216=panSem.Word(n2w 0) /\ (exists tail root stack,YaH a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\ storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yof s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start last bs pl rows n bo arr tx log buf address msg fence first lo kb.
Theorem YhJQ op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->YhJP start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhJN start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold YhJN.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(Ygym a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(Yggj a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(Ygh3 en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(Yguj input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhIx input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
destruct(Yfq a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(YghM a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
destruct(YggK en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(YjO start z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Sz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(YeB z y ev rec(f_equal(@Yx _)E)Ready))))). }
split;[|intros;destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];congruence].
refine(YjO start last y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_trans Back Exit)_).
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
split;[unfold Yl;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yl;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgL a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yje a en bs tx msg fence first owns R(YbJ _ _ _ _ NextA) (reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qbyu.
Module QJM.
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
Import QCT Qbnd Qbne QHh Qbyu Qbff QHj Qbfe Qbkj Qbkk QzY Qfg QbWX Qyu Qxj QbgP QdA Qb3 QbmS QDp QbnL QE4 Qas QZ QT Qag Qan QaF Qaa QbK Qbj QaE QQ Qjv Qai Qb5 QJ QaV Qab QY QN QG Qae Qba Qar.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YZB:forallb(fun k=>forallb(Qag.entry_ok k Yd21)(functions guestAst) &&Qag.keeps_key k Yd21(Yh guestFn_frame_open))Yrt=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
Theorem YhJR input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycr s ->YhJP boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
unfold YhJP.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YghC Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZA input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWX op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YNV bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWW op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Yn9 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya4 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yl;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Yct bs tx msg fence first entry sender).
{ exact(YgL z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key Yrt ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)YZB key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:Yof s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Ygxu s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al(conj(N.le_refl _)Lim) (eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
pose proof(Ygyl z bs pl rows n bo arr tx log s buf address lo kb msg fence first sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(Last:Yof s last bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(YgsP s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final last _ Final).
refine(conj(f_equal snd End)(conj _(conj _ _))).
- rewrite Dl,Df,(YbJ _ _ _ _ At);exact(YbJ _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst End:memory last=memory final). }
destruct(Y9Z s bs pl rows n bo arr tx log buf address msg fence first lo boot parent kb Layout Good E0)as(w&q&list0&P0&G0&F0&C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid&CacheMid).
destruct Stored as(ws&item&L&Work&PW&Placed&Loc&Prefix&_).
destruct(live_cache_unique z ws item w q(proj1 Prefix) (proj1(proj2(Prior w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;refine(conj Work(conj PW(conj _(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
apply(Yhn z last ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
destruct(Ylq z ws bs item(proj1 Prefix)Placed)as(Bot&Top).
assert(Name:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite Keys by(cbn[Yrt List.In];auto 8).
destruct Prefix as((_&_&_&_&_&N0&_) &_);exact N0. }
assert(Band0:Yr8 z entry ws bs).
{ intros q I Jq;apply Lower.
pose proof(proj1 Tbl)as(hp1&old1&fresh1&warm1&_&_&Lim1&BT&TF&FM&MF&FH&_).
change(w2n hp1<=scratchStart)in Lim1;lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log builder msg fence first ws sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Bot Top Work(proj1 Work)Name Band0 Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as(_&Band).
intros q I Jq;rewrite(f_equal fst End:memory last=memory final);apply Band;lia.
Qed.
End QJM.
Module Qbyv.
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
Import QT QN Qae Qad Qcr QaD QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qc7 Qak ProtectedGlobal QaM QaA.
Import extra.
Import Parameters.
Import Qar Qx6 Qak Qab Qaf Qcx QH4 QaxL QjP QRl QYJ QaxM.
  Theorem YhJS {F}(s t:state 64 F)ret:mapped s ->YZ s ->evaluate(Yh guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->exists key hp,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals t)Yeu=Some(ValWord key) /\Yn t hp/\ w2n hp=w2n key+128.
Proof.
intros M A Run;destruct YeIu as(Checked&Good).
destruct(YeIr _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u&last&Path&At&_&Tail).
destruct(Ykr _ _ _ _ _ Path _ _ Tail)as(z&Same&Exit);rewrite Run in Same;injection Same as<-.
destruct(YfM _ _ _ _ _ Path)as(c&Prefix&SameGlobals).
destruct(Yag8 YAe YJO _[]Good s c None M A(fun k I=>False_rect _ I)Prefix Logic.I)as(key&fp&sp& (H&_) &Base&Limit&_&_&_&Al&_).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YaE(Ymg Yeu 32)_ u last ret eq_refl Tail)as(b&Key&Rest).
destruct(Ytr u b Yeu 32 key C H Limit eq_refl Key)as(Grow&High&_&G).
set(next:=Yab key(n2w 32))in*.
destruct(YaE(Ymg(strlit "pre_hdr_buf")96)_ b last ret eq_refl Rest)as(y&Header&End).
assert(P:Yn b next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Ytr b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' &High' &_&G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
exists key,(Yab next(n2w 96));refine(conj Base(conj Al(conj _(conj _ _))));[| |].
- change(FLOOKUP(globals(Yj t))Yeu=Some(ValWord key));rewrite Exit;change(FLOOKUP(globals y)Yeu=Some(ValWord key));rewrite G',G,!FLOOKUP_UPDATE;reflexivity.
- change(Yn(Yj t)(Yab next(n2w 96)));rewrite Exit;change(Yn y(Yab next(n2w 96)));unfold Yn;rewrite G',!FLOOKUP_UPDATE;reflexivity.
- apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
change(w2n key<=2952790016)in Limit.
pose proof(YcQB key 4 Al ltac:(change(dimword 64)with 18446744073709551616;lia))as First.
change(w2n next=w2n key+32)in First.
assert(Next:w2n next mod 8=0)by(rewrite First,N.add_mod by lia;rewrite Al;reflexivity).
pose proof(YcQB next 12 Next ltac:(change(dimword 64)with 18446744073709551616;lia))as Second.
change(w2n(Yab next(n2w 96))=w2n next+96)in Second;lia.
Qed.
Lemma YhJT {F}(s t:state 64 F):mapped s ->YZ s ->evaluate(YSK,s)=(None,t) ->exists key hp,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals t)Yeu=Some(ValWord key) /\Yn t hp/\w2n hp=w2n key+128.
Proof.
intros M A Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&z&Args&Look&Ev&_& ->).
assert(Fn:FLOOKUP Yi(strlit "evm_init")=Some([],(Yh guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YhJS(set_locals ls(dec_clock s))z v M A Ev)as(key&hp&B&Al&K&P&Range);exists key,hp;refine(conj B(conj Al(conj K(conj P _))));lia.
Qed.
End Qbyv.
Module Qbyw.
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
Import Qbr Qx6 QT QYJ Qav Qc7 QaxN Qbp QQ QJ QY QaxM QN QG QlJ Qae Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qb8T QbGr Qbyv.
Definition YhJU {F}(x u:state 64 F)p:=reached YFi x p u/\ exists key hdr hp,FLOOKUP(globals x)Yeu=Some(ValWord key) /\ FLOOKUP(globals x)header_key=Some(ValWord hdr) /\Yn x hp/\ w2n hdr+96<=w2n hp/\w2n hp=w2n key+128.
Lemma YhJV {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YSC Y3T a&&arena_check YAe a)xs=true ->mapped e ->YZ e ->YSC p=true ->reached(YRV xs)e p u ->let x:=YUl e(List.app xs[YSK])in reached(YRV xs)e YFi x/\YhJU x u p.
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(Yf04 YSK YFi e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
destruct(YhJT e t M A Run)as(kb&hp&_&_&B&Ptr&Eq).
destruct(Yfco e t M A Run)as(hdr&top&W&H&Bound).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
unfold YUl;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
split;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run)]|].
split;[exact R|exists kb,hdr,hp;split;[exact B|split;[exact W|split;[exact Ptr|lia]]]].
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(Yf04 a(YRV rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YI _ _ _ _ Run M)(Yv0 YAe YJO _ Good e mid None M A Run Logic.I)Mark R)as(Seen&End).
unfold YUl;cbn[List.app List.fold_left];rewrite Run;split;[|exact End].
eapply reached_trans;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run)]|exact Seen].
Qed.
Theorem YhJW {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YSC p=true ->reached QG.entry_call start p u ->reached QG.entry_call start YFi(Y77 start) /\YhJU(Y77 start)u p.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq YgB(YRV YeJ0))en p u)in Tail.
destruct(Yf04 YgB _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(YhJV YeJ0 mid u p ltac:(vm_compute;reflexivity)(YI _ _ _ _ Mem M)(Yy6 en mid M Base Mem)Mark Rest)as(Seen&End).
unfold Y77,YUl;fold en;cbn[List.fold_left];rewrite Mem;split;[|exact End].
eapply reached_trans;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact(seq_right_run _ _ _ _ Mem)]|exact Seen].
Qed.
End Qbyw.
Module Qbyx.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qt1 Qpa QT Qag QbG6 Qav Qan Qch QbI QkC QbG8 QQ Qfe Qfj QuP QaZ Qaf Qaq QJ QaS QlY QN QlJ Qvk Qgy Qae.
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
Import Qpa QT Qag Qaw Qav Qah Qc7 Qbp QQ Qaf Qaq QJ QaS QaxM QN QG QlJ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Definition YhJX(p:prog 64):=match p with|Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "fork_init") |_=>false end.
Example fork_prefix_marks:forallb(YaF YhJX Y3T)(functions guestAst)=true/\ forallb(YaF YhJX writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YhJY {F} p q(e u:state 64 F)target:YhJX(Seq p q)=false ->code e=Yi ->excludes_site YhJX Y3T p=true ->YhJX target=true ->reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros Skip C Check Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 fork_prefix_marks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Local Definition before_ripe:=fst(split_sequence 6 YFj).
Local Definition from_ripe:=snd(split_sequence 6 YFj).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "ripemd160_init")|_=>false end.
Local Example late_checks:forallb(YaF YhJX YRJ)(functions guestAst)=true/\ init_spine YhJX YRJ 6 YFj=true/\ init_spine YhJX YRJ 2 from_ripe=true/\ forallb(YaF ripe_mark writer_family)(functions guestAst)=true/\ forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)YYy=true/\ excludes_site YmI YmR after_blake=true/\ check_marks[]after_blake=true/\Yg5 after_blake=true/\ forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 Yqd)) && (snd gc<=?w2n YG))YYy=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Theorem YhJZ {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase -> (forall key span,In(key,span)YYy ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->YhJX p=true ->reached Yqd s p u ->exists hp,Yn u hp/\YHZ u(w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed&First&Next&Ripe&Keeps&NoInit&Marks&Pure&Old).
change(reached(Yh guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(YhJY YgB _ s u p eq_refl(proj1 M)eq_refl Mark Path)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M)as Ma.
destruct(YhJY Ynl _ a u p eq_refl(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YhJY YnR _ b u p eq_refl(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YbxI s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(YI _ _ _ _ Sponge Mb))as Cc.
destruct(YbdV _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d&Before&T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(YcRt 6 YFj c d Before)as ToD.
pose proof(YJ _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem&Early&Mk&Wr).
assert(Heap:YaK(w2n YG)(globals d)).
{ refine(YnQ YFj c(w2n YG)Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(YaU _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex. }
destruct Heap as(hd&Ptr&Low&High).
assert(Members:forall key span,In(key,span)YYy ->In(key,span)statT).
{ unfold YYy,statT;cbn[In];tauto. }
assert(Initial:YHZ d(w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K&Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 Yqd),s)=(None,d))by exact(join_none _ _ _ _ _ Mem(join_none _ _ _ _ _ Sha(join_none _ _ _ _ _ Sponge Before))).
rewrite(Yap _ _(YHI _ _(Members _ _ I)) (fst(split_sequence 9 Yqd),s) (proj1 M)K _ _ Run)in G;cbn[snd]in G;rewrite(Zero _ _ I)in G.
injection G as<-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(YbdV _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e&Both&Tail).
change(evaluate(Seq Yfaa(Seq Yfab panLang.Skip),d)=(None,e))in Both.
destruct(Ya2 _ _ _ _ Both)as(mid&R&Rest).
destruct(Ya2 _ _ _ _ Rest)as(last&B&Stop).
rewrite evaluate_eqn in Stop;injection Stop as<-.
destruct(Yfae d mid last hd CodeD Ptr High Initial R B)as(he&Pe& (_&Max) &Rooms).
pose proof(YJ from_ripe d CodeD _ _(YcRt 2 from_ripe d last Both))as Ce.
assert(End:YaK(w2n he)(globals u)).
{ refine(YnQ after_blake last(w2n he)Ce _ YhJX(proj2 fork_prefix_marks)Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(YaU _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp&Q&Le&_);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(Yai _ _(YHI _ _(Members _ _ I))after_blake last p u Ce(proj1(forallb_forall _ _)Keeps(key,span)I)Tail))in G.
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
Import QT Qag QbG6 Qaw Qah Qbp QlG QrX QbG8 QQ Qaf QJ QN QG Qvk Qae.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YhJa input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YFi u ->exists hp,Yn u hp/\YHZ u(w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in*.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(Yac _ _ _ D).
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)YYy ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold YYy in I;unfold statT;cbn[List.In]in*;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(YbfA key(n2w 0)guestAst _ _ false(fun Bad=>False_rect _(Bool.diff_false_true Bad))D(proj1(proj1(andb_true_iff _ _)Check))). }
destruct(YhJZ entry u YFi M Base Zero eq_refl Tail)as(q&Hq&Room).
exists q;auto.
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
Import Ast HostMemory.
Import alignment.
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import QT Qag QtE QbG6 Qaw Qah QbGr Qa7 Qbp QlG QQ Qaf QJ QN QG Qvk Qae Qeq Qby5 QaVG QaVk Qke.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example input_globals:root_keeps Yga=true/\root_keeps YnX=true/\ keeps_key Yib(sallow Yib)Yga=true/\keeps_key Yib(sallow Yib)YnX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qbyw Qbyx QBe Qgu QaxN QaxM.
Local Example stat_after_key:root_keeps YFi=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhJb input ctxt s0 k st pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH st ->YNJ start pl ->Yif start pl ->exists digits hdr,FLOOKUP(globals st)(strlit "u256_ws")=Some(ValWord digits) /\w2n digits+640<=w2n pl/\ FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n pl/\YHZ st(w2n pl).
Proof.
intros D start Site Key Dig.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac guestAst _ s0 D)as Base.
destruct(Ya5 _ _ _ _ Site)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Path:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YciR HostMemory _ start _ st _ M Path Tail eq_refl)as(d&c&At&Run&Suffix).
destruct(Yckk start d Yga M Base(YHh _ _ D)eq_refl At)as(dg&Hdg&GD&_).
destruct(YhJW start d Yga M Base eq_refl At)as(Reach&Visit&kb&hdr&hp&K&GH&Ptr&Limit&Size).
destruct(YhJa input ctxt s0 k _ D Reach)as(base3&H3&Rooms).
unfold Yn in Ptr,H3;rewrite Ptr in H3;injection H3 as<-.
pose proof(Key kb K)as Bound.
pose proof(Dig dg Hdg)as DigitBound.
pose proof(YJ _ _(proj1 M)_ _ Reach)as C0.
destruct input_globals as(G1&G2&D1&D2).
pose proof(YJ _ _(proj1 M)_ _ At)as CodeD.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)CodeD)as Cc.
assert(Keep:forall key span,List.In(key,span)statT ->FLOOKUP(globals st)key=FLOOKUP(globals(Y77 start))key).
{ intros key span Member.
unfold root_keeps in G1,G2;rewrite forallb_forall in G1,G2.
rewrite(proj2(Yai _ _(YHI _ _ Member)_ _ _ _ Cc(G2 _ Member)Suffix)).
rewrite(Yap _ _(YHI _ _ Member)(Yga,d)CodeD(G1 _ Member)_ _ Run).
pose proof stat_after_key as G3;unfold root_keeps in G3;rewrite forallb_forall in G3.
exact(proj2(Yai _ _(YHI _ _ Member)_ _ _ _ C0(G3 _ Member)Visit)). }
exists dg,hdr;refine(conj _(conj DigitBound(conj _(conj _ _)))).
- rewrite(proj2(Yai _ _ YeOn _ _ _ _ Cc D2 Suffix)).
rewrite(Yap _ _ YeOn(Yga,d)CodeD D1 _ _ Run);exact GD.
- rewrite(Keep header_key 96 ltac:(right;right;left;reflexivity));exact GH.
- lia.
- intros key span value I G.
rewrite(Keep key span ltac:(unfold statT;cbn[List.In]in I|-*;tauto))in G.
pose proof(Rooms key span value I G);lia.
Qed.
End Qbyy.
Module Qbyz.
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
Import Qdw QbGF QbGV QbBa QT QbGI Qag QtE Qcf QbG6 Qan Qao QbA QaW QaG QbGr QaP QbGu QMG QbGB Qbg QrX QaU QbGP QbGO QbGq QbGY QbGj QbFx QbG5 QbG1 Qf2 QZj Q8B QfZ QMf QdC Qko QbGJ Qaf Qaq QsE QJ QbGc QL6 QMW QY QN QbGC QG Qvk Qae Qcs Qwc.
Open Scope N_scope.
Local Opaque evaluate.
  Import Qbyy QBe Qgu.
Theorem YhJc input ctxt s0 k s head child bs hp a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue s ->reached prologue s YhR head ->YF head child ->YH child ->w2n YG<=w2n bs ->YNJ start bs ->Yif start bs ->Yn head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->evaluate(YhR,head)=(r,t) ->Yah r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Front Key Digits Ptr High Above Bound Run Flow.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbGB.quiet_after_init as(_&_&_&_&K).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Init).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Qdw.prologue_requires_initialization Site)as(q&st&Q&InitAt&Path).
pose proof(Yc3 Yea _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YhJb input ctxt s0 k st bs D InitAt Key Digits)as(ws&hdr&Dig&Fit&Header&Limit&Rooms).
pose proof(YJ _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YHZ head(w2n a)).
{ refine(YfaV _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(YJ _ _ C _ _ Root)as Code.
refine(YfEL head t r(Yja a(memory head a))Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(YfaD head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qcf.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qcf.bodyof name=Qf2.bodyof name)by(unfold Qcf.bodyof,Qf2.bodyof;reflexivity).
rewrite Alias in Enter|- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,reached(Qf2.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail)z ->exists hp',Yn z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(YeOi handler z name(w2n hp)y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YHZ handler(w2n a))by exact HeadRooms.
assert(Caller:reached QG.entry_call start p head)by exact(reached_trans _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:YNT p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeOg input ctxt s0 k p head D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qf2.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfaI head actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(YhR)head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(YeRg input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(YfaW head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YFa head h x pad)by exact RG.
assert(B:Qf2.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfaT head actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Yft(Qf2.bodyof b2R)handler a).
{ refine(Yfb3 head actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof b2R,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(YfbA name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yai _ _ YeOn _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,reached(Qf2.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yn z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0086.QbGu.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YfbN YfbR kzg_in head actual als art child a(proj1 kzg_check)YfbS M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(Yfbl head name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof name,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Yfbx head actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeOk input ctxt s0 k p head D Caller Mark)as(_&Layout).
exact(Yfc9 head actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YfcR head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfFA input ctxt s0 k p head D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p head) (call_child p head _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yai _ _(YHI _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(Yfcm head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold YlA;lia. }
assert(Full:Yft(Qf2.bodyof name)handler a).
{ refine(Yfb8 head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof name,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End Qbyz.
Module Qbz0.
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
Import Qas Qv8 Qlb QeG QN Qat Qae Qad Qb9D QzT QZ Qaa Qb2 QnO QdJ Qw1 QQ QaK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
  Lemma YhJd {F}(head x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped x ->Yn x hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs x ->be t=be x -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence -> (forall a,(w2n bs<=w2n a \/w2n YG<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory x a) ->Yl t pl 48=Yl x pl 48 ->Yl t pl 56=Yl x pl 56 ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem P48 P56(p&old&fresh&warm&Lay) (Pair& (Warm&Fields) &Early).
pose proof(Ydf x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[left;exact(YJm x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(Yt4 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(Yf2S x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia)After _ LK).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros[];apply Keys;cbn;tauto.
+intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+split.
*apply(Yr2 x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(Yih x t tx Fields);intros spec I;pose proof(YDe spec I).
unfold Yl;apply LK;right;left;unfold YC;rewrite Yo by lia;lia.
+intros a Hit;rewrite<-(Early a Hit).
destruct Hit as[Hit|(_&Bound&LowWord&_)];[|apply Mem;lia].
destruct Hit as[<-|[<-|[<-|[<-|[]]]]];[exact P48|exact P56| |];apply Mem;rewrite Yo by lia;lia.
Qed.
End Qbz0.
Module Qbz1.
Import QcY Qd1 Qb8V Qan.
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
Import QDp QE4 Qas Qv8 QaE Qlb QeG QN Qat Qae Qad Qb9D QzT QZ Qaa Qb2 QnO QdJ Qw1 QQ QaK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
Lemma YhJe {F}(head x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped x ->Yn x hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs x ->be t=be x -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory x a) -> (forall a,Yf0E head bs pl bo a ->memory t a=memory x a) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem Protect(p&old&fresh&warm&Lay) (Pair& (Warm&Fields) &Early).
pose proof(Ydf x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[exact(YJm x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(Yt4 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(Yf2S x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia)After _ LK).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros[];apply Keys;cbn;tauto.
+intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+split.
*apply(Yr2 x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(Yih x t tx Fields);intros spec I;pose proof(YDe spec I).
unfold Yl;apply LK;right;left;unfold YC;rewrite Yo by lia;lia.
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
Import QCi QbWk Q7I Qbcj QDp Qbci QE4 Qas Qan QaE Qno Qai QJ QaV QY Qkl QG QzT Qd3 Qah QbdX Q19 QZ QT Qag QQ0 Qaa Qao QQ Qbz Qac Qab QN Qb2 QeD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") ||bool_decide(key=strlit "ts")then YeX4 else YhP.
Local Example stable_keys:forallb(fun key=>forallb(Qag.entry_ok key(allowed key))(functions guestAst) &&keeps_key key(allowed key) (Yh guestFn_ws_storage_root_of))stable=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhJf(s t:S)r:mapped s ->evaluate((Yh guestFn_ws_storage_root_of),s)=(r,t) ->forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Run key I.
pose proof(proj1(forallb_forall _ _)stable_keys key I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yap _ _ Closed((Yh guestFn_ws_storage_root_of),s)(proj1 M)Checked _ _ Run).
Qed.
Import SourceSemantics Parameters.
Theorem YhJg head cell dir floor packet limit input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->C en ->evaluate(Yh guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->let Cat:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Cat en ->Cat z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout(((Regions&Cell) & ((Rows&Cache) &Links) &Tables&Target) &Buf&Ga)Run Cat PL O BA LowFloor FB SP NibOrder OriginHead Cen.
pose proof(proj1(proj1(proj1 Tables)))as RM.
destruct Layout as(ws&item&items&Work&_&Placed&_&Original&_).
pose proof(Ylq o ws bs item(proj1 Original)Placed)as(_&Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front&_&_&nib&Nib&Below).
pose proof(eq_trans(Yka input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(YaP _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(Yfq en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof RM as(hp&_&_&_&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(YgZp input ctxt s0 k en z lower pl hp nib sp rec ret D(reached_trans _ _ _ _ _ _ Sys Visit)U P ltac:(lia)H Al ltac:(lia)SP Now(NibOrder nib Nib)Run Low Cap Sp)as(stop&Out).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
destruct Out as[_ Ptr Align Span _ Dom Byte Mem _].
refine(YhJe head en z hp stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit M H Ptr Align Span Dom Byte(YhJf en z _ M Run)Before ltac:(lia)LowFloor O BA FB _ _ RM Cen).
- intros;apply Mem;lia.
- intros x[Early|(Small&BoundX&FrontX&_&Nx)].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Mem;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+destruct(YgZp input ctxt s0 k en z lower x hp nib sp rec ret D(reached_trans _ _ _ _ _ _ Sys Visit)U P ltac:(lia)H Al ltac:(lia)FrontX Now(Nx nib(eq_trans OriginHead Nib))Run Low Cap Sp)as(next&OutX).
destruct OutX as[_ _ _ _ _ _ _ Keep _];apply Keep;lia.
Qed.
End Qbz1.
Module Qbz2.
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
Import Qdw QbGF QbGV QbBa QT QbGI Qag QtE Qcf QbG6 Qan Qao QbA QaW QaG QbGr QaP QbGu QMG QbGB Qbg QrX QaU QbGP QbGO QbGq QbGY QbGj QbFx QbG5 QbG1 Qf2 QZj Q8B QfZ QMf QdC Qko QbGJ Qaf Qaq QsE QJ QbGc QL6 QMW QY QN QbGC QG Qvk Qae Qcs Qwc Qby0 Qby6.
Open Scope N_scope.
Local Opaque evaluate.
  Theorem YhJh input ctxt s0 k s head child bs hp a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue s ->reached prologue s YhR head ->YF head child ->YH child ->w2n YG<=w2n bs ->Y3M start bs ->Yn head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->evaluate(YhR,head)=(r,t) ->Yah r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Front Name Ptr High Above Bound Run Flow.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbGB.quiet_after_init as(_&_&_&_&K).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Init).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Qdw.prologue_requires_initialization Site)as(q&st&Q&InitAt&Path).
pose proof(Yc3 Yea _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YhID input ctxt s0 k st bs D InitAt Name)as(ws&hdr&Dig&Fit&Header&Limit&Rooms).
pose proof(YJ _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YHZ head(w2n a)).
{ refine(YfaV _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(YJ _ _ C _ _ Root)as Code.
refine(YfEL head t r(Yja a(memory head a))Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(YfaD head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qcf.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qcf.bodyof name=Qf2.bodyof name)by(unfold Qcf.bodyof,Qf2.bodyof;reflexivity).
rewrite Alias in Enter|- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,reached(Qf2.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail)z ->exists hp',Yn z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(YeOi handler z name(w2n hp)y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YHZ handler(w2n a))by exact HeadRooms.
assert(Caller:reached QG.entry_call start p head)by exact(reached_trans _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:YNT p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeOg input ctxt s0 k p head D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qf2.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfaI head actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(YhR)head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(YeRg input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(YfaW head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YFa head h x pad)by exact RG.
assert(B:Qf2.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfaT head actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Yft(Qf2.bodyof b2R)handler a).
{ refine(Yfb3 head actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof b2R,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(YfbA name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yai _ _ YeOn _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,reached(Qf2.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yn z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0086.QbGu.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YfbN YfbR kzg_in head actual als art child a(proj1 kzg_check)YfbS M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(Yfbl head name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof name,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Yfbx head actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeOk input ctxt s0 k p head D Caller Mark)as(_&Layout).
exact(Yfc9 head actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YfcR head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfFA input ctxt s0 k p head D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p head) (call_child p head _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yai _ _(YHI _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(Yfcm head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold YlA;lia. }
assert(Full:Yft(Qf2.bodyof name)handler a).
{ refine(Yfb8 head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof name,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End Qbz2.
Module Qbz3.
Import Qbyz Qb8U Qb8V Qbz1.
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
Import QCT QbWg QT Qag QQ QJ QN Qdf Qac Qah Qas Qbeq Qao QdC Qab Qaq QY QG QaG QEk QiS Qbs Qaa Qbes Qjz QjX Qjf Qaf QcF Qcf QbD Qbev QVs QfZ Qcj Qch Qaw Qg0 Qxj Qbex Qbkj QaE Qan QzT Qbz2 Qby0 Qb2 QeD QQ0.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") ||bool_decide(key=strlit "ts")then YeX4 else YhP.
Local Example stable_keys:forallb(fun key=>forallb(Qag.entry_ok key(allowed key))(functions guestAst) &&keeps_key key(allowed key)YhR)stable=true.
Proof. vm_compute;reflexivity. Qed.
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yys pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Lemma YhJi head cell dir floor packet limit input ctxt s0 k(p:S)child sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys -> (exists q,reached(Yh guestFn_process_unchecked_system_transaction)sys q head) ->reached QG.entry_call start prologue p ->YF p child ->YH child ->sourceBase<=w2n bs ->w2n YG<=w2n pl ->Y3M start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in forall site args,YN site(strlit "run_precompile")args ->YcR prologue p(fun u=>Ready u/\G u)site(strlit "run_precompile")args.
Proof.
intros D start Sys(q&HeadPath)Root Ev Fr BaseBs Front Input PL Before After Low O BA FB G site args Here x b ls rt r y At(Init&Old)Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Root)as Cp.
pose proof(YJ _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YhR)by(rewrite(Qcf.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
destruct(Y0e x y(strlit "run_precompile")args YhR ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(Range:YgH en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yac _ _ _ D)as Base.
assert(Pure:Yg5 YhR=true)by(vm_compute;reflexivity).
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base) (YhR,en)Hit Pure _ _ Run(Y1y r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Mx.
assert(Keep:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Above Below;exact(YhJh input ctxt s0 k p en child pl hp a r y D Root Visit A Fr Front Input Ptr Lim Above Below Run Flow). }
split.
- exact(Ygff pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Root Ev Fr BaseBs site args Here x YhR ls rt r y At Init Enter Run Flow).
- refine(YhJe head x y hp stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit Mx Ptr End Align Span Dom Byte _ Before ltac:(lia)Low O BA FB _ _(proj1(proj1 Init))Old).
+intros key I0.
pose proof(proj1(forallb_forall _ _)stable_keys key I0)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yap _ _ Closed(YhR,en)C Checked _ _ Run).
+intros;apply Keep;lia.
+intros a[Early|(Small&Bound&SP&Work&_)].
*destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
*destruct(proj1(Yf0C input ctxt s0 k sys q head a D Sys HeadPath)Work)as(Dig&Key).
exact(YhJc input ctxt s0 k p en child a hp a r y D Root Visit A Fr SP Key Dig Ptr Lim(N.le_refl _)ltac:(lia)Run Flow).
Qed.
End Prologue.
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
Import QCT QEk Qbet Qas QT Qag Qf6 Qhy Qck Qaa QbK Qao QaG QbJ QaU QQ QdC QJ Qab QN QbAj Qk2 QAb QY2 Qbkk QsB QzT Qui Qb2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(head:S) (bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Step:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Lemma YhJj(x y:S):Yj y=Yj x ->Step x ->Step y.
Proof. exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y). Qed.
Lemma YhJk(s t:S)ev rec ret:mapped s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->Step z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YVu _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before/\Step before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
split;[change(mapped(Yj before));rewrite S0;exact(YI _ _ _ _ B Men)|].
exact(YhJj z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yie handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(Yiq z(strlit "evm_empty")).
refine(YtR _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Yux st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys&Words).
destruct(YMF st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
split;[change(mapped(Yj before));rewrite Res;exact(YI _ _ _ _ Hand Mst)|].
apply(YhJj u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop st u Mst D Byte Keys _ _(YhJj z st Hst(Keep en z _ Site Entry B eq_refl))).
+set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap(Yag true)allow _(Yh guestFn_frame_exception,st)(proj1 Mst)_ _ _ Hand);vm_compute;reflexivity.
+intros q Bound;apply Words;lia. }
destruct Pre as(R&Mb&Prev).
apply(YhJj last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YLn _ _ _ _ R Tail)as(G&W).
refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop before last Mb D Byte _ _ _ Prev).
- intros;now rewrite G.
- now rewrite G.
- intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yo in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Prologue.
End Qbz4.
Module Qbz5.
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
Import QCT QbWg Qdf Qbeq Qab QEk QiS Qbs Qbkj QbXC Qas QZ QT Qa2 Qao QaG QaE QeG QQ Qac QJ QN Qat QG Qaa QzT Qb8j QbXE QnO QdJ Qw1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log buf:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yys pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Lemma YhJl head cell dir low packet stop input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YF x child ->scratchStart<=w2n floor ->Yhw x child floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop x ->Ready x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Before After PL BO(Pair& (Warm&Fields) &Early)Init Run.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Lay).
pose proof Lay as(Ptr&Al&Lim&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgMv x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Old:forall a,w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Low.
refine(Y1q input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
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
assert(Bs:FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by exact(YbN _ _(YbK(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by exact(YbN _ _(YbK(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
assert(Low:forall a,w2n a+8<=w2n fence ->memory y a=memory x a)by(intros;apply Old;lia).
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory y a=memory x a).
{ intros a I;apply Old;exact(Yt4 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a I). }
split.
- refine(Yf11 x y bs pl rows n bo arr tx log buf cell dir msg fence first low _ hp top old fresh warm Mx Pair Lay Stop Align Span Bs Ts _ _ Dom Byte Low LK).
+exact(YbN _ _(YbK(strlit "bal_accounts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
+intros[].
*exact(YbN _ _(YbK(strlit "bal_idx_stor")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
*exact(YbN _ _(YbK(strlit "bal_idx_accts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- pose proof(w2n_lt hp);split.
+split.
*apply(Yr2 x y msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(Yih x y tx Fields);intros spec I;pose proof(YDe spec I).
unfold Yl;apply LK;right;left;unfold YC;rewrite Yo by lia;lia.
+intros a Hit;rewrite<-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yo by lia;lia.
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
Import QCT QbnA QEk Qbeu Qas QfX QT Qag Qcf QcF QiS Qao Qjf QaG Qah QaU QQ Qac QdK Qjz QzE QdC QbBu Qaf Qaq QJ QbD Qaj Q1c QY QN Qdf QG QjX Qxj Qbes Qbkj Qbkk QaE QbyQ Qbz5 QzT Qui.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(head:S)(buf cell dir:word 64)(low:N)(packet stop:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yys pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop).
Local Abbreviation Q:=(YhIe head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop).
Local Abbreviation Both:=(fun x:S=>Ready x/\G x).
Local Abbreviation Inv:=(fun x:S=>Ready x/\Q x).
Lemma YhJm(x y:S):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Inv x ->Inv y.
Proof.
intros E D B(Init&Old);split.
- exact(Ygfb pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- refine(YhIg head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop x y _ Old).
exact(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun p=>fst p a)E)))).
Qed.
Lemma YhJn input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->scratchStart<=w2n floor ->Yhw p child floor -> (forall w,w2n floor<w2n w ->YxF p w) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Both p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z -> (forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Both t) -> (forall site args,YN site(strlit "run_precompile")args ->YcR prologue p Both site(strlit "run_precompile")args) ->Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Before After PL BO Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Ygfa as Check.
pose proof(YhIf head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop)as Seed.
pose proof(YhIh head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop)as HereQ.
assert(Pass:forall x,mapped x ->Both x ->Inv x)by(intros x Mx(T&H);exact(conj T(Seed x Mx H))).
assert(Back:forall x,Inv x ->Both x)by(intros x(T&H);exact(conj T(HereQ x H))).
apply Back.
refine(Yvj prologue p Inv YhJm YHv _ Mp _ Check p r z(reached_root _ _)(Pass p Mp Init)Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y53 f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;apply Pass;[exact(YI _ _ _ _ Body(path_mapped _ _ _ _ Mp At))|exact(Move site x args b ls rt At Here Enter v y Body Good)].
- intros x b ls rt v y At Prev Enter Body Good;apply Pass;[exact(YI _ _ _ _ Body(path_mapped _ _ _ _ Mp At))|].
exact(Precompile site args Here x b ls rt v y At(Back x Prev)Enter Body Good).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:Yhw x child floor).
{ apply(Yuy p x child floor Fr Fresh).
intros w Later.
refine(YYX input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YJ _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcN x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcf.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(YQW pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl(proj1 Prev))as TablesX.
apply Pass;[exact(YI _ _ _ _ Body(path_mapped _ _ _ _ Mp At))|].
split.
+exact(YgfX pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
+exact(YhJl pre bs pl rows n bo arr tx log buf msg fence first head cell dir low packet stop input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F Before After PL BO(HereQ _(proj2(YhJm x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev)))TablesX Body).
Qed.
End Prologue.
End Qbz6.
Module Qbz7.
Import QcY Qd1.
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
Import QCT QgL QH1 Qbkj Qbkk QzY QbnQ QbnN QEk QbnM QdA Qb3 QDp Qas QZ QT QcQ Qcf QcF QiS Qan Qaa Qao QaG Qah QaE QbJ QQ QbM Qac Qai Qzv Qaf QJ Qab QY QN Qdf QG QbyI Qbz3 Qbz4 Qbz6 QzT Qui Qby0 Qd3 QbWX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yys pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yof origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhJo head cell dir floor packet stop parent sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->Yeq(w2n cr)(globals entry) ->Yhw entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yl entry cm 16=panSem.Word sender ->Yl entry cm 32=panSem.Word recipient ->Yct bs tx msg fence first entry sender ->Ycj entry bs tx msg fence first recipient ->YF origin parent ->YfY origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->(exists q,reached(Yh guestFn_process_unchecked_system_transaction)sys q head) ->Y3M start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Parent Packet L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB Gentry.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YhJk head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YQW pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yj p)child);now rewrite E).
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yci entry p _ _ _ _ _ _(Ya4 entry p _ _ _ _ _ E)C)as Key.
pose proof(YghH input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgL entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E Gentry)as Gp.
pose proof(YhIR head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main Pro)Layout Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgL entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A) (or_intror Key)Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as KeepCatalog.
refine(proj2(YhJn pre bs pl rows n bo arr tx log head buf cell dir floor packet stop msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _ Before After FP FB(conj Seed Gp)Body Flow Cut _(YhJi pre bs pl rows n bo arr tx log buf msg fence first head cell dir floor packet stop input ctxt s0 k p child sys D Sys HeadPath Visit Act Fr Low Front Input PL Before After ltac:(lia)ltac:(lia)BA FB))).
- change(Yhw(Yj p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbD _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qcf.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(Yftx input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya8 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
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
End Qbz7.
Module Qbz8.
Import QcY Qd1.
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
Import QCT Qbnd Qbne QHh Qbyu Qbff QHj Qbfe Qbkk QbWX Qxj QbgP Qb3 QbnL Qag Qjv Qb5 Qab Qae Qar QgL Qbfp Qbyc Qbnf Qbyt QbfW Qblx Qbkj QzY Q19 QdA QDp QbWT Qas QZ Qhh QT QU QbW Qan QaF Qaa QbK Qao Qbj QbN QaE QQ Qbz Qac Qai QzQ QJ QaV QY QN Qdf QG Qba Qah QJM QzT Qby0 Qbz7 Qd3 Qb2.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhJp(head:S)cell dir floor packet stop(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached Yz s Yfj z/\evaluate(Yfj,z)=(Some(panSem.Return v),last) /\ mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ YiW z(strlit "csnap"::YfT) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yl z m 16=panSem.Word sender/\Yl z m 32=panSem.Word ca/\ Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yct bs tx msg fence first z sender/\Ycj z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ scratchStart<=w2n rec/\YaC a ev rec/\YaC z ev rec/\ YpD a ev rec/\Yl a ev 216=panSem.Word(n2w 0) /\ (exists tail root stack,YaH a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\ storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yof s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last.
Local Opaque evaluate guestAst Yi.
Theorem YhJq head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycr s ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd boot pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ boot))YaG ->(exists q,reached(Yh guestFn_process_unchecked_system_transaction)sys q head) ->Y3M boot pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhJp head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_)L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
unfold YhJp.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior)Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YghC Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZA input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWX op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YNV bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWW op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Yn9 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya4 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yl;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Yct bs tx msg fence first entry sender).
{ exact(YgL z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key Yrt ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)QJM.YZB key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:Yof s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Ygxu s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al(conj(N.le_refl _)Lim) (eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
assert(Ge0:Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry).
{ refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z entry Mz(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))_ _ _ Gz).
- intros key I0;rewrite G,<-Ge.
refine(Yap key Yd21 _(Yh guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- rewrite G,<-Ge.
refine(Yap(Yag true)Yd21 _(Yh guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);vm_compute;reflexivity.
- intros;apply Lower;lia. }
pose proof(YhJo z bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop parent sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke E0 Good L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB Ge0)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(Mf:mapped final)by exact(YI _ _ _ _ Call(path_mapped _ _ _ _(path_mapped _ boot _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))Site)At)).
refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final last Mf _ _ _ _ _ Final).
- rewrite Dl,Df,(YbJ _ _ _ _ At);exact(YbJ _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal snd End:globals last=globals final).
- now rewrite(f_equal snd End:globals last=globals final).
- intros;now rewrite(f_equal fst End:memory last=memory final).
Qed.
End Qbz8.
Module Qbz9.
Import QcY Qd1.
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
Import QEg Qjo QgL QSS Qblp Qbkz Qbl0 Qbf6 QFl Qb3 QFj QbNw Qas QT QU Qan Qvx QaF Qah Quh Qzm QaE QQ QbM Qa9 Qai QJ QaV QbX Qab Qaj QY QN Qdf QG Qay Qac QzT Qui Qbz0 QbrU QbrW QTy Qd3 Qaa QZ Qae QbrC QbrR QeG Qbs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Theorem YhJr head cell dir floor packet stop input ctxt initial k sys d(s t:S)ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbL x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Cache:=fun x:S=>YbS x ws item kb bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d nonce s ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Ycj s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya6 boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhi bs pl bo tx log msg fence L item ->Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd boot pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ boot))YaG ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YrV s t bs tx msg.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call L0 PL Out BA FL Nib OriginHead SP FB Gs.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Dispatch Path)as Sub.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Site.
pose proof(YaP _ _ _ _ Sub)as Bound.
change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(nonce,s))))in Bound.
rewrite Call in Bound;cbn[snd]in Bound.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Ycb s z bs tx msg fence first/\Rows z/\Cache z).
{ intros g z val At E Arg Get.
pose proof(Yef s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Ya4 s g bs tx msg fence first E)as Pass.
pose proof(Yci s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(Y1h input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Root U P Tg Arg K Floor Get ltac:(lia))as(New&Keep&Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|]].
exact(YguV input ctxt initial k sys g z val lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Sub At)U P Clock Floor Before After Work Arg(proj1(proj2 Tg))K(YcX s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs) (YcT s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cs)Get). }
unshelve epose proof(Ygg1 s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Own&Rz&Cz).
pose proof(Ysm z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:Ycb s u bs tx msg fence first)by(intros X H;exact(proj1(Yxh z u bs tx msg fence first hp top Frame X(Own X H)))).
destruct(fresh_layout z u hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb Fresh Floor(proj1 Work)Before After Rz Cz)as(Ru&Cu).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
destruct(Yk2 input ctxt initial k d _ u D Sd(reached_trans _ _ _ _ _ _ Path At))as(base&BG&K).
pose proof(proj1 New)as(_&_&_&_&_&_&_&_&_&_&_&_&B&_).
rewrite B in BG;injection BG as<-.
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(Yh5G input ctxt initial k head cell dir floor packet stop sys g z val lower bs pl rows n bo arr tx log buf address msg fence first lo L ca D Sys(reached_trans _ _ _ _ _ _ Sub Visit)U P Get ltac:(pose proof(Ya8 _ _ _ _ _ _ _ _ Visit Call Get);lia)Floor Before After(Yef s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)Arg(or_intror(Yci s g _ _ _ _ _ _(Ya4 s g bs tx msg fence first E)Key)) (YcX s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s g E Gs))as Gz.
assert(Gu:Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u).
{ destruct Fresh as[Ptr EndU Al Growth Keys Dom Byte Old _].
pose proof Live as(h&_&_&_&H&_&_&BT&TF&FM&MT&FH&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
refine(YhJd head z u hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(YI _ _ _ _ Get(path_mapped _ _ _ _ M Visit))Ptr EndU Al Growth Dom Byte _ Before ltac:(lia)ltac:(lia)ltac:(lia)BA FB _ _ _ Live Gz).
- intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros;apply Old;lia.
- unfold Yl;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- unfold Yl;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(ReadZ:YrV s z bs tx msg).
{ refine(YAX s g z bs tx msg(Yz1 s g bs tx msg E)_).
intros Reads.
pose proof(Yef s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit Call Get).
exact(proj2(Yh5B g input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D(reached_trans _ _ _ _ _ _ Site Visit)U P(proj1 Tg)Arg(or_intror(Yci s g _ _ _ _ _ _(Ya4 s g bs tx msg fence first E)Key))Floor Get ltac:(lia) (conj Reads(fun _ _=>eq_refl)))). }
assert(ReadU:YrV z u bs tx msg).
{ destruct Frame as[Ptr Hp _ Span0 _ _ Dom Byte Old].
destruct Live as(h&old&fresh&warm&Lay).
pose proof(proj1 Lay)as H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
refine(Yh4r z u bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Hp(proj1 Span0)Dom Byte _).
intros q InQ;apply Old;exact(Yt4 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q InQ). }
enough(C:Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last/\YrV u last bs tx msg).
{ split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last t End(proj1 C)).
- exact(YAX s z t bs tx msg ReadZ(YAX z u t bs tx msg ReadU(YAX u last t bs tx msg(proj2 C)(Yz1 last t bs tx msg End)))). }
refine(Yh5J input ctxt initial k head u last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ca v D M0(reached_trans _ _ _ _ _ _ Site At)Gu _ PL Before After Out BA FL Order(or_intror(Yci s u _ _ _ _ _ _ Pass Key))A Body).
destruct Ru as(prior& (rn&State) &Fl);subst lo;exists prior;split;[exists rn,L;exact State|exact Fl].
Qed.
End Qbz9.
Module QbzA.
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
Import QeF QaD QgL QZ QT QU Qv8 QQ Qab QN Qdf Qau QaT Qae QbC Qa0 QaA QzT Qui QbNK QbNG Qas QcN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yec 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem YhJs {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr ret:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya s(strlit "addr")addr ->Ycj s bs tx msg fence first addr ->G s ->evaluate(body,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G Map Ready Addr Safe Gs Run.
rewrite created_mark_shape in Run.
destruct(YaE created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Yp5 in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybq s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yn s hp)in Ptr.
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yq stored=Yq row)by(pose proof(proj2 Slot)as Stored;change(Yl s tx 56=Word(Yq stored))in Stored;change(Yl s tx 56=Word(Yq row))in Cell;congruence).
rewrite Val in Slot.
destruct(Yl4 s mid 56 "addr" tx(Yq row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Map).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yl en tx 56=Word(Yq row))by(change(Yl(Yj en)tx 56=Word(Yq row));rewrite Entry;exact Cell).
pose proof(YgUA s bs tx msg fence first addr created_row hp row Safe Member eq_refl Cell Ptr(proj1 Live))as Query.
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin(empty_locals mid)Exit).
refine(Yfvk head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(Yq row)addr(n2w 1)value Me(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Gs)_ _ T K V Body).
- right;exists created_row;split;[exact Member|split;[do 3 right;now left|exact Ce]].
- exists hp,row;exact(conj Pe(conj eq_refl(conj(YiL s en hp row Entry Live)(or_intror Query)))).
Qed.
End QbzA.
Module QbzB.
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
Import QeF QaD QZ QT QU Qv8 QQ Qab Qaj QN Qdf Qau QaT Qae QbC Qa0 QaA QzT Qui QbNG Qas Qbr2 QbrJ QbrV QaK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yec 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Lemma YhJt {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->YrV s t bs tx msg.
Proof.
intros Map Ready Final Addr Run.
refine(Yh5H s t bs pl rows n bo arr tx log builder msg fence first(proj1 Ready)Final _(proj1(evaluate_invariants _ _ _ _ Run))).
rewrite created_mark_shape in Run.
destruct(YaE created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Yp5 in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybq s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yn s hp)in Ptr.
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yq stored=Yq row)by(pose proof(proj2 Slot)as Stored;change(Yl s tx 56=Word(Yq stored))in Stored;change(Yl s tx 56=Word(Yq row))in Cell;congruence).
rewrite Val in Slot.
destruct(Yl4 s mid 56 "addr" tx(Yq row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Map).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yl en tx 56=Word(Yq row))by(change(Yl(Yj en)tx 56=Word(Yq row));rewrite Entry;exact Cell).
refine(Yh4V s en _ bs tx msg(Yh4X s en bs tx msg Entry)_).
refine(Yh4V en fin _ bs tx msg _(Yh4X fin(empty_locals mid)bs tx msg Exit)).
refine(Yh4z en fin bs pl rows n bo arr tx log builder msg fence first created_row _ value _ Member ltac:(discriminate)ltac:(discriminate)Ce Me T _).
- exact(proj1(Yef s en _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Entry)(f_equal memaddrs Entry)(f_equal be Entry)Ready)).
- left;exists addr,(n2w 1);auto.
Qed.
End QbzB.
Module QbzC.
Import QcY Qd1.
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
Import QEg Qjo Qbkz Qblo QwQ Qblq QbfW QbgP QbfY QFj QbNw QDp Qas Qvx QaF Qah Qzm QbX Qab Qdf Qay QnK QzT QbjE QT Qan Qao QaE QQ Qa9 Qai QJ QY QN QG Qd3 QbjF QgL Qbji Qbjl Qac Qbjg Qbz9 QbzA Qui QbzB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhJu head cell dir floor packet stop input ctxt initial k sys d(s z:S)ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbL x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Cache:=fun x:S=>YbS x ws item kb bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(Yh guestFn_start_child)s ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->Tables s ->Ycj s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya6 boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhi bs pl bo tx log msg fence L item ->Rows s ->Cache s ->creation_trace s ca z ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd boot pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ boot))YaG ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\YrV s z bs tx msg.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs(a&b&c&v&e&f&A& (Del&_&ret&Done) &B& (Mark&Arg&rv&Mk) &E& (Inc&Addr&ri&Run) &F)L0 PL Out BA FL Nib OriginHead SP FB Gs.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
pose proof(reached_trans _ _ _ _ _ _ Path Del)as Da.
pose proof(reached_trans _ _ _ _ _ _ Sd Da)as Sa.
pose proof(path_mapped _ _ _ _ M0 Sa)as Ma.
assert(Frame:forall x y:S,Yj y=Yj x ->Rows x ->Cache x ->Rows y/\Cache y).
{ intros x y Eq R C;exact(conj(YcX x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq R) (YcT x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq C)). }
destruct(Frame s a A Rs Cs)as(Ra&Ca).
destruct(YNV bs pl rows n bo arr tx log buf msg fence first s a ca A Ts Ks)as(Ta&Ka).
destruct(Yk2 input ctxt initial k d _ a D Sd Da)as(base&BG&K).
pose proof(proj1 Ta)as(_&_&_&_&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in BG;injection BG as<-.
destruct(Ygt2 bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb M0 Sa Base Span Gap Order High After Ta K Ra Ca Done)as(Rb&Cb).
destruct(YggX input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb&Kb&_).
destruct(Frame b c B Rb Cb)as(Rc&Cc).
destruct(YNV bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc&Kc).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd(reached_trans _ _ _ _ _ _ Path Mark)))as Mc.
destruct(YguU c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv&Cv).
destruct(YUG c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv&Pass&_).
destruct(Frame v e E Rv Cv)as(Re&Ce).
destruct(YNV bs pl rows n bo arr tx log buf msg fence first v e ca E Tv(Yci c v _ _ _ _ _ _ Pass Kc))as(Te&Ke).
pose proof(reached_trans _ _ _ _ _ _ Path Inc)as De.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s a A Gs)as Ga.
assert(Clear:Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop b/\YrV a b bs tx msg).
{ refine((fun eff=>conj(proj1(proj1 eff))(proj2(proj2(proj2(proj2(proj2(proj1 eff))))))) (Ygqa input ctxt initial k head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret D Ma Sa Ga _ PL Before After ltac:(lia)BA ltac:(lia)Order Done _ _)).
- destruct Ra as(prior& (rn&State) &Fl);subst lo;exists prior;split;[exists rn,L;exact State|exact Fl].
- intros x y Mx Gx Lx Key Ev.
exact(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order Key Ev).
- intros x y r tab q Visit _ Gx Lx Sl T Key Ev.
exact(Ygqo boot head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab q r M0 Gx Lx PL Before After Out BA FL Sl T Key Visit Ev). }
destruct Clear as(Gb&Rb0).
pose proof(YhJs head c v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ca rv Mc Tc Arg Kc(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop b c B Gb)Mk)as Gv.
pose proof(YhJr head cell dir floor packet stop input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri D Sys Dispatch De U P Clock(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De))Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run L0 PL Out BA FL Nib OriginHead SP FB(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v e E Gv))as(Gf&ReplayE).
split;[exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop f z F Gf)|].
refine(YAX s a z bs tx msg(Yz1 s a bs tx msg A)_).
refine(YAX a b z bs tx msg Rb0 _).
refine(YAX b c z bs tx msg(Yz1 b c bs tx msg B)_).
refine(YAX c v z bs tx msg(YhJt c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc(proj1 Tv)Arg Mk)_).
exact(YAX v e z bs tx msg(Yz1 v e bs tx msg E) (YAX e f z bs tx msg ReplayE(Yz1 f z bs tx msg F))).
Qed.
End QbzC.
Module QbzD.
Import QcY Qd1.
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
Import QY2 QgL QbfW Qbni Qbkj QFj QDp QbWT QE4 Qas QT Qan QaF Qbj QaE Qa9 Qai QJ Qab QN Qdf QG Qay Qae Qba QQ QbzC QzT Qui Qd3 QbrC QeG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhJv head cell dir floor packet stop input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun x:S=>Yof s x bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(Yh guestFn_start_child)en ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yj d=Yj s ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->Ycj en bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->reached root a site en ->globals en=globals a|+ (strlit "scratch_ptr",ValWord m) ->scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->creation_trace en ca z ->Yj t=Yj z ->storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd boot pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ boot))YaG ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a ->mapped a ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YrV a t bs tx msg.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After Reach Gl Low Outside Trace End Stored Old L0 PL Out BA FL Nib OriginHead SP FB Ga Ma.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct Stored as(ws&item&L&Work&PW&Placed&LL&Ca&Gap&Ra).
destruct(Ylq a ws bs item(proj1 Ca)Placed)as(Base&Span).
pose proof(YbJ _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
assert(Pre:YrV a en bs tx msg).
{ pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(H&_&Max&_).
refine(Yh4r a en bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay _(N.le_refl _)Dom Byte _).
- unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact H.
- intros q I;apply Outside.
pose proof(Yt4 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q I).
change(w2n hp<=scratchStart)in Max;lia. }
enough(TracePost:Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\YrV en z bs tx msg).
{ split;[exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z t End(proj1 TracePost))|].
exact(YAX a en t bs tx msg Pre(YAX en z t bs tx msg(proj2 TracePost)(Yz1 z t bs tx msg End))). }
refine(YhJu head cell dir floor packet stop input ctxt initial k sys d en z ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock(YjO boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Tables K Floor Order High After Work Base Span Gap _ _ Trace L0 PL Out BA FL Nib OriginHead SP FB _).
- pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YxE a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+constructor;[exact H|unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(Yy1 ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Outside;lia.
- refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a en Ma Dom Byte _ _ _ Ga).
+intros key[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Outside;lia.
Qed.
End QbzD.
Module QbzE.
Import QcY Qd1.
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
Import QbfD Qbfp Qbyc Qbnf Qbyt QHA QbfW Qblx QzY QbWT Qhh Qbj QEK QaV Qaj Qnl Qkl Qba Qbz8 QbzD QzT Qui Qd3 Qbf8 QbnW Qbyi Qbcs QbdO QXM Qbyn QbdQ QgL Qbye Qbyf QbfL Qbyo QbnX Qbyp QbdS Qbyd Qbyh Qbkj Q19 Qy3 Qbys QbgL QdA Qbmv QDp Qas QZ QT QU QbW Qv8 Qan QaF Qaa Qao QbN Qfo QaE QaU QQ Qa9 Qbz Qac Qai Qb5 QJ Qab QY QN Qdf QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhJw(head:S)cell dir floor packet limit(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec after stop o ca sender,Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->YggY y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaC after ev rec ->Ybu after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Yct bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Ycj after bs tx msg fence first ca ->YpD after ev rec ->Yl after ev 216=panSem.Word(n2w 0) -> (exists tail root stack,YaH after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Q after ->Yof s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit y/\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycr y).
Theorem YhJx head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->YhJp head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhJw head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Next. unfold YhJw.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step Ga.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(Ygym a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(Yggj a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(Ygh3 en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(Yguj input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhIx input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
pose proof(YhJv head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz&Replay).
destruct(Yfq a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(YghM a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
destruct(YggK en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z y E Gz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(YeB z y ev rec(f_equal(@Yx _)E)Ready))))). }
split;[|intros;destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];congruence].
refine(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit last y(eq_trans Back Exit)_).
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
split;[unfold Yl;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yl;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgL a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yje a en bs tx msg fence first owns R(YbJ _ _ _ _ NextA) (reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End QbzE.
Module QbzF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYZ QFa Qbbs QN5 QbYY QT Qao Qfs Qbn QQ QfP Qac QJ QN QS9.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QB4.
Import Qbcp Qbcq Qad Qae QU.
Section Output.
Context {F:Type}(root:prog 64)(h:state 64 F)(R:state 64 F->Prop).
Definition YhJy:Prop:=forall k size f args x hp en b ls rt val z,fills_output k size f args=true ->reached root h(panLang.Call(Some(None,None))f args)en ->mapped x ->R x ->Yn x hp ->w2n(Yab hp size)<=w2n Yy -> (w2n hp<=w2n Yy ->w2n hp+w2n size<=w2n(Yab hp size)) ->memory en=memory x ->globals en=globals x|+(strlit "heap_ptr",ValWord(Yab hp size)) ->memaddrs en=memaddrs x ->be en=be x ->Ya en k hp ->QJ.entry_call en f args b ls rt ->evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->R z.
Lemma output_quiet k size f args:fills_output k size f args=true ->YeZ f=true.
Proof.
unfold fills_output;intro A.
repeat match type of A with context[match ?u with _=>_ end]=>destruct u;try discriminate A end;apply andb_true_iff in A as[_ A];apply bool_decide_spec in A;subst f;vm_compute;reflexivity.
Qed.
Lemma YhJz:mapped h ->YhJy ->Y6j root h R.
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
exact(Yj1(b,set_locals ls(dec_clock x))(proj1 Mx) (Ysy x _ _ b ls rt(proj1 Mx)Enter ltac:(vm_compute;reflexivity))_ _ B ex eq_refl). }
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
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdX st u size v(proj1 Mx)eq_refl B)as(hp&Ptr&Room&Limit& -> &Mem&G)end.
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
exact(Yj1(p,set_locals l(dec_clock en))(proj1 Men) (Ysy en _ args p l sh(proj1 Men)Ent(output_quiet _ _ _ _ Fill))_ _ Body ex eq_refl). }
destruct Post as(-> &I).
exact(Tail mid _ last(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Write))I Run Flow).
Qed.
End Output.
End QbzF.
Module QbzG.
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
Import QCi QbdD QTy QbWk Q7I QPb Qbcq QFa QSu QDp Qas Qv8 Qan Qao QbE QaE QQ QN Qar Qad QbyQ QbyP QzT QbzF Qbwv Qac Qaa QZ.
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
Local Abbreviation Q:=(YhIe head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Theorem YhK0 h early second:w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->mapped h ->Ygb2 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->Y6j(creation_cut early second)h(fun x=> ((Ylr s x bs tx msg fence first ev rec watch/\ (Has x/\Q x) /\YvW s bs pl rows n bo arr tx log buf address msg fence first lo ev x/\ YkO bs pl rows n bo arr tx log buf msg fence first x/\Ymq s x ev msg) /\ Yae x ev/\YZ x) /\record_words s x rec).
Proof.
intros SP PL FL O BA FB M Steps;apply(YhJz _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit Mx(((W& (Lx&Qx) &Rest) &Bg) &Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yab hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(Yga5 early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Ydf x hp q H Q)as ->;exact Bound. }
destruct(Ygb1 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout x z hp _ Out I)as(((Wz&RestZ) &BgZ) &Rz).
assert(Mz:mapped z)by exact(YI _ _ _ _ Run(path_mapped _ _ _ _ M Visit)).
refine(conj(conj(conj Wz(conj(conj _ _)RestZ))BgZ)Rz).
- exact(YhG1 bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Gap Floor Before After start kb x z hp _ Out Lx).
- apply(YhIf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z Mz).
destruct Out as[Ptr EndU Al Span Keys Dom Byte Old _].
refine(YhId head start x z hp _ bs pl rows n bo arr tx log buf cell dir address msg fence first floor packet stop lo kb Mx Ptr EndU Al Span Dom Byte _ Before ltac:(lia)FL O BA FB _ _ _ Lx(YhIh head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x Qx)).
+intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+intros;apply Old;lia.
+destruct Lx as(_&_&_&_&_&_&_& (_&_&_&p&_&_&_& (H0&_&_&BT&TF&FM&MT&FH&_) &_) &_).
pose proof(Ydf x hp p Ptr H0)as ->;unfold Yl;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+destruct Lx as(_&_&_&_&_&_&_& (_&_&_&p&_&_&_& (H0&_&_&BT&TF&FM&MT&FH&_) &_) &_).
pose proof(Ydf x hp p Ptr H0)as ->;unfold Yl;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Prefix.
End QbzG.
Module QbzH.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI QCi QB4 QgL QFG Q7I QbcB QPb Qbfx Qbfw QdA QbYd QSu QDp Qas QZ QT QU QkX Qan Qao Qah QaE Qgo Q49 QQ Qa9 QYK Qac Qai Qaq QJ QaV Qab QY QN QG Qak QbjL QbjT Qui QzT QbWT Qd3.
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
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhK1 head cell dir floor packet stop input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yj h=Yj s ->YkO bs pl rows n bo arr tx log buf msg fence first s ->YcC bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->forall site args x p ls rt val z,YN site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yl x ev 112=Yl s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear site args x p ls rt val z Here At LiveX Keep Enter Run PL O BA Low SP Nib OriginHead LayoutX Gx.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Yct bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(Ygho h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yl;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(Y1X s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX YjF _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yem en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YpT en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygr en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgqA input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val D M0 Sys Path U P(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
+assert(Held:Ycj en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YhO x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YlY en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
refine(proj1(YgqK input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val D M0 Sys Path U P(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)_ PL Before After O BA Low SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T))).
destruct(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl LayoutX)as(ws&it&items&_&_&_&_&_&_&prior& (rn&State) &Base).
exists prior;split;[exists rn,items;exact State|exact Base].
Qed.
End Loss.
End QbzH.
Module QbzI.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdE QCi QbdK QbnU QbdJ QB4 Qbwv QbeM QbdD Qfg Qyu QbWk Q7I QPb Qbcq Qbfx QdA QFa QVX Qbmv QI2 QbYd QbYe QSu QN5 QbwZ QDp QbWT QE4 Qas QZ QT Qag QkX Qaw QdZ QbW Qan QaF Qao QbE Qah QaE Qfs QbEx Qcr Q49 Qbn Qqh QdH Qml QQ Qa9 QfP Qac Qai Qaq QJ Qab Qaj QY QlY QN QG Qar QbyQ QbzG QbzH QbyS Qui QzT Qd3.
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
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhK2 head cell dir floor packet stop input ctxt s0 k sys d lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yj h=Yj s ->evaluate(Qbcq.creation_cut early second,h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->YeR ev rec watch ->Ye9 ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target SP Nib OriginHead PL FL O BA FB Gs.
pose proof(YhIg head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as ShiftQ.
pose proof(YhIf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as SeedQ.
pose proof(YhIh head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as HereQ.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(reached_trans _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
assert(Out:Ygb2 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(Ygb6 s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second Mh _ Floor YgbV YgbX).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yai _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yai _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb6;rewrite A,B;exact Scratch.
}
pose proof(YhK0 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout head cell dir floor packet stop h early second SP PL FL O BA FB Mh Out)as Pair.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\YhIe head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSl x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyt _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzV x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ymq s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0((Lx&Qx) &T);exact(conj(conj(Y0u start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(ShiftQ x z(proj1 D0)Qx))(Move x z D0 T)). }
enough(Result:((Ylr s pre bs tx msg fence first ev rec a/\Extra pre) /\Yae pre ev/\YZ pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(HereQ pre(proj2 Lp)). }
refine(Yga6 s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h early second Mh _ Pair h r pre(reached_root _ _)_ Run Flow).
2:{
split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(conj(YjO start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)(SeedQ h Mh(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h H Gs)))|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyt _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC7 s h H));split;auto|].
exact(YP2 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z -> ((Ylr s z bs tx msg fence first ev rec a/\Extra z) /\Yae z ev/\YZ z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x/\YN q f args).
{ destruct early;[exact(YgX YNs _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeZ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(YgeD s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(Yghp s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body)as(Lz&W&_).
apply Join;[exact Lz|exact(Yrd s x z rec Rx W)|].
split.
2:{ exact(SeedQ z(YI _ _ _ _ Body(path_mapped _ _ _ _ Mh Visit)) (YhK1 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body PL O BA FL SP Nib OriginHead(proj1 Lx0) (HereQ x(proj2 Lx0)))). }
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
{ destruct(YgX YjF _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ split;[exact(YhFX start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX(proj1 Lx0))|].
exact(SeedQ z(YI _ _ _ _ Body Mx) (YhIk head start x z ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good(HereQ x(proj2 Lx0)))). }
2:{ exact(Yrd s x z rec Rx(Y6w start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YY3 start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y6i _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yq4 s x z ev msg Saved(conj Low High))).
- exact(proj2(YGO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
Qed.
End Loss.
End QbzI.
Module QbzJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY2 QbWT Qas QT Qag QU QbF9 Qf6 QaF Qfo QaU QbF6 QQ Qbd Qaz Qb5 Qcn QJ Qab Qaj QsB QgH QN Qap QzT Qui Qb2.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhK3(head s u:S)op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let Q:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s -> ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) -> (forall h t r,reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->(forall v,r=Some(panSem.Return v) ->Yj u=Yj t) ->Q t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycr t)) ->Q u.
Proof.
intros Q M K Fetch Call Step.
destruct(YaB YE Yz s)as(j&W).
pose proof(YiG _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(Yg2 s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYD _ s _ z op rv C Cen Hop DL Run)|exact(YfXv _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t(set_locals(locals s)z)Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYE _ s _ z op exn C Cen Hop DL Run)|exact(YfXw _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout&Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YI _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t entry Fin Layout)as Qe.
destruct(YiI t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev&Cur&Empty&_).
destruct(Yux entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Be&_).
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last u End).
refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry last Mz Dom Be Keys _ _ Qe).
+set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap(Yag true)allow _(Yh guestFn_frame_exception,entry)(proj1 Mz)_ _ _ Exec);vm_compute;reflexivity.
+intros q Bound;apply Words;lia.
Qed.
End QbzJ.
Module QbzK.
Import Qno.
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
Import QCi Qnd Qbc5 QB4 QXM Qbyj Qbyk Qb8R Qbym QbWX Qbbr Q7I QPb Qbcq QbgF Qbfu QFa QDp QbWT QbdT QRA Qas QT Qky QbW Qan QaF QbK Qao QaG Qfo Qzy QaE QaU Qos Q49 Qml QaM QQ QaH Qbd Qac Qai Qb5 Qcn QJ Qab Qaj QY QN QG Qay Qa6 QdA Q19 Qbz QbN Qbn QzT Qui QbzI QbzJ Qd3 QbTj Qbms.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhK4(head:S)cell dir floor packet stop(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaC s ev rec ->YcC bs tx msg fence first s ev ->YpD s ev rec -> (exists tail root stack,YaH s ev rec tail/\nested_frames root stack((ev,rec)::tail)) -> (forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yj pre=Yj en ->caller_path YjF(YDn second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbU ls rt ->reached(creation_body second)h YbU en ->Y3p u en mid y r ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YBT s pre ev rec ->Ye2 bs tx msg fence first pre ->Q pre ->evaluate(YbU,en)=(o,mid) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygin en mid ev bs tx msg fence first o ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y/\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycr y).
Theorem YhK5 cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Ysd msg tx s ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->Ybd start pl ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YhK4 head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0&Marks&_).
destruct(Ygx5 start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhK3 head s t op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yh(Yax op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):YkB s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkO bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Ms).
pose proof(YhJC s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->YaZ result ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(YkM s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.YdC in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(YhK2 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys s lower h pre false second result ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0 Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E)SP Nib(Yka input ctxt s0 k sys _ head D Root Path)PL FL O BA FB Gs). }
destruct(YRy h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_&St&_) &_) &_) &_&_&_&Y).
split;[exact(Catalog y _ Early eq_refl)|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAD _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yj pre=Yj en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Yog bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbU,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj y=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgY6 en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
split;[exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre y Y(Catalog pre None Exec Logic.I))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(YiI pre y ev rec(f_equal(@Yx _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YkM s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.YdC in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhJB s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E) (YQK _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow _(Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(Ygio en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End QbzK.
Module QbzL.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI QCi Qbdp Qbc8 QgL Qbbr QFG Q7I QbcB QbgL QdA QDp Qas QT QU Qky QbW Qan Qao Qah QaE Qgo QQ Qa9 Qjh Qai QJ QaV Qab QY Qnl QN QG Qa6 Qb2 QbjL QbjT Qui QzT QbWT Qd3 Qac.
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
Theorem YhK6 head cell dir floor packet stop input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in reached QG.entry_call start main sys ->reached main sys YbU en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yj pre=Yj en ->Live ev rec a pre ->YJP en x ev ->reached YbU en(Yh guestFn_get_account)g ->Ya g(strlit "addr")target ->Yct bs tx msg fence first en target ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop post.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post PL O BA FL SP Nib OriginHead Gpre.
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YJP pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YJP;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en), (f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(Ygcs s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
assert(Gg:Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop g).
{ refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre g _(proj1(proj2 Frame))(proj1(proj2(proj2 Frame)))_ _ _ Gpre).
- change(mapped(Yj pre));rewrite E;exact(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Site)).
- intros key _;unfold g;cbn[globals set_locals dec_clock];exact(f_equal(fun gs=>FLOOKUP gs key) (proj1 Frame)).
- unfold g;cbn[globals set_locals dec_clock];exact(f_equal(fun gs=>FLOOKUP gs(Yag true)) (proj1 Frame)).
- intros q B;apply(proj2(proj2(proj2 Frame)));intros i I;apply Yq3;[exact Fr|cbn in I;intuition lia|lia]. }
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z post eq_refl).
pose proof Le as((_& ((R&_) &_) & (Ix&_) &_) &_).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yem g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YpT g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygr g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgqA input ctxt s0 k lower sys head g z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val D M0 Sys Path U P Gg PL Before ltac:(lia)O BA FL SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
+assert(Key:Ycj g bs tx msg fence first target).
{ refine(Yci en g _ _ _ _ _ _ _ Mode).
intros owns Rt.
refine(Yje en g _ _ _ _ _ _ Rt(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Yq3;[exact Fr|cbn in I;intuition lia|lia]. }
destruct(YlY g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp&Kb).
refine(proj1(YgqK input ctxt s0 k lower sys head g z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val D M0 Sys Path U P Gg _ PL Before After O BA FL SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T))).
destruct Layout as(_&_&items&_&_&_&_&_&_&Seed).
destruct(R items Seed)as(prior& (rn&State) &Base).
exists prior;split;[exists rn,items;exact State|exact Base].
Qed.
End Loss.
End QbzL.
Module QbzM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi Qbc9 QW6 QUx Qbbr Q7I QbcB QFa QbwZ QDp QbWT Qas QT QU Qky QbW Qao QaE QaY QQ Qac QJ Qab Qaj Qbu Qadw QaQ QN Qa6 QbyT Qui QzT Qbyd.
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
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Theorem YhK7(start x t:S)ev rec ca kb:let a:=(ev+n2w 112)%w in mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya x(strlit "contract_address")ca ->Yx5 x(Y8(memory x)ev 168)ca ->Live ev rec a x ->evaluate(YuG,x)=(None,t) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n log<=floor ->w2n log<=w2n arr+128 ->G x ->G t.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga)Write Layout Low O Gx.
destruct(YkM x ev rec 112 Fr Gap(proj1(proj2 Wa))eq_refl)as(_&_&_&_&Cell).
unfold YuG in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")Yo3 p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as<-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[Yo3 extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look]. }
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z(set_locals(locals x)z)eq_refl).
exact(YhIm head x z ev Yo3 p l sh val bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet limit Before Low O ltac:(lia)M Fr(proj1(proj1(proj1 Cell)))Lx Enter Body(ex_intro _ ca(conj Arg Safe))Gx).
Qed.
Definition YhK8(start:S)kb(post last:S)ev rec ca o:Prop:=exists u w final,reached after_sender post Yhs u/\Yj u=Yj post/\ evaluate(YuG,u)=(None,w) /\reached after_sender post YgYU w/\ Ya w(strlit "contract_address")ca/\Live ev rec(ev+n2w 112)%w w/\ storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb/\ G w/\record_words post w rec/\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\ (exists owns,Y7 w bs tx msg fence first owns/\owns ca 24) /\ evaluate(YgYU,w)=(o,final) /\Yj last=Yj final.
Theorem YhK9(start:S)kb(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya post(strlit "contract_address")ca ->Yx5 post(Y8(memory post)ev 168)ca ->Live ev rec(ev+n2w 112)%w post -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) -> (exists owns,Y7 post bs tx msg fence first owns/\owns ca 24) ->storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgYJ post last o ->w2n log<=floor ->w2n log<=w2n arr+128 ->G post ->YhK8 start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Warm Low O Gp.
destruct(YgYY s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o M Fr Gap St Before After Key Safe L Flow Own Warm)as(u&w&final&At&Eq&Call&Site&Kw&Lw&Rest).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YkM s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya in Kw;rewrite(Yig _ _ _ _ Call)in Kw;exact Kw).
assert(SafeU:Yx5 u(Y8(memory u)ev 168)ca).
{ change(Yx5(Yj u)(Y8(memory(Yj u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u Fr Gap Cls Before After(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _(conj _ Rest)))))))).
all:pose proof(YjO start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)as Lu0.
- exact(YhIy s bs pl rows n bo arr tx log buf address msg fence first lo start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0).
- exact(YhK7 start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0 Low O(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit post u Eq Gp)).
Qed.
End Loss.
End QbzM.
Module QbzN.
Import QcY Qd1.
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
Import Qbc QCi QbaF Q7I QbcB QDp Qao Qah Qa9 Qaj Qnl QaQ QnK QzT QbUR QbhX Qui QcX Qas QT QU Qan QaE Qno QSQ QQ QbM Qac Qai QJ Qab QnN QY QN QG Qd3 QaV.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem YhKA head cell dir floor packet stop input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in Held en ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->G en ->G z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held(owns&R&Own)Live Run G PL O BA Low SP Nib OriginHead Ge.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YlG o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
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
assert(Rx:Y7 x bs tx msg fence first owns)by(exact(Yje en x _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YWy x bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk&Bk).
assert(Gy:G y).
{ refine(Ygmp bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head main sys(path_mapped _ _ _ _ M0 Sys)_ x y target _ At(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en x eq_refl Ge)Tk Bk eq_refl B).
intros x0 y0 rv AtW Gx Read0.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x0 D Hit)as(bs' &nib&BG&Nib0&_).
pose proof(Yka input ctxt s0 k sys after_block_read x0 D Sys AtW)as Eq.
pose proof(YaP _ _ _ _ AtW)as Cut;rewrite Read0 in Cut;cbn[snd]in Cut.
exact(YgI5 input ctxt s0 k lower head x0 y0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv D M0 Hit U P Gx PL Before ltac:(lia)O BA Low SP Nib0(Nib nib(eq_trans(eq_sym Eq)Nib0)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib0))Read0 ltac:(lia)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
lazymatch goal with|- G ?fin=>apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last fin eq_refl)end.
refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y last My Dom Byte _ _ _ Gy).
- intros key _;rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- intros q _;exact(f_equal(fun m=>m q)(f_equal fst Data)).
Qed.
End QbzN.
Module QbzO.
Import QcY Qd1.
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
Import QCi QbcC QW6 Qbyd Qfg Qbbr Qyu Q7I QbcB QbcQ QbnY QbmS QDp QE4 Qas QT QU Qe0 QbW Qan Qao QaE QQ Qa9 QYK Qac Qai QJ Qab QY QaQ QN QG Qa6 Qui QzT QbzM QbzN Qd3.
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
Local Abbreviation Cat:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhKB(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YU6 v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\ storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Cat v/\(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\ (exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YU6,v)=(o,final) /\Yj last=Yj final.
Theorem YhKC input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhK8 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->YhKB start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(u&w&fin&_&_&_&At&Key&L&LayoutX&Gw&_&High& (owns&R&Own) &Run&Exit)PL O BA LowFloor SP Nib OriginHead.
destruct(YgYa w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(YkM s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YgYv input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(YhO w en bs tx msg fence first owns eq_refl R)Own))Le Read)as((more&Rz&Oz) &Lz&Keep).
exists v,final;refine(conj(reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End))))))))).
- exact(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq w ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:Yr8 en z ws bs).
{ exact(YgyL ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work(ex_intro _ owns(conj(YhO w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhn w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z v eq_refl).
exact(YhKA head cell dir floor packet limit input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(YhO w en bs tx msg fence first owns eq_refl R)Own))Le Read PL O BA LowFloor SP Nib OriginHead(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit w en eq_refl Gw)).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(YcS s ev rec St)Q))).
- exists more;exact(conj(YhO z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End QbzO.
Module QbzP.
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
Import QbcS QFV QW6 Qbye QGM Qbbt Q7I Qbmv QI2 QDp Qas QZ QU Qao Q62 QaE QQ Qac QJ Qab QY QaQ QN QbcC QzT QbzO Qbyf QbyD QbYc QblX.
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
Local Abbreviation Cat:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhKD(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YHi v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Cat v/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl v ev i=Yl post ev i) /\ (exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YHi,v)=(o,final) /\Yj last=Yj final.
Theorem YhKE start kb post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhKB s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\Cat v/\reached after_sender post YU6 v/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl v ev i=Yl post ev i) /\YwW ev rec v last/\refund_path v last/\YsR v last ev) \/YhKD start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&Lv&Cv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgZB ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YSO post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Lv(conj Cv(conj At(conj Rec(conj Fields _)))))).
assert(Back:YwW ev rec v final).
{ refine(YgXJ ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Ykh List.In]in*;tauto. }
split.
{ exact(YxD ev rec v final last Back(YLd ev rec final last Exit(proj1(proj1 Back)))). }
split;[exact(refund_trans v final last(YhJ3 v final ev Fr(conj G(conj D(conj B W))))(YC7 final last Exit))|].
refine(Ygtn v final last ev _(Ygtm _ _ _ Exit)).
intros orig b t m f i cont a Frame Space Cls Away Watch.
refine(YgQu orig v b t m f i ev cont a Frame Space Away v final G D B _(conj Watch(YC7 v v eq_refl))).
intros x Free;apply W;intros j J;apply Free;cbn[Ykh List.In]in*;tauto.
- right;exists u,stop.
destruct(YgYz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YSO post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(Y0u start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhJ3 v u ev Fr Move)Lv)as StoredU.
assert(Cu:Cat u).
{ exact(YhIK head v u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit(path_mapped _ _ _ _ M At)Cv(YhJ3 v u ev Fr Move)ltac:(now rewrite(proj1 Move))). }
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Cu(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End)))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End QbzP.
Module QbzQ.
Import QcY Qd1.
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
Import QCi QbaF Qfg Qyu Q7I QbcB QbcX QbmX QDp QE4 Qas QT QU Qan Qao Qah QaE QQ Qa9 QYK Qac Qai QJ QaV Qab Qaj Qfn QY QaQ QN QG QbjT Qui QzT Qd3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition deploy_checks:=match Yh guestFn_account_deployable with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YhKF head cell dir floor packet limit input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->let Cat:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Cat en ->exists x last,Cat x/\reached(Yh guestFn_account_deployable)en deploy_checks x/\Ya x(strlit "addr")target/\ Held x/\C x/\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\ evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yj z=Yj last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns&R&Own)Live Run Cat PL O BA LowFloor SP Nib OriginHead Ge.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YlG o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(YgZN input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys(reached_trans _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al(ex_intro _ owns(conj(YhO en e bs tx msg fence first owns eq_refl R)Own))Le Get)as((more&Rm&Om) &Lm&High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Cm:Cat mid).
{
pose proof Le as((_&_& ((Ix&_) &_) &_) &_).
destruct(YWy e bs tx msg fence first target(ex_intro _ owns(conj(YhO en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk&Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaP _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
refine(proj1(YgqK input ctxt s0 k lower sys head e mid bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address lo target value D M0 Sys At U P(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit en e eq_refl Ge)_ PL Before After O BA LowFloor SP Nib OriginHead Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))).
destruct Layout as(_&_&items&_&_&_&_&_&_&Seed).
pose proof Le as((_& ((Rows&_) &_) &_) &_).
destruct(Rows items Seed)as(prior& (rn&State) &Base).
exists prior;split;[exists rn,items;exact State|exact Base]. }
exists x,last;split;[exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit mid x eq_refl Cm)|].
refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(YhO mid x bs tx msg fence first more eq_refl Rm)Om).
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
destruct(YWy e bs tx msg fence first target(ex_intro _ owns(conj(YhO en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk&Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaP _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
pose proof(Ygw4 input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.
End QbzQ.
Module QbzR.
Import QcY Qd1.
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
Import QCi QbcS QFV QW6 Qbyf Qbyg QbcZ Qbbr Q7I QbcB QDp QbWT Qas QZ QT QU Qky QbW Qan Qao QaE QQ Qa9 QYK Qac Qai QJ Qab QY QaQ QN QG Qa6 QzT Qui QbzP QbzQ Qd3.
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
Local Abbreviation Cat:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhKG(start:S)kb(post last:S)ev rec ca o:Prop:=exists x exit z v final,reached after_sender post deploy_checks x/\Ya x(strlit "addr")ca/\ Live ev rec(ev+n2w 112)%w x/\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Cat x/\(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl x ev i=Yl post ev i) /\ (exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) /\ evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\ Yj z=Yj exit/\reached after_sender post gc_t2 z/\ Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\ evaluate(gc_t2,z)=(o,final) /\Yj last=Yj final.
Theorem YhKH input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhKD s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->YhKG start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(w&fin&At&Key&L&Stored&Cw&Rec&Fields& (owns&R&Own) &Run&Exit)PL O BA LowFloor SP Nib OriginHead.
destruct(YgZQ w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YkM s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YhKF head cell dir floor packet limit input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(QbWT.YjO start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored) (ex_intro _ owns(conj(YhO w en bs tx msg fence first owns eq_refl R)Own))Le Read PL O BA LowFloor SP Nib OriginHead(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit w en eq_refl Cw))as(x&exit&Cx&SiteX&KeyX&Held&Lx&StoredX&Keep&Rest&Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YSO w x x ev rec Fr Gap Keep Self)as(Rx&Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj Cx(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End))))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End QbzR.
Module QbzS.
Import QcY Qd1 Qb8V.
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
Import QCi QbcS QFV QW6 QbaF Qbyh Qbcg Qbna Qfg Qbbr Qyu Q7I QbcB Qbck QbmS QDp Qbcn QE4 Qas QZ QT QU Qky QbW Qan Qao QaE QQ QYK Qac Qai QJ Qab Qaj QY QaQ QN QG Qa6 QzT Qui QbhX QbzR Qbz1 Qd3.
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
Local Abbreviation Cat:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhKI(start:S)kb(post last:S)ev rec ca o:Prop:=exists z v final,reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\ FLOOKUP(locals z)(strlit "deployable")=Some v/\ Live ev rec(ev+n2w 112)%w z/\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Cat z/\(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl z ev i=Yl post ev i) /\ (exists owns,Y7 z bs tx msg fence first owns/\owns ca 24) /\ evaluate(gc_t2,z)=(o,final) /\Yj last=Yj final.
Theorem YhKJ input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->aligned 3 ca ->YhKG s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->YhKI start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al(x&exit&z&v&final&At&Key&L&Stored&CatX&Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End)PL O BA LowFloor FB SP Nib OriginHead.
destruct(YkM s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q0&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q0(proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>Y7 u bs tx msg fence first owns).
set(Ok:=fun u:S=>Cat u/\C u/\Hold u/\Yr8 x u ws bs/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yj b=Yj a ->Ok a ->Ok b).
{ intros a b E(Ca&I&H&Band&Keep).
split;[exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit a b E Ca)|].
refine(conj(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I) (conj(YhO a b _ _ _ _ _ _ E H)(conj _ _))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by(split;[exact CatX|];exact(conj L(conj R(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YgZy _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Cm&Lm&Rm&Bm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YWy m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
pose proof(YgyW ws m y ca r bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
pose proof(Ygmo head m y bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first ca r(path_mapped _ _ _ _ Mx Mark)Cm Kb Km Write)as Cy.
assert(Oy:Ok y)by(split;[exact Cy|];exact(conj Ly(conj(Res owns Rm)(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q)))))).
destruct(Move y a Ea Oy)as(Ca&La&Ra&Ba&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)as(Held&Hb&Lb).
pose proof(YgyV ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
pose proof(YhJg head cell dir floor packet limit input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read PL O BA LowFloor FB SP Nib OriginHead Ca)as Cb.
exact(Move b exit Eb(conj Cb(conj Lb(conj(Held owns Ra)(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))))). }
destruct(Move exit z Ez Result)as(Cz&Lz&Rz&Bz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YSO x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj Cz(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End)))))))))).
- pose proof Lz as((_& ((R1&C1) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End QbzS.
Module QbzT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf3 Qbyi QbcS QFV QW6 Qbyf Qy3 Q7I QdA Qbmv QDp Qas QZ QT QU Qao QaE QQ Qac QJ Qab QY QaQ QN QzT QbzS QbyD.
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
Local Abbreviation Cat:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhKK(start:S)kb(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yh guestFn_increment_nonce)en/\ Ya en(strlit "addr")addr/\Yct bs tx msg fence first en addr/\ Live ev rec(ev+n2w 112)%w en/\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Cat en/\(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl en ev i=Yl post ev i) /\ (exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\ evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\ Yj after=Yj fin/\Ya after(strlit "contract_address")ca/\ Ya after(strlit "sender_address")addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem YhKL start kb(x z last:S)ls rt val addr ev rec ca o:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Yct bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhKI s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->YhKK start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&v&final&At&CA&Val&L&Stored&Cp&Rec&Fields& (owns&R&Own) &Run&End).
pose proof(Ygfv x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(Ygfy u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G) (conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D) (conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YgYz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(YSO p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
pose proof(Y0u start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhJ3 p en ev Fr G)Stored)as Storage.
pose proof(YhIK head p en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit Mp Cp(YhJ3 p en ev Fr G)ltac:(now rewrite(proj1 G)))as Ce.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ymo bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj Storage(conj Ce(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own)) (conj Body(conj Out(conj _(conj _(conj(reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End QbzT.
Module QbzU.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qlz QCi QgL QzY QTy QbcW Qfg Qbbr Qbf6 Qyu QFG Q7I QbcB QdA Qb3 QbcX QbmX QbgK QbmS QDp QE4 Qas QT QU QbW Qan Qao Qah QaE Qgo QQ Qa9 QYK Qai QJ QaV Qab Qaj QY QaQ QN Qkl QG Qae Qa6 QZ Qaa QzT Qro QbrU Qui Qbz0 Qd3 Qac.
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
Local Abbreviation Cat:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Theorem YhKM input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in reached QG.entry_call start main sys ->reached main sys nonce x ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->mapped x ->Ya x(strlit "addr")addr ->Yct bs tx msg fence first x addr ->Live ev rec a x ->(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Cat x ->exists u last v,Cat u/\ reached nonce x(Yh guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\ Yct bs tx msg fence first u addr/\Live ev rec a u/\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\(exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\ (forall q,w2n rec<=w2n q ->memory u q=memory x q) /\ evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yj t=Yj last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns&R&Own)Run PL O BA LowFloor FB SP Nib OriginHead CatX.
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->Yj g=Yj x ->Ya g(strlit "addr")addr ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Live ev rec a z/\Yfm g z bs tx msg fence first/\ forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(Yci x g bs tx msg fence first addr(Ya4 x g _ _ _ _ _ E)Mode)as Key.
destruct(YgZN input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_&Lz&High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg&St&_) & (_&aa&ak&Linked) & (Ix&Fields&_) &_) &_).
destruct(YlY g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk&Bk).
destruct(Yfq g ev rec St)as(sp&Sp&Low&Cap).
destruct(Ygj1 input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_&_&_&_&Preserve&_).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:Yem g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpT g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(YgRy input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaP _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Reads).
destruct(Ygr g bs tx addr Reads KeyArg)as(Kp&Kb).
exact(Y9u input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(Ygg2 x t rv addr M Arg _ Run)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&Key&Out&Edit&End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid&Preserve&High).
destruct(YgZM s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(YhO x g bs tx msg fence first owns E R))as(more&Rz&Ext).
assert(KeyU:Yct bs tx msg fence first u addr).
{ apply(YgL z u _ _ _ _ _ addr Keep).
apply(Ymo bs tx msg fence first g z addr Preserve).
exact(YgL x g _ _ _ _ _ addr(Ya4 x g _ _ _ _ _ E)Mode). }
assert(Cu:Cat u).
{
pose proof Layout as(_&_&catalogItems&_&_&_&_&_&_&Seed).
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_& ((Rows&_) &_) & ((Ix&_) &Fields&Links) &_) &_).
pose proof(Rows catalogItems Seed)as Rg.
destruct(Y6F g bs pl rows n bo arr tx log buf address msg fence first lo catalogItems Rg Ix Fields Links)as(Tables&_).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
pose proof(Yh5G input ctxt s0 k head cell dir floor packet limit sys g z val lower bs pl rows n bo arr tx log buf address msg fence first lo catalogItems addr D Sys Path U P Get(N.le_trans _ _ _ Time T)Floor Before After Tables Addr(YgL x g _ _ _ _ _ addr(Ya4 x g _ _ _ _ _ E)Mode)Rg PL O BA LowFloor SP Nib OriginHead(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit x g E CatX))as Gz.
destruct Out as[Ptr EndU Al Growth Keys Dom Byte Old _].
pose proof Mid as((_&_& ((Iy&_) &_) &_) &_).
pose proof(proj1 Iy)as RM.
pose proof RM as(h&_&_&_&H&_&_&BT&TF&FM&MT&FH&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
refine(YhJd head z u hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit(YI _ _ _ _ Get(path_mapped _ _ _ _ M Visit))Ptr EndU Al Growth Dom Byte _ Before ltac:(lia)LowFloor O BA FB _ _ _ RM Gz).
- intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros;apply Old;lia.
- unfold Yl;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- unfold Yl;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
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
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_&_& (Ix&_) &_) &_).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
enough(Band:Yr8 g z ws bs)by exact(Band q0 ltac:(lia)High0).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yem g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(YpT g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(Ygr g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Ygvx input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Get(N.le_trans _ _ _ Time T)Work Floor addr Kp Kb Addr Low Top(proj1(proj1 Ix))).
+pose proof(Yci x g bs tx msg fence first addr(Ya4 x g _ _ _ _ _ E)Mode)as Held.
destruct(YlY g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Ygw4 input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
exists u,last,v;split;[exact Cu|].
refine(conj At(conj Key(conj KeyU(conj Finish(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))))).
destruct(Yfq s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End QbzU.
Module QbzV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfs Qaa Qao QbW Qkj QZ.
Import Parameters.
Import QbyE QbYc Q7I QPb QdH Qjl Qbmv Qas Qds.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbyF QbQu QbrZ Qui QjZ Qe0 QaG Qdf QnO Qbu Qb0.
Lemma YhKN(origin u t:S)bs pl rows n bo arr tx log buf address msg fence first lo ev rec a:let builder:=BuilderKeyBuffer buf in YH ev ->w2n rec+104<=w2n ev ->Yfy origin bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u ->Ybu t bs pl rows n bo arr tx log builder msg fence first ->YaC t ev rec -> (forall q,scratchStart<=w2n q ->memory t q=memory u q) ->YbG t msg ->YrV u t bs tx msg ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros builder Fr Gap Live(Tables&_)St High Order Re.
pose proof(YcS t ev rec St)as Lo.
pose proof(YhIM origin u bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Lo Gap Live)as Joint.
destruct(Re(YRR u bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Keep).
refine(Yh5O t ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fr Lo Gap(proj1 St)_).
destruct Live as((_& (_&aa&ak&_&_&A&B) &_) &_).
assert(E:forall i,i=168 \/i=176 ->Yl t ev i=Yl u ev i).
{ intros i I;apply High;destruct Fr as(L&H&_);change scratchEnd with 2965299200 in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ybh;unfold Y8 in*;unfold Yl in E,Keep;split;rewrite E,Keep by auto;assumption.
Qed.
Lemma YhKO(pre t:S)bs pl rows n bo arr tx log builder msg fence first ev rec:YaC pre ev rec ->YuC bs pl rows n bo arr tx log builder msg fence first pre ->YsR pre t ev ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros St(Tables&c&r&aa&ak&Fr&Low&Gap& (E&R&_) &Linked)Tail.
pose proof(proj1 St)as(E0&R0&_);unfold YF in*.
rewrite E0 in E;injection E as<-;rewrite R0 in R;injection R as<-.
pose proof(YhIN pre t ev rec 168 bs tx msg fence first Fr Gap St(or_introl eq_refl)Tail)as(A&New&Path).
pose proof(proj1(YhIN pre t ev rec 176 bs tx msg fence first Fr Gap St(or_intror eq_refl)Tail))as B.
destruct(YhIL pre t Path)as(D&Byte&K).
pose proof(Ygx9 pre t Path)as Keep.
assert(Keys:forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals pre)k).
{ intros k I;apply K;apply in_or_app;now left. }
split.
- exact(YUp pre t _ _ _ _ _ _ _ _ _ _ _ _ Tables Keys D Byte Keep).
- exists ev,rec,aa,ak;refine(conj Fr(conj Low(conj Gap(conj(proj1 New)_)))).
exact(YzV pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Keys D Byte Keep ltac:(intros i[->| ->];assumption)).
Qed.
End QbzV.
Module QbzW.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLN QCT QW6 Qbyo Qbkj Qbkk QzY Qy3 Qbyq Qbyr QNq Q7I QbgM QdA Qb3 QDp QbWT Qas QZ QT QU QbW Qan QaF Qaa Qao QaE QQ Qa9 Qac Qai QJ Qab Qaj QY QaQ QN Qkl Qdf QG Qay QzT Qui QbzT QbzU QbrW Qd3 Qjl QbzV.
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
Local Abbreviation Cat:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhKP(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Cat after/\ YuC bs pl rows n bo arr tx log builder msg fence first after/\ Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl u ev i=Yl post ev i) /\ (exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ YaC after ev rec/\ storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yof s after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q ->memory after q=memory u q) /\ Yn9 u after bs tx msg fence first/\ Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\ Yct bs tx msg fence first after addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem YhKQ input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped start ->w2n(YD bs)+64<=w2n log ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->YhKK s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->exists hit,YhKP start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Stored&Ce&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End)L0 PL OutLog BA FL Nib OriginHead SP FB.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(YhKM s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec en fin rv addr ca D Sys(reached_trans _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead Ce)as(u&t&v&Cu&At&A&KeyU&Lu&StoredU& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(YhJJ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT&Step).
destruct(Ygj4 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(Yfc u t after bs tx msg fence first Keep(Ya4 t after _ _ _ _ _ E))as Pres.
assert(Commit:Cat t/\YrV u t bs tx msg).
{ refine(Yh5J input ctxt s0 k head u t bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address addr v D M0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At))Cu _ PL Before After OutLog BA FL Order KeyU A Edit).
destruct StoredU as(_&_&items&_&_&_&_&_&_& (prior& (rn&State) &Fl)).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl]. }
destruct Commit as(Ct&Reads).
exists hit,u,after,stop,addr;split.
{ exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit t after E Ct). }
split.
{ exact(Y4x bs pl rows n bo arr tx log builder msg fence first t after E(YhKN s u t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Gap Lu Tables St High(proj1(proj1(proj2 Ct)))Reads)). }
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yef t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(YeB t after ev rec Data St)|].
split;[exact(YjO start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(YgsP s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QNq.YlS(Yj t)(Yj after));rewrite E;repeat split;intros;reflexivity. }
split.
*destruct(Yfq s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(YgV t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yl st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgL u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End QbzW.
Module QbzX.
Import Qno.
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
Import QCi Qnd Qbc5 QB4 QXM Qbyj Qbyk Qb8R Qbym QbWX Qbbr Q7I QPb Qbcq QbgF Qbfu QFa QDp QbWT QbdT QRA Qas QT Qky QbW Qan QaF QbK Qao QaG Qfo Qzy QaE QaU Qos Q49 Qml QaM QQ QaH Qbd Qac Qai QJ Qab QY QN QG Qay Qa6 QdA Q19 Qbz QbN Qbn QzT Qui QbzI QbzJ Qd3 QbTj Qbms Qjl QbyE Qby2.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhKR(head:S)cell dir floor packet stop(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaC s ev rec ->YcC bs tx msg fence first s ev ->YpD s ev rec -> (exists tail root stack,YaH s ev rec tail/\nested_frames root stack((ev,rec)::tail)) -> (forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yj pre=Yj en ->caller_path YjF(YDn second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbU ls rt ->reached(creation_body second)h YbU en ->Y3p u en mid y r ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YBT s pre ev rec ->Ye2 bs tx msg fence first pre ->Q pre ->evaluate(YbU,en)=(o,mid) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygin en mid ev bs tx msg fence first o ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.
Theorem creation_dispatch_reads cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Ysd msg tx s ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->Ybd start pl ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YhKR head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0&Marks&_).
destruct(Ygx5 start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhI5 s t op bs pl rows n bo arr tx log builder msg fence first Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yh(Yax op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):YkB s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkO bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Ms).
pose proof(YhJC s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->YaZ result ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(YkM s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.YdC in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(YhK2 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys s lower h pre false second result ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0 Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E)SP Nib(Yka input ctxt s0 k sys _ head D Root Path)PL FL O BA FB Gs). }
destruct(YRy h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&_).
pose proof(YhIM s y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as Jy.
exact(conj(proj1 Jy)(proj1(proj2 Jy))). }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAD _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yj pre=Yj en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Yog bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbU,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj y=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgY6 en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
pose proof(YhIM s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as J.
exact(Y4x bs pl rows n bo arr tx log builder msg fence first pre y Y(conj(proj1 J)(proj1(proj2 J)))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YkM s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.YdC in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhJB s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E) (YQK _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow _(Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(Ygio en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End QbzX.
Module QbzY.
Import QcY Qd1.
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
Import Qbf8 QbnW Qbyi Qbcs QbdO QXM Qbyn QbdQ QgL Qbye Qbyf QbfL Qbyo QbnX Qbyp QbdS Qbyd Qbyh Qbkj Q19 Qy3 Qbys QbgL QdA Qbmv QDp Qas QZ QT QU Qaw Qhw QbW Qv8 Qan QaF Qaa QbK Qao QbN QaG Qfo QaE QaU QbEx Qcr Qbn QQ Qa9 Qbz Qbd Qac Qai QJ Qab QY QN Qdf QG Qay Qio QzT QbzE QbzK QbzL QbzM QbzO QbzP QbzR QbzS QbzT QbzW QbyD Qd3 Qjl QbzV QbyF QblX QblZ QbzX.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhKS(head:S)cell dir floor packet limit(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec after stop o ca sender,Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->YggY y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaC after ev rec ->Ybu after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Yct bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Ycj after bs tx msg fence first ca ->YpD after ev rec ->Yl after ev 216=panSem.Word(n2w 0) -> (exists tail root stack,YaH after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Q after ->Yof s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first after ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.
Theorem YhKT head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->YhKS head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhKR head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold YhKR.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit)Gpre.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YhJI s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
pose proof(YhK6 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh0.
destruct(Ygj2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(Ygtp _ _ ev o Mp Flow Tail)as[Reject|Warm].
- assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
exact(YhIO s _ y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep LivePost(creation_packet_exit u en mid y _ last ev r Me F Out Exit Reject)).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(YgaC h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Ydf prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start _ Yz M Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb6 h Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(Ygbl h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(Ygbp h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(YhKC s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow(YhK9 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Stack Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm ltac:(lia)ltac:(lia)Gpost)PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Alive.
destruct(YhKE s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Before After Flow Alive)as[(v&Lv&Sv&Gv&ToV&Rec&Handles&Reject&Path&TailR)|Deploy].
{ assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
exact(YhIO s v y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Lv(creation_packet_exit u en mid y v last ev r Me F Out Exit TailR)). }
assert(OriginKey:Yct bs tx msg fence first s addr).
{ destruct Target as(pm0&addr0&P0&A0&K0&Loc).
destruct Key as(_&pm&Ptr&MsgAt).
pose proof Live as(((_&_&_&Slot) &_&_&Msg&High) &_).
unfold Yl in P0,A0,Slot,Ptr,MsgAt.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
assert(F:Yl pre pm0 32=Yl s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yl in F;rewrite F,A0 in MsgAt;now injection MsgAt as<-. }
pose proof(YhKH s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Deploy PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Checks.
pose proof(YhKJ s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Before After Layout Mp Fr Sep Stack Align Checks PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead)as Collision.
pose proof(YhKL s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YhKQ s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o D Sys Site(reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)as(hit&entry&after&stop&sender&Gaft&ReadA&LiveU&Band&Slots&Held&Tables&St&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
exact(YhKO after y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec St ReadA(creation_packet_exit u en mid y after last ev r Me F Out Exit(Ygtn after stop last ev(Ygtr after stop ev o Ma Flow RunA) (Ygtm _ _ _ Final)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgU8 prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yl after ev i=Yl entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(Ygga _ _ _ _ _ _ _ Out Body(eq_trans Exit Final)) (reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step ReadA Gaft).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YUn _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(Ygbr _ _ _(proj1 Me)_ _ Caller).
*unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(Yqt s after ev rec _ _(proj2(proj2 Chain)) (proj1(YqG _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yo by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End QbzY.
Module QbzZ.
Import QcY Qd1.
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
Import QbfD Qbfp Qbyc Qbnf Qbyt QHA QbfW Qblx QzY QbWT Qhh Qbj QEK QzQ QaV Qnl Qkl Qba Qbz8 QbzD QzT Qui Qd3 Qbf8 QbnW Qbyi Qbcs QbdO QXM Qbyn QbdQ QgL Qbye Qbyf QbfL Qbyo QbnX Qbyp QbdS Qbyd Qbyh Qbkj Q19 Qy3 Qbys QbgL QdA Qbmv QDp Qas QZ QT QU QbW Qv8 Qan QaF Qaa QbK Qao QbN QaE QQ Qa9 Qbz Qac Qai QJ Qab QY QN Qdf QG Qay Qjl QbzY Qbwz QbTy Qcn.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhKU(head:S)cell dir floor packet stop(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached Yz s Yfj z/\evaluate(Yfj,z)=(Some(panSem.Return v),last) /\ mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ YiW z(strlit "csnap"::YfT) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yl z m 16=panSem.Word sender/\Yl z m 32=panSem.Word ca/\ Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yct bs tx msg fence first z sender/\Ycj z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ scratchStart<=w2n rec/\YaC a ev rec/\YaC z ev rec/\ YpD a ev rec/\Yl a ev 216=panSem.Word(n2w 0) /\ (exists tail root stack,YaH a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\ storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yof s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl z m 152=Yl z ev 168 ->Yl z m 160=Yl z ev 176 -> (exists e c,Ya7 last e c) ->YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first last.
Theorem YhKV head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence -> (exists e c,Ya7 t e c) ->YhKU head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhKS head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Post Next. unfold YhKS.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step Ra Ga.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(Ygym a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(Yggj a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(Ygh3 en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(Yguj input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhIx input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
pose proof(YhJv head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz&Replay).
destruct(Yfq a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(YghM a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
pose proof(guard_reads a z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec Ra(proj1(proj1 Stack)) (proj1 Tz)Ready Fr Lo Gap Hi(proj1(proj1(proj2 Gz)))Replay)as Rz.
destruct(YggK en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
exact(Y4x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z y E Rz). }
apply(Y4x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first last y(eq_trans Back Exit)).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach(reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfT ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
pose proof(proj1(proj2 Fr))as TopEv;change scratchEnd with 2965299200 in TopEv.
refine(Next a z last ev rec ca sender sp m v _ _ _ _ Rz Gz).
2:{ unfold Yl;rewrite(Hi(ev+n2w 168)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact AtA. }
2:{ unfold Yl;rewrite(Hi(ev+n2w 176)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact AtB. }
2:{ destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];[|congruence].
destruct Post as(e&c&S0).
exists e,c;exact(Yrh t last e c(eq_sym(eq_trans(End w Ret)(eq_trans Back Exit)))S0). }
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
split;[unfold Yl;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yl;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgL a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yje a en bs tx msg fence first owns R(YbJ _ _ _ _ NextA) (reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End QbzZ.
Module Qbza.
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
Import QZ QT QU Qaa Qao QQ Qm4 Qju QN Qar QwY Qjf QiS QJ QGm Qnw Qbu Qcl QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhKW input ctxt s0 k(s opened entry:S)m ev child cr aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_open)s ->mapped s ->YZ s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->Ya s(strlit "msg")m ->Ya s(strlit "kind")(n2w 2) ->Yl s m 152=panSem.Word aa ->Yl s m 160=panSem.Word ak ->w2n aa+32<=scratchStart ->w2n ak+32<=scratchStart ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->YH child ->w2n cr+104<=w2n child -> (forall a,~YKi cr a ->memory entry a=memory opened a) ->Yl entry child 168=panSem.Word aa/\Yl entry child 176=panSem.Word ak.
Proof.
intros D Site M(hp&fp&sp& (Hp&Fp&Sp) &Ord)Ev Ptr Room Msg Kind AA AK BA BK Open Fr Gap Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&Floor&Low&_).
assert(P:YaI s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
pose proof(YHC s opened ev m fp m _ _ M Ev Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybt s m 120)Open)as CodeRoom.
assert(LA:Y8(memory s)m 152=aa)by(unfold Y8;unfold Yl in AA;rewrite AA;reflexivity).
assert(LK:Y8(memory s)m 160=ak)by(unfold Y8;unfold Yl in AK;rewrite AK;reflexivity).
destruct(Yczw input ctxt s0 k s opened m(n2w 2) (ValWord child)hp fp m D Site Kind Msg P Ord(N.le_refl _)Room CodeRoom ltac:(intros i[-> | ->];[rewrite LA;exact BA|rewrite LK;exact BK])Open)as(c& [= <-] &_& (CA&CK) &_&_).
assert(Above:forall i,i=168 \/i=176 ->Yl entry child i=Yl opened child i).
{ intros i I;apply Keep;intros(j&J&Eq);apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !Above by auto;rewrite !Ybt,CA,CK,LA,LK;auto.
Qed.
End Qbza.
Module Qbzb.
Import QcY Qd1.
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
Import QCT QgL QH1 Qbkj Qbkk QzY QbnQ QbnN QEk QbnM QdA Qb3 QDp Qas QZ QT QcQ Qcf QcF QiS Qan Qaa Qao QaG Qah QaE QbJ QQ QbM Qac Qai Qzv Qaf QJ Qab QY QN Qdf QG QbyI Qbz3 Qbz4 Qbz6 QzT Qui Qby0 Qd3 QbWX Qb8t QbyK QbyN QbyM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yys pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yof origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhKX head cell dir floor packet stop parent sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->Yeq(w2n cr)(globals entry) ->Yhw entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yl entry cm 16=panSem.Word sender ->Yl entry cm 32=panSem.Word recipient ->Yct bs tx msg fence first entry sender ->Ycj entry bs tx msg fence first recipient ->YF origin parent ->YfY origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Y3M start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry ->YLD entry bs tx msg ->YhIT pre bs pl rows n bo arr tx log builder msg fence first final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Parent Packet L0 PL Out BA FL Nib OriginHead Input FP FB Gentry Reads.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YhIb pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YQW pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yj p)child);now rewrite E).
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yci entry p _ _ _ _ _ _(Ya4 entry p _ _ _ _ _ E)C)as Key.
pose proof(YghH input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgL entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E Gentry)as Gp.
pose proof(YhIR head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main Pro)Layout Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgL entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A) (or_intror Key)Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as KeepCatalog.
refine(YhIY pre bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _ Low(YhIZ pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Init Reads))Body Flow Cut _).
- change(Yhw(Yj p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbD _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qcf.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(Yftx input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya8 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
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
End Qbzb.
Module Qbzc.
Import QcY Qd1.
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
Import QCT Qbnd Qbne QHh Qbyu Qbff QHj Qbfe Qbkk QbWX Qxj QbgP Qb3 QbnL Qag Qjv Qb5 Qab Qae Qar Qbfp Qbyc Qbnf Qbyt QbfW Qblx Qbkj QzY Q19 QdA QDp QbWT Qas QZ QT Qan QaF Qaa QbK Qao Qbj QaE QQ Qbz Qai QJ QaV QY QN QG Qba Qah QJM QzT Qby0 Qbz7 Qd3 Qb2 QbzZ Qbza Qbwz Qbzb Qbya QbyK QbtZ Qbg6 Qui QbrC QeG QaG Qnw Qcl Qbu QbJ.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guestAst Yi.
Theorem YhKY head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycr s ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybd boot pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ boot))YaG ->Y3M boot pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhKU head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_)L0 PL Out BA FL Nib OriginHead Input FP FB.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
unfold YhKU.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior)AA AK Post ReadZ Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YghC Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZA input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWX op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YNV bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWW op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Yn9 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya4 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yl;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Yct bs tx msg fence first entry sender).
{ exact(YgL z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key Yrt ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)QJM.YZB key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:Yof s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Ygxu s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al(conj(N.le_refl _)Lim) (eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
assert(Ge0:Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry).
{ refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z entry Mz(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))_ _ _ Gz).
- intros key I0;rewrite G,<-Ge.
refine(Yap key Yd21 _(Yh guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- rewrite G,<-Ge.
refine(Yap(Yag true)Yd21 _(Yh guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);vm_compute;reflexivity.
- intros;apply Lower;lia. }
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YhG7 z bs pl rows n bo arr tx log builder msg fence first ev ReadZ Ez)as(aa&ak&Linked).
destruct(YhIu z bs pl rows n bo arr tx log builder msg fence first ev aa ak Linked)as(BA0&BK0).
destruct(YhKW input ctxt s0 k op opened entry m ev child cr(Y8(memory z)ev 168) (Y8(memory z)ev 176)D(reached_trans _ _ _ _ _ _ Site Path)Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Ptr)Bound Msg Tag ltac:(unfold Yl;rewrite Me;exact(eq_trans AA(Ybt z ev 168)))ltac:(unfold Yl;rewrite Me;exact(eq_trans AK(Ybt z ev 176)))BA0 BK0 Open Fc Gap Other)as(AddrA&AddrK).
assert(Mode:YzI entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D Root(or_introl eq_refl))as Emp.
destruct(Yh9b input ctxt s0 k lower entry final child cr out m D Map Root Emp Act C Fc Gap Bottom Link Mode U P TimeE Call)as(Ef&Cf&_&KeepF).
assert(Reads:YrV z entry bs tx msg).
{ destruct(proj1 Tbl)as(p&old0&fresh0&warm0&Lay).
pose proof(proj1 Lay)as Ptr0;unfold Yn in Ptr0,H;rewrite H in Ptr0;injection Ptr0 as<-.
refine(Yh4r z entry bs pl rows n bo arr tx log builder msg fence first hp hp old0 fresh0 warm0 Lay(Hp hp H) (N.le_refl _) (eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))_).
intros q I;apply Lower;pose proof(Yt4 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q I);lia. }
pose proof(YhKX z bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop parent sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke E0 Good L0 PL Out BA FL Nib OriginHead Input FP FB Ge0(proj1(Reads(head_reads z bs pl rows n bo arr tx log builder msg fence first ReadZ))))as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(L:forall i,i=168 \/i=176 ->Yl last child i=Yl entry child i).
{ intros i I;destruct(YfRZ child cr i Fc Gap I)as(Away&Hi).
unfold Yl;rewrite(f_equal fst End:memory last=memory final).
apply KeepF;first[lia|now right|left;right;exists i;auto|exact Away]. }
refine(YhIv z last bs pl rows n bo arr tx log builder msg fence first ev child cr _(proj1(proj1(proj2 Gz))) (proj2(proj2 Linked))_ _ Fc Bottom Gap(eq_trans(L 168(or_introl eq_refl))AddrA)(eq_trans(L 176(or_intror eq_refl))AddrK)Post).
- refine(YhIV z bs pl rows n bo arr tx log builder msg fence first final last End _ _ Final).
+rewrite Dl,Df,(YbJ _ _ _ _ At);exact(YbJ _ _ _ _ Reach).
+rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- unfold YF;now rewrite(f_equal snd End:globals last=globals final).
- now rewrite(f_equal snd End:globals last=globals final).
Qed.
End Qbzc.
Module Qbzd.
Import Qno.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbm5 QbvS Qbvm Qbvs Qbvt Qbvq Qbvp QmI QDp QcI QT Qaw Qan FrameIterationWork Qa4 Qcm QaE Qbq QaR QQ QaH Qai Qaz QJ QY QN QG Qap Qay Qd3.
Import Qas Qjl Qbuv QbwD Qac QbwE Qbwy Qa9 Qcp QbTj QeQ Qnd Qby0 QbWT QbyH Qb8R Qbfu Qos QbbM Qae Qab Qb6 QbT Qui Qbyb QbWY QbWX QbTy QzT Qbzc QbzZ QbzY QbzX Q4y.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation lo:=(w2n packet+96).
Lemma YhKZ input ctxt s0 k lower sys cut x y kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->mapped head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->lower<=cut ->Y3M start pl ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrc head cut ->Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ye2 bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY x bs pl rows n bo arr tx log buf address msg fence first lo ->Ywj start y bs tx msg fence first ->YbZ start y ->evaluate(YR,dec_clock x)=(None,y) ->source_work YE YR(dec_clock x)=Some j ->YhEK YhDT(dec_clock x)y j -> (YbH(dec_clock x)y j ->YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y) ->YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.
Proof.
intros D Start main M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt G Ready Layout Logs Sep Bank Run W Case Rest.
pose proof(path_mapped _ _ _ _ Mh(Ycl head x Pr))as Ma.
destruct(YhEr(dec_clock x)y j Ma Run W Case)as[Finish|(pc&b&u&Pc&Fetch&Price&Kind&Site&Call&End)].
{ exact(Rest Finish). }
set(en:=Ybj(YaX(dec_clock x))pc)in*.
destruct(Yfe x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _(Ycl head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(proj2(proj2(Earlier x Pr On Lt)))as Joint.
assert(Fund:Yvk start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,x;exact(conj Le(conj Pr(conj On(conj Lt(conj eq_refl(conj Earlier Past)))))). }
rewrite Start in M,U,P,Sys,Input,Layout,Fund,Nib.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:destruct(classic(w2n b=241 \/w2n b=242))as[Paid|Last].
all:apply(Y4x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u y End).
3:{ assert(Create:w2n b=240 \/w2n b=245)by lia.
destruct Bank as(ev&rec&tail&root&stack& (St&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Sub.
pose proof(YpP _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)as J.
pose proof(YjO _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)as L.
pose proof(Ywx bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as H.
assert(Floor:w2n YG<=w2n bs)by lia.
refine(creation_dispatch_reads cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yac guestAst _ s0 D)U P Sys Path Hit Time Fund Floor KeyGap Create Fetch Call After B J(Y8B msg tx x en eq_refl(proj1(proj2 G))) (Yog bs tx msg fence first x en eq_refl Ready)L H SP PL ltac:(lia)ltac:(lia)BA Bo Nib(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G)_).
refine(YhKT head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(Yka input ctxt s0 k sys _ head D Sys Path)SP Bo _).
refine(YhKV head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(Yka input ctxt s0 k sys _ head D Sys Path)SP Bo(ex_intro _ ev(ex_intro _ rec(Yrh y u ev rec(eq_sym End)St)))_).
refine(YhKY head cell dir floor packet stop input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf address msg fence first lo kb D U P Sys Sub Time Floor SP B After L H _ eq_refl PL O BA Low Nib(Yka input ctxt s0 k sys _ head D Sys Path)Input Pl Bo).
destruct J as(_& (c&r&a&d&Fr&Lo&Gap&Stack&_) &_).
exists c,r;auto. }
2:{
destruct Bank as(ev&rec&tail&root&stack& (St&_) &_).
exact(YhIw cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yac guestAst _ s0 D)U P Sys Path(reached_trans _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Paid Fetch Call After B(YpP _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint) (Y8B msg tx x en eq_refl(proj1(proj2 G))) (Yog bs tx msg fence first x en eq_refl Ready) (YjO _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout) (Ywx bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)SP eq_refl PL O BA Low Nib Input Pl Bo(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G) (ex_intro _ ev(ex_intro _ rec(Yrh y u ev rec(eq_sym End)St)))). }
destruct Bank as(ev&rec&tail&root&stack& ((E&R&_) &_) &Nest&Spill&_).
destruct(proj2 Sep ev rec tail(conj E(conj R Spill)))as(owns& (hp&_&_&_&Ptr&Al&Cap&_) &_).
assert(Hp:Yn u hp)by(change(Yn(Yj u)hp);rewrite<-End;exact Ptr).
exact(YhIQ(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yac guestAst _ s0 D)U P Sys Path(reached_trans _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Quiet Fetch Call After B(YpP _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint) (Y8B msg tx x en eq_refl(proj1(proj2 G))) (Yog bs tx msg fence first x en eq_refl Ready) (YjO _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)SP(ex_intro _ hp(conj Hp(conj Al Cap)))PL Input).
Qed.
End Switch.
End Qbzd.
Module Qbze.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbvp QbRt Qbfu Qgz Qaa QfC QbN QaG Qbz Qbd QAt Qcn QN Qa3 Qae Qsf Qbvo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Qbvr Qbgb QbxO QbxN Qui QQ QZ Qao Qad Qb5 Q4y QbxP Qab Qgj.
Import QbxQ QbwH QYz QbxR QtN.
Definition YhKa(s t:S):Prop:=forall child rec p r tail,YaH s child rec((p,r)::tail) ->Ya7 t p r/\ Yvi t p r/\YcF t p r/\YyV t tail/\ exists l,YDQ t p r l/\Yl t p 88=panSem.Word l.
Lemma YhKb(start s en z t:S)child top ev rec tail bs tx msg fence first hp:Ywj start s bs tx msg fence first ->YhKa s t ->YaH s child top((ev,rec)::tail) ->YkR s en ->Ye2 bs tx msg fence first s ->Ysx s ->Yn s hp ->w2n msg+176<=scratchStart ->mapped z -> (Yj t=Yj z \/exists h u,Yj h=Yj z/\ evaluate(YxM,h)=(None,u) /\Yj t=Yj u) ->YJv en z ev rec bs tx msg fence first -> (return_view z ev rec ->YhH4 s z ev hp) ->Yu2 t ev rec tail.
Proof.
intros(((c&r&frames&root&stack&Live&Nest&Ch&_) &X) &CR)Next Current(High&_)Read Old Hp Low M End Exit Origin.
destruct(Next child top ev rec tail Current)as(New&Ex&Full&Tail&l&Place&Slot).
pose proof Current as(E&R&Chain).
pose proof(proj1 Live)as(V&C&_);unfold YF in V,E.
rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
pose proof(Ymx s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
destruct(X c r _ Current)as((old&_& (_&Tl&_) &_) &_).
pose proof(YhE8 s c r _ bs tx msg fence first hp Current Read(CR c r _ Current)Hp)as Below.
inversion Nest as[|root' stack0 p' pr' tl ch rc NP Frc BelowC Gapc];subst.
destruct(YaL _ _ _ NP)as((Fr&Gap&_) &_).
pose proof(proj1 Frc)as Bottom.
assert(St:Ycr t).
{ exists ev,rec;refine(conj Fr(conj _(conj Gap New)));lia. }
destruct(Ygk0 en z t ev rec bs tx msg fence first Low M St End Exit)as((_&Obs&_) &_).
assert(Post:forall a,YhH0 ev rec a ->memory t a=memory z a).
{ intros a Watch.
destruct End as[F|(h&u&H&Run&U)].
- now rewrite(f_equal(@memory 64 _)F:memory t=memory z).
- assert(Mh:mapped h)by(change(mapped(Yj h));now rewrite H).
assert(L:Ya7 u ev rec)by(change(Ya7(Yj u)ev rec);now rewrite<-U).
rewrite(f_equal(@memory 64 _)U:memory t=memory u),<-(f_equal(@memory 64 _)H:memory h=memory z).
exact(proj2(proj2(YhH1 h u ev rec Mh Fr Gap L Run))a Watch). }
specialize(Origin(ex_intro _ t(ex_intro _ l(conj Full(conj Slot(conj Place Post)))))).
split;[exact Full|split;[exact Tail|]].
refine(YhEx t ev rec tail _ Full Tail).
refine(YhE9 s t ev rec tail hp(proj1(proj1(Old c r _ Current)))_ _ _).
- intros p q I;exact(Below p q(or_intror I)).
- intros p q I.
destruct(Ymd _ _ _ _ _ NP p q I)as(Above&Fp).
refine(Y4h s t ev p q _ Fp Above(Tl p q(or_intror I))).
intros a A;rewrite Obs;[apply High;change(w2n Yy)with scratchStart;lia|].
split;[now right|intro Bad;subst a;rewrite Yo in A by(pose proof(w2n_lt ev);lia);lia].
- intros b len Alloc;apply Origin.
exact(proj1(YhGz z t ev rec Fr Full(fun a W=>Post a(or_introl W)))b len Alloc).
Qed.
End Qbze.
Module Qbzf.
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
Import QeU Q9e QgP QZ QT Qaa Qao QaG QaU QaY QQ QdM Qej Qcn QJ QCf QmL QN Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QtN.
Definition YYW(s t:S)ev:Prop:= (forall i,i=8 \/i=88 \/i=232 ->Yl t ev i=Yl s ev i) /\ exists sp cap,Yl t ev 16=panSem.Word sp/\Yl t ev 232=panSem.Word cap/\w2n sp<=w2n cap.
Lemma push_slots(s t:S)ev r:mapped s ->YH ev ->YF s ev ->Yg8 s ev ->Yi5 s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r -> (exists rv,r=Some(panSem.Return rv)) /\globals t=globals s/\YYW s t ev.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top)Fit Width Run Flow.
unfold Yi5,Ybn in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YRt s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(Full&_);lia. }
destruct(YdfM s t ev base sp cap fp top rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)Low Gap Hi Lo Floor Ordered Top Width Run)as(G&_).
split;[now exists rv|split;[exact G|split]].
- intros i I;unfold Yl;apply(Y0z s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
+unfold YmA;rewrite Yo by(pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->|[->| ->]];discriminate Eq.
- destruct(Yd92 s t ev base sp cap fp top rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)Low Gap Hi Lo Floor Ordered Top Width Run)as(b&h&c&_&_&_&H&C&L&_).
exists h,c;auto.
Qed.
Lemma YhKc(s t:S)args ev rec r:mapped s ->YH ev ->Ya7 s ev rec ->Yi5 s ev ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->r=None/\globals t=globals s/\YYW s t ev.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YEj s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
split;[reflexivity|exact(proj2(push_slots en z ev _ M Fr Ev Stack Bank Width Body Logic.I))].
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
destruct(push_slots en z ev _ M Fr Ev Stack Bank Width Body eq_refl)as((rv&Bad) &_);discriminate Bad.
Qed.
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
Import Parameters.
Import SourceSemantics.
Import panSem.
Import lemmas.
Import SourceSemantics Parameters.
Import asm.
Import alignment.
Import ffi.
Import QtN QYz QZ Qgz Qhw Q0l Qaa QbN QaG QQ Qbz QC0 QAt Qai QbE0 QBn Qcn QN QG Qa3 QDb.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma YhKd {F}(start s y:state 64 F)lower ev rec parent prev rest:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->clock y<=clock s ->Yvm start s ->YaH s ev rec((parent,prev)::rest) ->Yei s y parent prev ->Ya7 y parent prev ->Yvi y parent prev ->Yu2 y parent prev rest -> (exists l,YDQ y parent prev l/\Yl y parent 88=panSem.Word l) ->Yvm start y.
Proof.
intros M Base U0 P0 Low Clk((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&L&PB) &X)Chain Obs St Ex Packet(l&Place&Slot).
assert(U:YB QG.entry_call start(lower+1)).
{ intros p s0 f args b ls sh Ok At C Q Time;exact(U0 p s0 f args b ls sh Ok At C Q ltac:(lia)). }
assert(P:YA QG.entry_call start(lower+1)).
{ intros tag a scratch frame At Time;exact(P0 tag a scratch frame At ltac:(lia)). }
pose proof St as(Act&Cur&_).
destruct(X ev rec _ Chain)as((old&_& (_&Tl&_) &_) &_&_&Parked).
destruct Chain as(E&R&Chain).
unfold YF in E,Ec;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
pose proof(Ymx _ _ _ _ Sp _ Chain)as Eq;injection Eq as Eq;subst frames.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Sp as[|e r p0 q0 kind msg tl Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0&Ht);injection Ht as<- <- <-.
inversion L as[|r p1 kind1 st1 R8 R16 K1 Launched LP];subst.
assert(Ep:p1=prev).
{ destruct Link as(_&V&_);unfold Yl in*;congruence. }
subst p1.
destruct(YaL _ _ _ NP)as((FrP&GapP&_) &_).
assert(Obs16:forall i,List.In i[16;48;56] ->Yl y prev i=Yl s prev i).
{ intros i I;unfold Yl;apply Obs;apply(Y7l parent prev prev i GapP(or_introl eq_refl)); [destruct I as[<-|[<-|[<-|[]]]];lia|destruct I as[<-|[<-|[<-|[]]]];discriminate]. }
pose proof(YfEE start s y lower root stack0 ev rec parent prev rest M Base U P Low N LP Act Cur Obs16)as Rec.
destruct(YXf start s y root stack0 parent prev rest NP SpP LP Clk(fun a A=>Obs a A))as(SpY&LY).
assert(High:forall a,w2n parent+280<=w2n a ->memory y a=memory s a).
{ intros a Hi;apply Obs;split;[right;exact Hi|].
intro Collision;subst a;rewrite Yo in Hi by(pose proof(proj1(proj2 FrP));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(PBy:parked_banks(memory y)rest=true).
{ rewrite(YfE4 s y root stack0 parent prev rest NP High).
cbn[parked_banks]in PB;apply andb_true_iff in PB as(_&Ok);exact Ok. }
split.
- exists parent,prev,rest,root,stack0.
exact(conj(conj St(conj Ex Rec))(conj NP(conj SpY(conj LY PBy)))).
- intros q v tail(Q&V&Ch).
unfold YF in Q,Act;rewrite Act in Q;injection Q as<-;rewrite Cur in V;injection V as<-.
pose proof(Ymx _ _ _ _ Ch _ SpY)as Eq1;injection Eq1 as ->.
split;[exists l;exact(conj(conj St(conj Ex Rec))(conj Packet(conj Place Slot)))|].
exact(YfRA s y root stack0 parent prev rest NP(fun p b I=>Tl p b(or_intror I))Parked High).
Qed.
End Qbzg.
