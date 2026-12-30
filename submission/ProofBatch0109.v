From Candidate Require Import ProofBatch0095 ProofBatch0097 ProofBatch0090 ProofBatch0054 ProofBatch0057 ProofBatch0000 ProofBatch0063 ProofBatch0021 ProofBatch0007 ProofBatch0081 ProofBatch0036 ProofBatch0082 ProofBatch0055 ProofBatch0089 ProofBatch0085 ProofBatch0086 ProofBatch0080 ProofBatch0084 ProofBatch0004 ProofBatch0011 ProofBatch0108 ProofBatch0092 ProofBatch0101 ProofBatch0091 ProofBatch0002 ProofBatch0006 ProofBatch0058 ProofBatch0019 ProofBatch0040 ProofBatch0047 ProofBatch0102 ProofBatch0100 ProofBatch0035 ProofBatch0046 ProofBatch0067 ProofBatch0003 ProofBatch0103 ProofBatch0010 ProofBatch0023 ProofBatch0056 ProofBatch0062 ProofBatch0032 ProofBatch0098 ProofBatch0077 ProofBatch0044 ProofBatch0106 ProofBatch0078 ProofBatch0026 ProofBatch0034 ProofBatch0039 ProofBatch0022 ProofBatch0075 ProofBatch0096 ProofBatch0009 ProofBatch0018 ProofBatch0014 ProofBatch0066 ProofBatch0024 ProofBatch0013 ProofBatch0052 ProofBatch0042 ProofBatch0053 ProofBatch0020 ProofBatch0051 ProofBatch0037 ProofBatch0071 ProofBatch0001 ProofBatch0060 ProofBatch0050 ProofBatch0028 ProofBatch0012 ProofBatch0073 ProofBatch0093 ProofBatch0038 ProofBatch0025 ProofBatch0064 ProofBatch0041 ProofBatch0072 ProofBatch0065 ProofBatch0043 ProofBatch0045 ProofBatch0070 ProofBatch0083 ProofBatch0105 ProofBatch0099 ProofBatch0087 ProofBatch0088 ProofBatch0069 ProofBatch0049 ProofBatch0094 ProofBatch0107 ProofBatch0104 ProofBatch0076 ProofBatch0029 ProofBatch0059.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
Module Qbx2.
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
Import QbVr Qbau QbVq Qyq Qbap Qbas Q96 Qar QhF Qb5 QU QBr QmG Qap QfQ QaF QnW QaD QoT QQ Qrq QVl QeN QN Qcp.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import alignment.
Section Result.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis BL:w2n bs+80<=w2n log.
Hypothesis LT:w2n log+YJ<=w2n tx.
Lemma YhJ8(s u a c:state 64 F)child parent:YeQ bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->mapped u ->Ya u(strlit "child")child ->YH parent ->YF c parent ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->Layout u ->evaluate(Yh0,u)=(None,a) ->evaluate(YnM,a)=(None,c) ->Layout a/\Layout c.
Proof.
intros Joint Ch M Name Fr Ac View Cu Roll Account.
injection View as Mem Dom Be.
pose proof(YQ _ _ _ _ Roll M)as Ma.
assert(Act:YF a parent).
{ unfold YF;rewrite<-(Y7r a c None _(proj1 Ma)Account);exact Ac. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:YeV u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YeV;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(YhF s u bound x Mem Dom Be Ra)(conj(YhF s u bound y Mem Dom Be Rb)Sep)))))). }
pose proof(YgXo start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
u a child bound x y M Name Fc Ru(Ynw s u child msg Mem Links)Roll Cu)as Ca.
pose proof(YgXp start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
a c parent Ma Act Fr Account Ca)as Cc.
exact(conj Ca Cc).
Qed.
Lemma YhJ9(u c:state 64 F)child parent previous:mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycr u bs tx msg fence first[(parent,previous)] ->Ycu u parent previous ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo ->Layout u ->evaluate(Ydb,u)=(None,c) ->Layout c \/YgN5 u parent msg.
Proof.
intros M Fr Above Ch Ix Chain Pk Logs Floor(Ready&Safe)Lu Succ.
destruct(classic(YgN5 u parent msg))as[Bad|Clear];[now right|left].
pose proof(proj1(proj1 Ix))as A.
refine(YgXu start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb
M Fr Above Ch Ix Chain Pk Logs Floor LT _ Succ).
refine(YgXv start u parent bs pl rows n bo arr tx log buf address msg fence first lo kb Lu(Safe parent A)_).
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
End Qbx2.
Module Qbx3.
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
Import Qbao QlS QcI QGo Qjp QDN Qyq Qar QhF Qb5 QGi QT Qa2 QU Quw Qr8 Qap QaD QQ Qrq QbDE QaE QN Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Storage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma YhJA(s t:state 64 F)child bound account storage ws item L:let Rows:=fun x=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
mapped s ->Ya s(strlit "child")child ->YH child ->YeV s bound child account storage ->Ybg s child msg ->evaluate(Yh0,s)=(None,t) ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Rows s ->YaC t ws item/\Rows t.
Proof.
intros Rows M Ch Fr Access Links Call C R0.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yi guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YVZ s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Entry:YbG en ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ exact(YcK s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C). }
pose proof(Yiv s en bound child account storage eq_refl Access)as Ra.
assert(R1:Rows en)by exact(YcN s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl R0).
split.
2:{ refine(YcN last(set_locals(locals s)last)bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl _).
exact(YgXm en last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
child bound account storage ret M After R1 Name Fr Ra Links Body). }
apply(Yqc last(set_locals(locals s)last)ws item);try reflexivity.
pose(O:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YEW en ws item kb bs pl rows n bo arr tx log builder msg fence first Entry)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YaL YI(Yi guestFn_rollback_child_access)en)as(k&Debit).
destruct(YfSc en last bs tx msg fence first O child bound account storage ret k M Name Fr Ra Links Tables BsR TxR MsgR Body Debit)as(_&Own&Keep&_).
assert(Keys:forall key,FLOOKUP(globals last)key=FLOOKUP(globals en)key).
{ intro key;refine(YbI key _(Ybx key 12)_ _ en last _(proj1 M)Body);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(proj1 Entry)as(hp&H&A&Cap&Low&R).
exists hp;split;[unfold Yo;rewrite Keys;exact H|].
refine(conj A(conj Cap(conj Low(Yiz en last hp hp ws item R(N.le_refl _) (Keys _)D B _)))).
intros b len a Seg;exact(Keep b len a(or_intror Seg)).
Qed.
End Storage.
End Qbx3.
Module Qbx4.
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
Import QfM Q6P Qbwp Qbwj QbRc Qbwo Qbx3 QbiG Qyq Qar QhF Qb5 QU QBr QbQG QZ Qap QfQ QaF QnW QaD QQ Qhy Qrq QN Qae.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import alignment.
Section Result.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis BL:w2n bs+80<=w2n log.
Hypothesis LT:w2n log+YJ<=w2n tx.
Let Good:=fun s:state 64 F=>YfB s bs pl rows n bo arr tx log buf address msg fence first lo.
Lemma YhJB(u a c:state 64 F)parent previous:YH parent ->scratchStart<=w2n previous ->Ycu u parent previous ->
(forall p,scratchStart<=w2n p ->memory a p=memory u p) ->mapped a ->YF a parent ->evaluate(YnM,a)=(None,c) ->Layout a ->Good a ->Good c.
Proof.
intros Fr Low Full High M A Account(ws&item&L&_&_&_&_& (Cache&_) &_)Ga.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Full as(_&_&_&_&_&_&_&_&_&_& (l&_&_&_&Slot&_) &_).
assert(K:forall p,YOZ parent previous p ->memory c p=memory a p).
{ intros p W;apply(YLS a c parent None(proj1 M)A Account).
intros i I E;unfold YOZ in W;apply(f_equal w2n)in E;cbn in I;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Head:YhIk a c parent).
{ refine(YhIn a c u parent previous l Fr Full Slot _ _).
- intros p W;rewrite K by exact W;rewrite High by(unfold YOZ in W;lia);reflexivity.
- intros p W;apply K;unfold YhIm in W;unfold YOZ;lia. }
pose proof Cache as(hp&H&Al&Max&_).
pose proof(Y7r a c None)as Key.
assert(Keys:forall k,FLOOKUP(globals c)k=FLOOKUP(globals a)k)by(intro k;exact(Key k(proj1 M)Account)).
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
refine(YhIl bs pl rows n bo arr tx log buf address msg fence first lo a c parent hp hp BL LT A _ _(fun k _=>Keys k)
(ex_intro _ ws(ex_intro _ item Cache))Head Ga).
- unfold YF;rewrite Keys;exact A.
- constructor;[exact H|unfold Yo;rewrite Keys;exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys|apply Keys|exact D|exact B|].
intros p Bound;apply(YLS a c parent None(proj1 M)A Account).
intros i I;apply Yqj;[exact Fr|cbn in I;lia|change(w2n hp<=scratchStart)in Max;lia].
Qed.
Lemma YhJC(u a:state 64 F)child parent previous bound x y:YH parent ->scratchStart<=w2n previous ->Ycu u parent previous ->
(forall p,scratchStart<=w2n p ->memory a p=memory u p) ->mapped u ->Ya u(strlit "child")child ->YH child ->YeV u bound child x y ->Ybg u child msg ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->YF a parent ->evaluate(Yh0,u)=(None,a) ->Layout u ->Good u ->Good a.
Proof.
intros Fr Low Full High M Name Fc Ru Links Iu Aa Roll(ws&item&L&_&_&_&_&C&_) ((Logs&Active) &Clear&Capacity).
pose proof(proj1(proj1 Iu))as A.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Full as(_&_&_&_&_&_&_&_&_&_& (l&_&_&_&Slot&_) &_).
assert(Head:YhIk u a parent).
{ refine(YhIn u a u parent previous l Fr Full Slot _ _).
- intros p W;symmetry;apply High;unfold YOZ in W;lia.
- intros p W;apply High;unfold YhIm in W;lia. }
destruct Head as(Alloc&Header).
destruct(YgrA u a bs pl rows n bo arr tx log builder msg fence first child bound x y
M Name Fc Ru Links Roll(proj1(proj1(proj2 Iu))))as(Pres&_).
destruct(YK9 u u parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Active parent A))as(R&Rows&Sep).
destruct(YhJA bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
u a child bound x y ws item R M Name Fc Ru Links Roll C Rows)as(Cache&RowsA).
assert(Id:forall e,YF a e ->e=parent).
{ intros e Ae;unfold YF in Ae,Aa;rewrite Aa in Ae;now injection Ae. }
split;[split|split];intros e Ae;rewrite(Id e Ae).
- intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1&H2&H3).
destruct(Logs parent A v d c H1 H2 H3 Small Heap)as(Floor&owns&Rt&O).
exact(conj Floor(ex_intro _ owns(conj(Pres owns Rt)O))).
- refine(Y3O a parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo R RowsA _).
intros r I b len c k Hit;exact(Sep r I b len c k(Alloc b len Hit)).
- intros(w&q&b&len&c&k&Other&Hit&Rest).
destruct(live_cache_unique a ws item w q Cache Other)as(-> & ->).
apply(Clear parent A);exists ws,item,b,len,c,k;exact(conj(proj1 C)(conj(Alloc b len Hit)Rest)).
- intros v d S0 Data Size;destruct(Header v d 1 S0 Data Size)as(H1&H2&H3).
exact(Capacity parent A v d H1 H2 H3).
Qed.
End Result.
End Qbx4.
Module Qbx5.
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
Import Q6P Qbx4 Qyq Qar QhF Qb5 QY QU QBr Qap QfQ QaF QbK QnW QaD QoT QQ Qrq QaE QN Qat QUG Qcp.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import alignment.
Section Result.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis BL:w2n bs+80<=w2n log.
Hypothesis LT:w2n log+YJ<=w2n tx.
Let Good:=fun s:state 64 F=>YfB s bs pl rows n bo arr tx log buf address msg fence first lo.
Lemma YhJD(s u a c:state 64 F)child parent previous:YeQ bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->mapped u ->Ya u(strlit "child")child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybg s parent msg ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Yj u parent 216=Word(n2w 0) ->Ycu u parent previous ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->Layout u ->Layout a ->evaluate(Yh0,u)=(None,a) ->evaluate(YnM,a)=(None,c) ->Good u ->Good c.
Proof.
intros Joint Ch M Name Fr Low Gap Parent Iu Buf Zero Full View Cu Ca Roll Account Gu.
destruct(YaL YI Yh0 u)as(k&W).
destruct(Yf8G s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Iu Buf(or_introl Zero)View Roll W)as(_&_&Ia&_&High&_).
injection View as Mem Dom Be.
assert(Keep:forall p,scratchStart<=w2n p ->memory a p=memory u p)by(intros;rewrite Mem;now apply High).
refine(YhJB start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
u a c parent previous Fr Low Full Keep(YQ _ _ _ _ Roll M) (proj1(proj1 Ia))Account Ca _).
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:YeV u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YeV;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(YhF s u bound x Mem Dom Be Ra)(conj(YhF s u bound y Mem Dom Be Rb)Sep)))))). }
exact(YhJC start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
u a child parent previous bound x y Fr Low Full Keep M Name Fc Ru(Ynw s u child msg Mem Links)Iu(proj1(proj1 Ia))Roll Cu Gu).
Qed.
End Result.
End Qbx5.
Module Qbx6.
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
Import QcI QfM QbRc QbVq Qbas Q96 Qbar Qar QY Qa2 QU QmG QbQG Qn9 Qap QfQ QnW QaD QkZ Qd6 QQ QVl QeN Qbh QN Qaq Qas Qb9k Qae.
Open Scope N_scope.
Local Opaque Yh evaluate.
Definition YhJE {F}(s t:state 64 F)parent:Prop:=forall hp,Yo s hp ->forall b len,YcJ t parent b len ->YcJ s parent b len \/w2n hp<=w2n b.
Theorem YhJF {F}(start s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in
mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Yee s parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycr s bs tx msg fence first[(parent,previous)] ->Ycu s parent previous ->YIT s parent bs pl rows n bo arr tx log builder msg fence first ->YuC s parent fence ->w2n log+YJ<=w2n tx ->YgXt start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb ->evaluate(Ydb,s)=(None,t) ->YhJE s t parent ->packet_live t t parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\
~YgN5 t parent msg.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After(ws&item&L&Work&PW&Placed&Loc&Prefix&Gap&Rows&ItemAway&RowAway)E Growth.
pose proof Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
pose proof(YgXr s t child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor hp old fresh warm(conj Lay(proj2 Ix))E)as Keep.
destruct(Yf8Q s t hp M H A Max E)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Keys:forall k,List.In k[strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(YbI k _(Ybx k 12)_ _ s t _(proj1 M)E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,Yaw(YcJ s parent)r ->forall b len a,YZ r b len ->YB b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold YB in Cell;split;[lia|].
intros p k Alloc;pose proof(Away p k b len Alloc Seg)as Clear;unfold YV in Clear;lia. }
split.
- refine(Y3O t parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ _).
2:{ intros r Inner b len q k Hit Seg.
destruct(Growth hp H b len Hit)as[Old|New];[exact(RowAway r Inner b len q k Old Seg)|].
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base&Width&Wide&Rep) &_).
right;pose proof(proj2(proj2(Ycw s hp _ _ _ _ Rep Base Wide q k Seg)));lia. }
refine(YgXs s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L
Rows Lay After Dom Byte _(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))_ Pt Al Span).
+intros k I;apply Keys;cbn in I|-*;tauto.
+intros a[[B|[T|[Msg|(r&b&len&I&S&W)]]]|J].
*apply Early;unfold YB in B;lia.
*apply Early;unfold YB in T;lia.
*apply LK;right;right;now left.
*apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base&Width&Wide&Rep) &_).
exact(Protected r(RowAway r Inner)b len a S W(proj2(proj2(Ycw s hp _ _ _ _ Rep Base Wide b len S)))).
*apply Early;unfold YB in J;lia.
- intros(w&q&base0&len0&c&k&Other&Alloc&Seg0&_&_&Bad).
pose proof Cache as(h&H0&_&_&Low&C0).
assert(h=hp)by(unfold Yo in H,H0;rewrite H in H0;injection H0;auto);subst h.
assert(NewCache:YaC t ws item).
{
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(Yiz s t hp top ws item C0(proj1 Span) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
*pose proof Placed as(_&_&_&tab&_&_&_&_&Id&End&_).
pose proof C0 as(_& (_&Slot) &_&Earlier&_).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
apply Early;unfold YB in Cell;lia.
*exact(Protected item ItemAway b len a Seg Cell(proj2(proj2(Yk3 s hp ws item Low C0 b len(or_intror Seg))))).
}
destruct(live_cache_unique t ws item w q NewCache Other)as(-> & ->).
apply Bad;destruct(Growth hp H base0 len0 Alloc)as[Old|New];[exact(ItemAway base0 len0 c k Old Seg0)|].
right;pose proof(proj2(proj2(Yk3 s hp ws item Low C0 c k(or_intror Seg0))));lia.
Qed.
End Qbx6.
Module Qbx7.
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
Import Qbkd Q6P Qbau Qbx6 QbiJ Qyq Qbas Q96 Qar QU QmG Qap QfQ QaF QnW QaD QQ QVl QeN QN Qae.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import alignment.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhJG(start u c:S)child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycr u bs tx msg fence first[(parent,previous)] ->Ycu u parent previous ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->evaluate(Ydb,u)=(None,c) ->YF c parent ->Good u ->~Good c ->exists hp,Yo u hp/\~Ygv0 u c bs tx msg fence first parent hp.
Proof.
intros builder Good BL LT M Fr Above Ch Ix Chain Pk Logs Floor Lu Succ Et Old Lost.
pose proof(proj1(proj1 Ix))as A.
pose proof Old as((Ready&Safe) &Away&Capacity).
pose proof(Away parent A)as Clear.
assert(Layout:YgXt start u parent bs pl rows n bo arr tx log buf address msg fence first lo kb).
{
refine(YgXv start u parent bs pl rows n bo arr tx log buf address msg fence first lo kb Lu(Safe parent A)_).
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
assert(Growth:YhJE u c parent).
{ intros h Ptr b len Alloc.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct Alloc as[D|(l&cap&S0&Data&Size&Small&Heap&Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Vector l b cap S0 Data Size Small)as[(P&B&C)|(New&_)];[left;right;exists l,cap;auto 8|now right]. }
destruct(YhJF start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb
M Fr Above Ch Ix Chain Pk Logs Floor LT Layout Succ Growth)as(Live&Clean).
pose proof(proj1(YgrE u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor Succ))as Pres.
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
End Qbx7.
Module Qbx8.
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
Import QSf QcI Q6P Qbwp Qbwj Qbwz Qbwo Qbx0 Q8Z QbiE QbVp Qar QY QyS Qa2 Q7a QBr Qv3 QZ Qap QfQ QnW QaD QaZ Qbn QQ QXc QxF Qrq QbDZ QN QEL Qae QQ4 Qbwk Qbwn.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QfM Q6P Qbwp Qbwj QbRc Qbwo Qbx3 QbiG Qyq Qar QhF Qb5 QU QBr QbQG QZ Qap QfQ QaF QnW QaD QQ Qhy Qrq QN Qae Qbwm Qn9 Qbwu Qbwl QmG Qb9k Qad.
Import alignment.
Lemma YhJH(u a c:S)parent previous:YH parent ->scratchStart<=w2n previous ->Ycu u parent previous ->
(forall p,scratchStart<=w2n p ->memory a p=memory u p) ->mapped a ->YF a parent ->evaluate(YnM,a)=(None,c) ->YhIk u c parent.
Proof.
intros Fr Low Full High M A Account.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Full as(_&_&_&_&_&_&_&_&_&_& (l&_&_&_&Slot&_) &_).
assert(K:forall p,YOZ parent previous p ->memory c p=memory a p).
{ intros p W;apply(YLS a c parent None(proj1 M)A Account).
intros i I E;unfold YOZ in W;apply(f_equal w2n)in E;cbn in I;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YhIn u c u parent previous l Fr Full Slot _ _).
- intros p W;rewrite K by exact W;rewrite High by(unfold YOZ in W;lia);reflexivity.
- intros p W;assert(B:YOZ parent previous p)by(unfold YhIm in W;unfold YOZ;lia).
rewrite K by exact B;apply High;unfold YOZ in B;lia.
Qed.
Theorem YhJI(s t:S)p ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in(p=Yz4 \/p=Yue) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ylj s ev rec ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->return_view t ev rec ->YhIk s t ev.
Proof.
intros builder Q M Fr Low Gap Bank Ix Zero Run Flow(z&l&Pz&Slot&Place&Post).
assert(Shape:p=Seq YoJ(Yzh p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YpG YoJ(Yzh p)s t r ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
pose proof(YfTU s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as Scratch.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bu:Ylj u ev rec).
{ apply(Yzo s u ev rec);[|exact Bank].
intros i I;unfold Yj;apply Scratch.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(YQ _ _ _ _ SetData M)as Mu.
destruct(Ydh5 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(PlaceT:YCH t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->Yj z ev i=Yj t ev i).
{ intros i I;unfold Yj;apply Post;unfold YhIb;right.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-!K by auto;apply Place. }
assert(High:forall a,YhIm ev rec l a ->memory t a=memory s a).
{ intros a Small;transitivity(memory u a).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YYb 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YYb 1],u)=(r,t))in Push];exact(YhJ6 u t _ ev rec l r Mu Fr(proj1 Iu)Gap Bu PlaceT Push Flow a Small).
- unfold YhIm in Small;apply Scratch;[lia|].
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YhIn s t z ev rec l Fr Pz Slot(fun a W=>Post a(or_introl W))High).
Qed.
Lemma YhJJ(s t:S)parent prec hp0 child:mapped s ->YH parent ->w2n child+280<=w2n parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->Yo s hp0 ->w2n hp0<=w2n Yz ->aligned 3 hp0 ->Ycu s parent prec ->evaluate(Ydb,s)=(None,t) ->YhIf s t parent hp0.
Proof.
intros M Fr Gap E Ch H Lim Al Full Run.
destruct(Yf8Q s t hp0 M H Al Lim Run)as(top&P&_).
exact(YhIg s t parent hp0 top P(YhIt s t parent prec hp0 child M Fr Gap E Ch H Lim Al Full Run)).
Qed.
End Qbx8.
Module Qbx9.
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
Import QblR Qwc QbQv Qqz Qbx1 Qblf Qbwn Q8Z Q96 QbP Qv3 QmG QcZ QbV QJE QNY QxF QVl Qac QoF Qdv Qd3 Qbx2 QbVp QbVr QbVq Qbx5 QbNr Qbx7 Qbwl Qbwu Qae QblS QcI Q6P Qbx4 Qyq Qar QhF Qb5 QY QU QBr Qap QfQ QaF QbK QnW QaD QoT QQ Qrq QN QUG Qcp Qbwm Qbx8 Qn9 Qkk QeN QaE Qat Qbwo Qbww Qb6 QbiF Qbwv.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhJK(u s:S)parent b len:memory s=memory u ->YcJ u parent b len ->YcJ s parent b len.
Proof. unfold YcJ,Yev,Yj;intros E;now rewrite E. Qed.
Theorem YhJL(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop hp:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YAA bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaM x child rec((parent,previous)::rest) ->Yka x s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->G s ->Y9q bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiM s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yl u=Yl(Yfn s parent previous) ->Ya u(strlit "child")child ->
(p=YjF \/p=Yld) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->Yo s hp ->YhIx s v parent hp bs tx msg fence first.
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
assert(Keys:forall k,List.In k(Yag true::YiF) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YiF,Yl2 in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yvb;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yee u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YPZ s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YiV s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous));unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycr u bs tx msg fence first[(parent,previous)]).
{ eapply YfIg;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycu u parent previous).
{ apply(Yns s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:YuC u parent fence)by(unfold YuC,Yj;rewrite Mem;exact Floor).
pose proof(YgxG start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- destruct(YgxH s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
intros b len Alloc.
pose proof(proj1(YhJI c v Yz4 parent previous o bs pl rows n bo arr tx log buf msg fence first(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd)b len Alloc)as AtC.
destruct(YaL YI Yh0 u)as(k&W).
destruct(Yf8G s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_&_&Ia&_&High&_).
assert(Keep:forall p,scratchStart<=w2n p ->memory a p=memory u p)by(intros;rewrite Mem;now apply High).
left;apply(YhJK u s parent b len(eq_sym Mem)).
exact(proj1(YhJH u a c parent previous Fr Low Pu Keep(YQ _ _ _ _ Roll Mu)
(proj1(proj1 Ia))Account)b len AtC).
- destruct(YgxI head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YT3 s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
intros b len Alloc.
pose proof(proj1(YhJI c v Yue parent previous o bs pl rows n bo arr tx log buf msg fence first(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd)b len Alloc)as AtC.
destruct(proj1(proj1(proj2 Iu)))as(h&_&_&_&Ptr&Al&Max&_).
assert(Hu:Yo u hp)by(unfold Yo;rewrite Keys by(right;now left);exact Hp).
unfold Yo in Ptr,Hu;rewrite Hu in Ptr;injection Ptr as<-.
assert(R:YhIx u c parent hp bs tx msg fence first).
{ apply YhIy.
- exact(YhJJ u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch Hu Max Al Pu Succ).
- exact(YhIw u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YT3 s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ). }
destruct(Ygr8 bs pl rows n bo arr tx log builder msg fence first c v Yue parent previous o(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow)as(_&_&_&Pass&_).
destruct(YhIz u c v parent hp bs tx msg fence first R Pass b len AtC)as[Old|New];[left|now right].
exact(YhJK u s parent b len(eq_sym Mem)Old).
Qed.
End Return.
End Qbx9.
Module QbxA.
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
Import QcI QblR QbiO Q23 QbNr QfM Qwc QbVq Qbfy QbQE Q7h QHf Qqz Qblf Qbfx Q8Z QbiE QU6 QbiR Qbff Q96 QblT QbP Qar QY QZ QfQ QaF QnW QQ QJE QNY QVl Qac QaS QoF QeN QaR QN Qdv Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YhJM(x en mid u:S)child rec parent previous message rest msg:YrH x en child rec parent previous(n2w 2)message rest ->YxB x msg ->Yka x en ->
(forall a,w2n rec<=w2n a ->Yglv child a ->memory mid a=memory en a) ->Yl u=Yl(Yfn mid parent previous) ->
(exists ws item,YaC x ws item/\YaC mid ws item) ->YF u parent ->Ycu u parent previous ->
~YgN5 u parent msg/\Yg0w u.
Proof.
intros(Chain&_&_&Child&Base&R&Gap& (Floor&Roof&_) &Top&_)Clear(Keep&_)Deposit Frame(ws&item&Old&New)Active(tab&k&n&o&cap&size&stride&Tab&_&
(A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_).
enough(Safe:(YgN5 u parent msg \/ ~Yg0w u) ->False).
{ split;[intro O;apply Safe;now left|apply NNPP;intro N;apply Safe;now right]. }
intros Bad;refine(Clear rec parent _ _).
{ exists child,rec,((parent,previous)::rest);split;[exact Chain|now left]. }
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yj u p i=Yj x p i).
{ intros p i H Bound;unfold Yj;rewrite(f_equal(@memory _ _)Frame:memory u=memory mid).
assert(BoundA:w2n previous<=w2n(p+n2w i)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Deposit by(first[apply YLh;[exact Child|right;lia]|lia]).
apply Keep;change(w2n Yz)with scratchStart;lia. }
assert(Slot:Yj x parent 88=panSem.Word l)by(rewrite<-High by lia;exact L).
destruct Bad as[(w&q&b&len&c&j&Live&Alloc&Rest)|Tiny].
- left;pose proof(YgN4 mid mid u parent previous ws item w q eq_refl Frame New Live)as Eq;subst q.
exists ws,item,b,len,c,j;split;[exact Old|split;[|exact Rest]].
destruct Alloc as[T|(l' &z&P&Data&Cap&Small&Heap& ->)].
+left;refine(YBY x u parent tab b len(eq_trans(eq_sym(High parent 136 ltac:(lia)ltac:(lia)))Tab)_ _ T).
*apply(High parent 136);lia.
*intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
+rewrite L in P;injection P as<-.
right;exists l,z;rewrite<-High by lia;rewrite<-High by lia;rewrite<-High by lia;auto 8.
- right;exists l;split;[exact Slot|].
rewrite<-High by lia;apply NNPP;intro Wide;apply Tiny.
intros e Ev g d P Data;unfold YF in Active,Ev;rewrite Active in Ev;injection Ev as<-.
rewrite L in P;injection P as<-;exact Wide.
Qed.
Definition YhJN(head x:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent prev:Prop:=let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
G x/\Yee x parent prev bs pl rows n bo arr tx log builder msg fence first/\
Ylj x parent prev/\Ycr x bs tx msg fence first[(parent,prev)] /\
Ycu x parent prev/\YIT x parent bs pl rows n bo arr tx log builder msg fence first/\
YuC x parent fence/\YjO x bs tx msg fence first parent/\
~YgN5 x parent msg/\Yg0w x.
Lemma YhJO(start before s mid x:S)head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
YAA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->Yka before s ->YxB before msg ->
(exists ws item,YaC before ws item/\YaC s ws item) ->
(exists ws item,YaC s ws item/\YaC mid ws item) ->mapped s ->mapped mid ->G mid ->YBx mid child rec bs tx msg ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->
(forall a,w2n rec<=w2n a ->Yglv child a ->memory mid a=memory s a) ->YEF s mid bs tx msg fence first ->
(forall low,YaJ low(globals s) ->YaJ low(globals mid)) ->Yl x=Yl(Yfn mid parent prev) ->YIo s x parent prev bs tx msg fence first ->YhJN head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent prev.
Proof.
intros G builder Bx Prot Safe(ws&item&Old&New) (w&q&Now&Post)M Mid Gm(St&Bm&Links&Reads)Parked Return High LowCells Grow X Ix0.
destruct(live_cache_unique s ws item w q New Now)as(-> & ->).
pose proof Return as Target.
pose proof(YgxG start before s s child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Bx(proj1 Return)Prot eq_refl(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Return)))))))))as Bank.
assert(Domain:memaddrs mid=memaddrs s)by now rewrite(proj2 M),(proj2 Mid).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YLh child a Fc(or_intror L)))).
pose proof(Yqh mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg7e mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YUw mid parent).
{ apply(Ydgk s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YPZ mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yee x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:Ylj x parent prev).
{ apply(Yzo s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::YiF) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YiF,Yl2 in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply Yvb;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
assert(GrowX:forall low,YaJ low(globals s) ->YaJ low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(YgrK s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&warm&_&_&Lim&_&_&FM&MF&FH&_).
change(w2n h<=scratchStart)in Lim.
destruct(Yg0s x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
refine(conj Gx(conj Ix(conj Rx(conj Cx(conj Px(conj Own(conj Fl(conj Lx _)))))))).
exact(YhJM before s mid x child rec parent prev message rest msg Target Safe Prot High X(ex_intro _ ws(ex_intro _ item(conj Old Post))) (proj1 Ix0)Px).
Qed.
End QbxA.
Module QbxB.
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
Import QSf QbbU QbxA Qbwp Qbwm Qbwk Qbx8 Qbwo Qbx0 Qbwn Q8Z QbiE QbNo Q96 Qar QY QyS QU QBr QUT QmG QZ Qap QaF QnW QQ Qce QN Q8W QbbT Qae QeN QVl Q6P Qcr Qwc QfQ Qbww Qb6 Qbwv QbiM Qbaz Qbb0 QIx.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhJP(s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ylj s ev rec ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YIH,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->return_view t ev rec ->YhIk s t ev.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow(v&l&Pz&Slot&Place&Post).
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgZq s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(Yzo s x ev rec Slots Bank)as Bk.
assert(Sx:Ya5 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(PlaceT:YCH t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->Yj v ev i=Yj t ev i).
{ intros i I;unfold Yj;apply Post;unfold YhIb;right.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-!K by auto;apply Place. }
assert(High:forall a,YhIm ev rec l a ->memory t a=memory s a).
{ intros a Small;rewrite(f_equal(@memory _ _)End:memory t=memory z).
transitivity(memory x a).
- refine(YhJ6 x z[Var Local(strlit "av")]ev rec l r Mx Fr Sx Gap Bk _ Push Flow a Small).
unfold YCH in*;unfold Yj in*;rewrite<-(f_equal(@memory _ _)End:memory t=memory z);exact PlaceT.
- apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;unfold YhIm in Small;rewrite Yq in Eq by lia;lia. }
exact(YhIn s t v ev rec l Fr Pz Slot(fun a Q=>Post a(or_introl Q))High).
Qed.
Theorem YhJQ(head u v:S)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop hp:let builder:=BuilderKeyBuffer buf in
mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Ylj u parent previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycr u bs tx msg fence first[(parent,previous)] ->Ycu u parent previous ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->evaluate(Yzs,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->Yo u hp ->YhIx u v parent hp bs tx msg fence first.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok ViewEnd Hhp.
pose proof(Y6Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(YpG Ydb YIH _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yg0p head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:Ylj c parent previous).
{ apply(Yzo u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YAi;cbn in Hit|- *;tauto. }
pose proof(YQ _ _ _ _ Succ Mu)as Mc.
destruct(proj1(proj1(proj2 Iu)))as(h&_&_&_&Ptr&Al&Max&_).
unfold Yo in Hhp,Ptr;rewrite Hhp in Ptr;injection Ptr as<-.
intros b len Alloc.
destruct(creation_result c v parent previous o bs tx msg fence first Mc
Fr(proj1 Ic)Low Gap Bc(YgYB bs pl rows n bo arr tx log builder msg fence first c(proj1(proj1(proj2 Ic))))Tail Ok)as(((_&_&_&Pass&_) &_) &_).
refine(YhIz u c v parent hp bs tx msg fence first _ Pass b len _).
- apply YhIy.
+exact(YhJJ u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch Hhp Max Al Pu Succ).
+exact(YhIw u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu Succ).
- exact(proj1(YhJP c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok ViewEnd)b len Alloc).
Qed.
End QbxB.
Module QbxC.
Import Qcz QdD.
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
Import Qqn Qbrt QbiO Qbg4 Qp6 Qbru QbjD Qbry Qwc Qbfy QbQE Qee Q7h QHf Qbfx Q8Z QbiE QU6 QbP Qar QY QT Qcv Qan QZ QaF QnW QaD QQ QJE QNY Qa6 Qai QJ Qac QaS QoF QaR QN Qdv QG Qa8 Qf9 QdX Qbwm Qbwn Qbwy Qbx9 Qbwj QbY6 Qae Qap QUT Qpz Qad QbxB Qbww Qb6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhJR input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YcB bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->Yuw s child rec ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->Ylj s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->return_view z parent prev ->forall hp,Yo s hp ->w2n hp<=w2n Yz ->YhIx s z parent hp bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow.
destruct(Yh9A input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)as(mid&u&last&ChildPay&_&LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YLh child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yqh mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg7e mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YUw mid parent).
{ apply(Ydgk s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YPZ mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Zero. }
intros LastView hp Hp Cap0.
assert(Vlast:return_view last parent prev).
{ refine(YhIi last z parent prev _ LastView).
intros;rewrite(f_equal memory End:memory last=memory z);reflexivity. }
intros base0 length0 Alloc0.
refine(YhIz s last z parent hp bs tx msg fence first _(Ya4 last z _ _ _ _ _(eq_sym End))base0 length0(YhJK z last parent base0 length0(f_equal memory End)Alloc0)).
refine(YhJ3 s u last s result parent prev child ew hp bs tx msg fence first Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch Vlast _).
intros p0 x y o Eq Name Which Seen Arm Ok V.
destruct Which as[(Ne&_)|(_& ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yee x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:Ylj x parent prev).
{ apply(Yzo s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::YiF) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YiF,Yl2 in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply Yvb;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(Ygld s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaJ low(globals s) ->YaJ low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(YgrK s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&FM&_).
destruct(Yg0s x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
destruct(GrowX(w2n hp)(ex_intro _ hp(conj Hp(conj(N.le_refl _)Cap0))))as(h0&Ptr&Bound&_).
intros b len Alloc.
destruct(YhJQ head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h0
Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok V Ptr b len Alloc)as[Old|(New&Safe)];[left|right;split;[lia|exact Safe]].
refine(proj1(YhIa s x parent prev Fr Px _)b len Old).
intros a W;rewrite MemX;apply Hi;unfold YOZ in W;lia.
Qed.
End QbxC.
Module QbxD.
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
Import Qbrd Qbre Qbfx QbiG Q8Z QbiE Qar Qb5 QGi QY QT QyS QU4 QU QBr QZ Qap QaF QbK QnW QoT QQ Qrq QaE QN Qat Qa8 Qf9 QLT QUG QQ4 Qbx8 Qbwn Qbwj Qbwp QfQ Qbwo.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import alignment.
Theorem YhJS(s u t pre:state 64 HostMemory.HostMemory)child parent previous r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in
YeQ bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybg s parent msg ->mapped u ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Ylj u parent previous ->Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(YjF,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->w2n child+280<=w2n parent ->Ycu pre parent previous ->
(forall a,YOZ parent previous a ->memory u a=memory pre a) ->return_view t parent previous ->YhIk pre t parent.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow Above Full Prev EndView.
assert(Valid:Yyj u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(YpG Yh0 _ _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaL YI Yh0 u)as(k&W).
destruct(Yf8G s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YQ _ _ _ _ Roll M)as Ma.
destruct(YpG YUW _ _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(YpG YpL _ _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YnM,a)=(None,c)).
{ unfold YnM;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydgq a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf7y a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YQ _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yj c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YLS a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Word:forall q,scratchStart<=w2n q ->YAZ parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(YLS a c parent None(proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bc:Ylj c parent previous).
{ apply(Yzo u c parent previous);[|exact Bank].
intros i J;unfold Yj;apply Word.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
pose proof(YhJI c t Yz4 parent previous r bs pl rows n bo arr tx log buf msg fence first(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC End Flow EndView)as(Alloc&Cells).
assert(H:forall p,YOZ parent previous p ->memory c p=memory pre p).
{ intros p Band;rewrite Word,Prev by(unfold YOZ in Band|-*;try lia;try exact Band;intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
pose proof Full as(_&_&_&_&_&_&_&_&_&_& (l&_&_&_&Slot&_) &_).
destruct(YhIn pre c pre parent previous l Fr Full Slot(fun p Band=>eq_sym(H p Band))ltac:(intros p Band;apply H;unfold YhIm in Band;unfold YOZ;lia))as(A0&C0).
split;[intros base0 len I;exact(A0 base0 len(Alloc base0 len I))|].
intros v d cap T1 T2 T3;destruct(Cells v d cap T1 T2 T3)as(E1&E2&E3);exact(C0 v d cap E1 E2 E3).
Qed.
End QbxD.
Module QbxE.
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
Import QbiH Qbg4 Qbrf Qbrh Qbro Qbfy QbQE Q7h Qqz Qbfx Q8Z QbiE QU6 Qar QY QZ QaF QbK QnW QoT QQ QJE QNY Qce Qac QaR QN Qa8 Qf9 Qd3 Qbwm Qbwn Qbwy Qbx9 Qbwj QbY6 Qae Qap QUT Qpz Qad QbxD Qbww Qb6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhJT(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:mapped s ->Ylj s parent prev ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Yh8v head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->return_view z parent prev ->forall hp,Yo s hp ->w2n hp<=w2n Yz ->YhIx s z parent hp bs tx msg fence first.
Proof.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&_&Pk&_)
(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(ChildPay&Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
pose proof(YgmD s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YLh child a Fc(or_intror L)))).
assert(St:Ya5 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(YgmF s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YzP s en mid bs tx msg(YyV s en bs tx msg Frame)Replay(YQ3 s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:YeQ bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqh mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg7e mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Y8s s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Y8s s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YQ _ _ _ _ Pre ltac:(change(mapped(Yl en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YUw mid parent).
{ apply(Ydgk s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YPZ mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160<>panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Flag. }
intros LastView hp Hp Cap0.
assert(Vlast:return_view last parent prev).
{ refine(YhIi last z parent prev _ LastView).
intros;rewrite(f_equal memory End:memory last=memory z);reflexivity. }
intros base0 length0 Alloc0.
refine(YhIz s last z parent hp bs tx msg fence first _(Ya4 last z _ _ _ _ _(eq_sym End))base0 length0(YhJK z last parent base0 length0(f_equal memory End)Alloc0)).
refine(YhJ3 s u last s result parent prev child ew hp bs tx msg fence first Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch Vlast _).
intros p0 x y o Eq Name Which Seen Arm Ok V.
destruct Which as[(_& ->)|(Ze&_)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yee x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yad x parent).
{ apply(YiV mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(Yfn mid parent prev));unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:Ylj x parent prev).
{ apply(Yzo s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yj x parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
assert(H:forall a,YOZ parent prev a ->memory x a=memory s a).
{ intros a Band;rewrite MemX;apply Hi;unfold YOZ in Band;lia. }
intros b len Alloc;left.
exact(proj1(YhJS mid x y s child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Above Pk H V)b len Alloc).
Qed.
End QbxE.
Module QbxF.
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
Import Qbwj Qbwk Qv3 QZ Qap QbU Qbt QaF QQ QJ QN QQ3 QbX.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Example release_writes_checked:Ypt Yi6=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhJU {F}(x s t:state 64 F) (ev rec:word 64)r:mapped x ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->Yw0 x scratchStart(w2n rec) ->evaluate(Yso,x)=(None,s) ->evaluate(Yi6,s)=(r,t) ->forall p,YhIb ev rec p ->memory t p=memory x p.
Proof.
intros Mx Fe Ev Gap Range Copy Run.
pose proof(YQ _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Ydfz x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Ye0 Yi6 s a).
{ destruct Yax8 as(Calls&Glob&Body).
apply(YBO _ _ _ _ _ _(proj1 M)Ev(Yy0 _ _ Glob)(Ywq _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yg3 Yi6 s a(proj1 M)Safe(Yi6,s)(reached_root _ _)release_writes_checked r t Run). }
intros p H;unfold YhIb,YOZ in H;rewrite HK by lia;apply K;right;lia.
Qed.
End QbxF.
Module QbxG.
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
Import Qbwp Qbwm Qbwj QbxF Qbwo Qbwn QyS Qag QU Qcc Qcv Qpz Qv3 QmG Qap QaF QJv QQ QxF Qrq QJ QN Qy7 QQ3 QcJ Qbww Qb6 Qbwx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhJV(en s last origin:S)result parent prev kind hp bs tx msg fence first:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached Qcv.finish_body en Yd5 s ->YH parent ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yd5,s)=(Some result,last) ->return_view last parent prev ->
(forall p v,(p=YjF \/p=Yld) ->evaluate(p,s)=(None,v) ->Yw0 v scratchStart(w2n prev)) ->
(forall p v o,(p=YjF \/p=Yld) ->evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent prev ->YhIx origin v parent hp bs tx msg fence first) ->YhIx origin last parent hp bs tx msg fence first.
Proof.
intros M A Cur K NC At Fr Gap Result Dispatch View Range Account.
assert(Split:exists t r,evaluate(Yi7,s)=(r,t) /\
((r=None/\evaluate(Yi6,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yi7 Yi6,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yi7,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yiq Yi7 eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Ymv Yi6 ltac:(unfold Ymi;cbn[List.In];tauto)t last exn(proj1(YQ _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yi7 in Run;apply(Yawz _ _ _ _ _ _ G)in Run.
pose proof(YbNZ _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists p,(p=YjF \/p=Yld) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists YjF;now split;[left|].
- exists Yld;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Arm).
exact(Account p u _ Which Arm Flow View).
- destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(Ymv Yso ltac:(unfold Ymi;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_&Release&rv& ->)|(E&_)];[|discriminate E].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yar _ _(proj1 active_writer_table)(Yi7,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
pose proof(YhJU u t last parent prev _(YQ _ _ _ _ Pick M)Fr Ev Gap(Range p u Which Arm)Run Release)as Keep.
pose proof(Account p u None Which Arm(or_introl eq_refl) (YhIi u last parent prev Keep View))as O.
destruct View as(z&l&Pz&Slot&Place&Post).
assert(B:YhIk u last parent).
{ refine(YhIn u last z parent prev l Fr Pz Slot(fun a W=>Post a(or_introl W))_).
intros a W;apply Keep;left;unfold YhIm in W;unfold YOZ;lia. }
intros b len Alloc.
refine(YhIz origin u last parent hp bs tx msg fence first O _ b len(proj1 B b len Alloc)).
refine(YeO u t last _ _ _ _ _ _(YhJ2 _ _ _ _ _ t last parent _(YQ _ _ _ _ Prefix M)Fr Ev Release)).
refine(YhJ1 _ _ _ _ _ u t parent prev Gap Fr(YQ _ _ _ _ Pick M)_(Range p u Which Arm)Run).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QbxG.
Module QbxH.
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
Import QblR QbwW QbxG Qbx9 Qbwm Qwc QbQv Qqz Qbwn QU6 Qcv QaD QQ QbQz QN Qae Qbww Qb6.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YhJW(start head x en z:S)child rec parent prev kind message rest result cell dir floor packet stop hp:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YAA bs pl rows n bo arr tx log buf address msg fence first lo start x ->YrH x en child rec parent prev kind message rest ->Yka x en ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped en ->G en ->Y9q bs pl rows n bo arr tx log buf msg fence first en ->kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->return_view z parent prev ->Yo en hp ->YhIx en z parent hp bs tx msg fence first.
Proof.
intros G Bx(Chain&Link&NZ&Child&Low&Gap&Ahead&Fr&Room&Act&Cur&LinkEn)H Before After M Ge Entry Other Pl Bo Run Flow View Hp.
assert(Ok:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(YgAL en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)as(u&last&Site&Ev&Rc&Ch&K&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Vlast:return_view last parent prev).
{ refine(YhIi last z parent prev _ View).
intros;rewrite(f_equal memory End:memory last=memory z);reflexivity. }
assert(Orig:YhIx en last parent hp bs tx msg fence first).
{ refine(YhJV en u last en result parent prev kind hp bs tx msg fence first Mu Ev Rc K Other Site Fr Room Flow Dispatch Vlast _ _).
- intros p v Which Arm.
exact(YhI8 head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm ViewArm.
exact(YhJL bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
hp Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm ViewArm Hp). }
intros b len Alloc;refine(YhIz en last z parent hp bs tx msg fence first Orig(Ya4 last z _ _ _ _ _(eq_sym End))b len _);exact(YhJK z last parent b len(f_equal memory End)Alloc).
Qed.
End Return.
End QbxH.
Module QbxI.
Import Qcz QdD.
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
Import Qbrc Qbrp Qbrs Qbro Qbs0 QIx Qbg4 Qp6 Qbrz Qwc Qbfy Qee Qqz Qbfx Q8Z QU6 Qdb QY QT Qcv Qan QZ QaF QaD QQ Qa6 Qai QJ QN QG Qf9 QdX Qad QbxC QbxE QbxH QblR QbQv Qbwm Qbwn Qae Qbww Qb6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhJX input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YbS start before ->Yka before s ->Yfx before s tx msg ->Yb8 before s bs tx msg fence first ->YcB bs tx msg fence first before child ->Yj before child 112=panSem.Word message ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->Ylj s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->return_view z parent prev ->forall hp,Yo s hp ->w2n hp<=w2n Yz ->YhIx s z parent hp bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow LastView hp Hp Cap.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YF in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yj s child i=Yj before child i).
{ intros i Small;unfold Yj;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yz)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(LocS:YcB bs tx msg fence first s child).
{ refine(Ygj8 bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yz)with scratchStart;pose proof(proj1 Fr);lia. }
refine(YhJR input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow LastView hp Hp Cap).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
Theorem YhJY input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YbS start before ->Yka before s ->Yfx before s tx msg ->Yb8 before s bs tx msg fence first ->
(kind=n2w 2 ->YcB bs tx msg fence first before child/\Yj before child 112=panSem.Word message) ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev kind message rest ->mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->evaluate(finish_body,s)=(Some result,z) ->Ylj s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YAA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->return_view z parent prev ->forall hp,Yo s hp ->w2n hp<=w2n Yz ->YhIx s z parent hp bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow Boundary View hp Hp Cap.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ refine(YhJW bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head before s z
child rec parent prev kind message rest result cell dir floor packet stop hp Boundary Return Protection Before After M Gs _ Other Pl Bo Run Flow View Hp).
destruct Parked as(J&e&r&p&pr&tag&m&Stack&Link&Fields).
pose proof Return as(_&_&_&_&_&_&_&_&_&A&R&EnLink).
pose proof Stack as(Ev&Cur&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite R in Cur;injection Cur as<-.
pose proof Link as(_&_&P16&_);rewrite(proj1(proj2(proj2 EnLink)))in P16;injection P16 as<-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))]. }
destruct(classic(YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target&Msg).
exact(YhJX input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
Target Msg Parked Return Normal Room Pl Bo Flow View hp Hp Cap).
- pose proof Return as(Chain&_&_&_&Lo&_).
destruct(Yh8U start before s child rec _ Bank Chain Lo Protection)as(Cs&Geo).
refine(YhJT before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M Room Parked Return Flow _ Fail View hp Hp Cap).
exact(Yh8w head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End QbxI.
Module QbxJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbY6 Qbwm Qqz QU6 Qbk QXS QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma YhJZ(start x en z:S)child rec parent prev kind message rest bs tx msg fence first hp:Yvp start x bs tx msg fence first ->YrH x en child rec parent prev kind message rest ->Yka x en ->Yo x hp ->w2n hp<=w2n Yz ->
(forall h,Yo en h ->YhIf en z parent h) ->YhIf x z parent hp.
Proof.
intros((_&X) &_) (Chain&_&_&_&_&_&_&Fr&_) (High&_&_&Floor)H Bound Origin.
destruct(X child rec _ Chain)as((l&_& (_&Tail&_) &_) &_).
destruct(Floor(w2n hp) (ex_intro _ hp(conj H(conj(N.le_refl _)Bound))))as(h&Ptr&Le&_).
intros b len Alloc;destruct(Origin h Ptr b len Alloc)as[Old|New];[left|right;lia].
refine(Y8b x en parent prev Fr(Tail parent prev(or_introl eq_refl))_ b len Old).
intros p _ W;exact(High p W).
Qed.
End QbxJ.
Module QbxK.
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
Import Qnc QbrN QbXN Qp6 QfP Qwc Qqz Qbfx QU6 Qdb QY Qhr Qfa Qcv QmY QcW FrameIterationWork Qba QaD Qa1 QQ QbO Qcr QJ Qac QN Qf9.
Import QhU QblR Qbwn Qbwm QbrY QbvB Q8Y QXS Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhJa(x y:S)hp j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbS start x ->Yvp start x bs tx msg fence first ->YAA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start y ->YeA bs tx msg fence first x ->YrF x ->Yo x hp ->Yh8H head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->YbP(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,reached YU(dec_clock x)Ybu mid ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu mid YfN ep ->Yl en=Yl ep ->reached YfN ep Qcv.finish_body en ->mapped en ->G en ->Yka x en ->YrH x en child rec p r kind m tail ->evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->return_view z p r ->YhIf x z p hp) ->YrF y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Old Heap Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y9r head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YoD x mid en(YmE x mid Eq)
(YoD mid ep en Prot(YmE ep en Same)))as Protection.
destruct(YYN start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YQ _ _ _ _ Epi Mid)).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(Yl y=Yl z \/exists h u,Yl h=Yl z/\
evaluate(YwS,h)=(None,u) /\Yl y=Yl u) ->YrF y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
assert(View:return_view z p r).
{ refine(YhIj start y z bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Next _ p r(proj1 Exit) (proj1(proj2 Exit))).
destruct Suffix as[EndZ|(h&u&H&Catch&U)];[now left|right].
exists h,u;refine(conj _(conj H(conj Catch U))).
change(mapped(Yl h));rewrite H;exact(YQ _ _ _ _ Call Me). }
exact(YhIh start x en z y child rec p r tail bs tx msg fence first hp
Full(proj1(proj1 Next)) (proj1 Parent)Protection Read Old Heap Small(YQ _ _ _ _ Call Me)Suffix
Exit(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow View)). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End QbxK.
Module QbxL.
Import Qcz QdD.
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
Import QIx QblR QbrY QbbB QbjG Qbs1 Qbs2 Qp6 Qwc Q8Y Qqz QT Qan FrameIterationWork QaD QQ Qa6 Qab Qai QJ Qaa QN QG QdX.
Import Qbs3 QbxI QbxJ QbxK QbvB QbXN QcW Qba Qa1 Qad Qae Qbww Qb6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhJb input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock pre) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YAA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->YeA bs tx msg fence first pre ->w2n msg+176<=scratchStart ->YrF pre ->YAA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start post ->evaluate(YU,dec_clock pre)=(None,post) ->Yam Yap post=true ->YbP(dec_clock pre)post j ->YrF post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Old Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh9F input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
destruct(proj1(proj1(proj1 Joint)))as(hp&o&f&w&Ptr&_&Cap&_).
refine(YhJa start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post hp j
Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Next Ready Old Ptr Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow View.
refine(YhJZ start pre en z child rec parent prev kind message rest bs tx msg fence first hp(proj1 Sep)Return Protection Ptr Cap _).
intros h H.
destruct(Yh9E bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(YgsY bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site)
(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(YgG pre mid en tx msg(Ygw pre mid tx msg X)
(YgG mid ep en tx msg Restore(Ygw ep en tx msg Same)))as Calls.
apply(YhJ0 en z parent h bs tx msg fence first).
refine(YhJY input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary View h H _).
2:{ destruct(proj1(proj1(proj1(proj1 Entry))))as(h0&_&_&_&H0&_&Limit&_);unfold Yo in H,H0;rewrite H in H0;injection H0 as<-;exact Limit. }
intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgYi pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End QbxL.
Module QbxM.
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
Import Qgi QaB QaHG Qb85 QBT QaXJ Qb2 QcX QbT QbW QY QT Qag QU QaNI QaV6 QaVD Qbz Qav QUe Qan QZ Qaj QafC QaM Qa7 Qb1Y QaVC QaUg Qb1S QaX4 Qaww Qbi Qbj QaHd QaHg QaUl QdD QaUq Qcd QaX Qbw QkK QaUi QaUh QQ Qab Qai QdS Qb5k Qa0 Qaf QaZ1 QaHi QJ QaS QaYk Qjg QN QaW4 QaVE QaYl QaW5 QaVl QaVm QaW6 QhQ QG Qae QaHz QgX Qay Q7Z Qau Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Definition Y1z {F}(start:state 64 F)(si:word 64):=exists d hp,reached QG.entry_call start Ygs d/\Yo d hp/\w2n hp<=w2n si.
Local Lemma setup_key_workspace input ctxt s0 k d c p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygs d ->evaluate(Ygs,d)=(None,c) ->reached YnP c p u ->Yd4 p=true ->exists si pl fin key b,Y1z start si/\reached attempt_body b p u/\mapped b/\YaJ(w2n fin)(globals b) /\
Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\
FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\Ycxp(memory b)pl/\Y9G b pl fin/\Y8 b/\Yb5 b Yc9 Yc8 YG/\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824/\Yj b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YQ _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycjp input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(YciI input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Ycjw c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yal _ _ Post YnP c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YciL h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(YciJ _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3K input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YciN h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
destruct(Ycib start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc36 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yz)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yz)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAH si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yz-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxZ _ _ _ _ Hash));exact Sih).
pose proof(YQ _ _ _ _ Hash Mh)as Mt.
destruct(YckC _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split.
{ exists d,base;split;[exact At|split;[exact Hp|lia]]. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YciN h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(Ycxr input ctxt s0 k d c base D At Dec Hp)as Slice;apply(Ycxs(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yq by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(YcjX c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y8,YaK in*;rewrite Gb;exact AtArena|split;[unfold Yb5 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcEv start d Ygs M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yar _ _(proj1 mpt_scratch_checks)(Ygs,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yal _ _(proj1 mpt_scratch_checks)YnP c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yar _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+destruct(Ycip input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ycip input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yj in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
Qed.
Local Lemma initialized_setup_key_workspace input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yeo u ->exists si pl(fin bs:word 64),Y1z start si/\Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\
w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n fin/\YaJ(w2n fin)(globals u) /\Ycxp(memory u)pl/\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
assert(Mk:Yd4 Yeo=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Ycjv HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(setup_key_workspace input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(YcmI b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:YsD v(w2n fin)Yc9 Yc8 out)by(unfold YsD;change(YsD b(w2n fin)Yc9 Yc8 out);unfold YsD;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YcmK v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycmw h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
destruct(Ycmx db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycxv z u _ Mz Fz Rz)as(bs&Bstate&Bfloor).
destruct(Ycmy z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Ycmz last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(Ycxs(memory b)(memory u)pl Slice);intros off[->| ->];apply Keep;rewrite Yq by lia;lia.
Qed.
Import Parameters SourceSemantics.
Local Opaque Yh guestAst evaluate.
Import extra.
Import SourceSemantics.
Local Lemma prior_input_slot {F} (start:state 64 F)ds mark base goal t si:unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=Yh ->reached QG.entry_call start goal t ->Ya t(strlit "si")si ->exists b,reached QG.entry_call start base b/\Ya b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(YeG _ _ _ _ _ _ U C Hit)as(b&R&Steps).
exists b;split;[exact R|];unfold Ya in Si|-*;rewrite<- (Ymc _ _ _ _ _ _ _ U Frame(YP _ _ C _ _ R)Steps);exact Si.
Qed.
Theorem YhJc input ctxt s0 k s si:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yna s ->Ya s(strlit "si")si ->Y1z start si.
Proof.
intros D start R S;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1(proj2 count_validation_path))eq_refl C R S)as(v&V&Sv).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1 allocated_hash_route)eq_refl C V Sv)as(a&A&Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h&H&Sh).
destruct(YeG _ _ _ _ _ _(proj1 header_scan_checked)C H)as(st&Reach&Route).
destruct(Ycpx input ctxt s0 k st D Reach)as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&_&_&_&_&Loc).
destruct(initialized_setup_key_workspace input ctxt s0 k st D Reach)as(ptr&pl&last&bs&Digit&Ptr&Rest).
unfold Ya in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as<-;exact Digit.
Qed.
Local Lemma execute_si_key_order input ctxt s0 k t si:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yzb t ->Ya t(strlit "si")si ->Y1z start si.
Proof.
intros D start Root S;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_&U&Ch&SlotCheck).
destruct(YeG _ _ _ _ _ _ U C Root)as(s&Site&Path).
assert(MsCode:code s=Yh)by exact(YP _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y2J)Yow s Yzb t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(Yaum,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y2J(YkG "execute_block")Yaul Yzb)by(exact(proj2(proj2 U))).
rewrite(Ymc _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode)Rest0),(Yauj _ _ _ _ _ Alloc);reflexivity. }
unfold Ya in S;rewrite SiT in S.
destruct(YeG _ _ _ _ _ _(proj1 count_validation_path)C Site)as(v&At&q&endp& [= <-] &Edge&_& <-).
assert(Normal:evaluate(YJ2,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(YbE _ _ _ _ _ Normal Logic.I)as(_&_&_&_&_&mid&_&_&_&_& ->).
exact(YhJc input ctxt s0 k v si D At S).
Qed.
Theorem YhJd input ctxt s0 k lower out pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->lower<=clock out ->Ya out(strlit "pl")pl ->w2n YG<=w2n pl/\Y1z start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YeG _ _ _ _ _ _(proj1 count_read_path) (proj1 M)Root)as(en&Entry&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
assert(Path:reached YiU en Yas v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(Yejp input ctxt s0 k en lower D U P ltac:(pose proof(YaE _ _ _ _ Path);lia)Entry)as(si&p&bs&_&_&Si&Sponge&Gap&Obj&_).
destruct(ProofBatch0075.Qb1Y.timed_execute_caller start en M Entry)as(c&Call&Time&G&Mem&Slots&Same).
destruct(YeG _ _ _ _ start c(proj1 execute_from_setup)(proj1 M)Call)as(z&Z&q&endp& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:Ya c(strlit "si")si)by(unfold Ya in Si|-*;rewrite<-Same;exact Si).
pose proof(execute_si_key_order input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yg4 _ _ _ V)as(w& ->);destruct(YKZ en(strlit "si")0 w V)as(ptr&B&W);unfold Ya in B;rewrite Si in B;injection B as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
unfold Ya in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as<-.
split;[lia|].
destruct Digit as(d&hp&AtD&Hp&Le);exists d,hp;split;[exact AtD|split;[exact Hp|lia]].
Qed.
Local Opaque evaluate Yh guestAst.
Theorem YhJe input ctxt s0 k b lower pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->w2n YG<=w2n pl/\Y1z start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct beacon_payload_route as(Route&Slot).
destruct(YeG _ _ _ _ start b Route(proj1 M)At)as(out&Visit&Path).
pose proof(YM0 _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(YhJd input ctxt s0 k lower out pl D U P Visit).
- pose proof(YaE _ _ _ _(YdJ _ _ _ _ _ Path));lia.
- unfold Ya in*;rewrite<-Keep;exact Pl.
Qed.
End QbxM.
Module QbxN.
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
Import Qbcu Q5T Qbd7 QY QT Qag Qa2 Qb0 QNa Qcx QcZ QZ QbD Qap QbV QaF QV7 QtM QkZ QQ QbO Qgp Qo1 Qab Qac Qah QiW Qkl QN Qks QQ1 Qau QbmF QbP QeE.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") ||bool_decide(key=strlit "ts")then YeZA else Yhr.
Local Example stable_keys:forallb(fun key=>forallb(Qag.entry_ok key(allowed key))(functions guestAst) &&keeps_key key(allowed key)Ybo)stable=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhJf(s t:S)r:mapped s ->evaluate(Ybo,s)=(r,t) ->forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Run key I.
pose proof(proj1(forallb_forall _ _)stable_keys key I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yar _ _ Closed(Ybo,s)(proj1 M)Checked _ _ Run).
Qed.
End QbxN.
Module QbxO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qij Q0x Qxl QbMY Qyq QbVo Qar QT Qag QU QbEY Qe5 QaJ Qf1 QaD QaU QbEV QQ Qbk QaE Qcr Qce QJ Qac Qah QoF Qil QN Qat Qad Qwc Qqz QbP Qlw QbGm QbHA.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhJg(s u:S)op bs pl rows n bo arr tx log builder msg fence first:let Q:=YtP bs pl rows n bo arr tx log builder msg fence first in
mapped s ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,u) ->
(forall h t r,reached YA s(Yi(YaA op))h ->Yl h=Yl s ->evaluate(Yi(YaA op),h)=(r,t) ->Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t) ->Q u.
Proof.
intros Q M K Fetch Call Step.
destruct(YaL YI YA s)as(j&W).
pose proof(YiN _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaZ s(n2w op))=Yh)by exact(proj1 M).
destruct(Yha s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached YA s(Yi(YaA op))h/\
Yl h=Yl s/\evaluate(Yi(YaA op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yfa1 _ s _ z op rv C Cen Hop DL Run)|exact(YfZi _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(Y3X bs pl rows n bo arr tx log builder msg fence first t(set_locals(locals s)z)Fin(Step h t _ At En Hr I(fun _ _=>Fin))).
- assert(Body:exists h t,reached YA s(Yi(YaA op))h/\
Yl h=Yl s/\evaluate(Yi(YaA op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yfa2 _ s _ z op exn C Cen Hop DL Run)|exact(YfZj _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
pose proof(Y3X bs pl rows n bo arr tx log builder msg fence first t z Fin(Step h t _ At En Hr eq_refl ltac:(intros;discriminate)))as(Ix&Warm).
pose proof(YQ _(YaZ s(n2w op))_ _ Run M)as Mz.
split;[|exact(Yffn s z u exn bs pl rows n bo arr tx log builder msg fence first Mz Warm Handler)].
destruct Warm as(ev&rec&a&b&Fr&Lo&Gap&St&_).
refine(proj1(YffI s z u exn bs pl rows n bo arr tx log builder msg fence first Mz(conj Ix _)Handler)).
exists ev,rec;auto.
Qed.
End QbxO.
Module QbxP.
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
Import QbH Qb85 Qmd QvU Qag Qax QbGG Qaww Qbj QQ Qao QJ QaS Q8D Qjg QN QG Qj1 Qq6 Qau.
Open Scope N_scope.
Local Example header_kept:keeps_key header_key(sallow header_key)YEj=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Theorem YhJh {F}(s t u:state 64 F)p:mapped s ->Y8 s ->evaluate(YQK,s)=(None,t) ->reached YEj t p u ->YQE p=true ->exists hdr,FLOOKUP(globals u)header_key=Some(ValWord hdr) /\YaJ(w2n hdr+96)(globals u).
Proof.
intros M A Run At Mark;destruct(Yfec s t M A Run)as(key&hp&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;split.
- rewrite(proj2(Yal _ _(YGJ header_key 96(or_intror(or_intror(or_introl eq_refl))))_ _ _ _ Ct header_kept At));exact K.
- refine(Ynf YEj t(w2n key+96)Ct _ YQE(proj2 input_key_marks)Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaU _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Lemma YhJi {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YQE Y1E a&&arena_check Yy6 a)xs=true ->mapped e ->Y8 e ->YQE p=true ->reached(YPS xs)e p u ->exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaJ(w2n key+96)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(Yf20 YQK YEj e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
exact(YhJh e t u p M A Run R Mark).
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(Yf20 a(YPS rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
exact(IH mid Rest(YQ _ _ _ _ Run M)(Yv9 Yy6 YIE _ Good e mid None M A Run Logic.I)Mark R).
Qed.
Theorem YhJj {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YQE p=true ->reached QG.entry_call start p u ->exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaJ(w2n key+96)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq Yf3(YPS Y7M))en p u)in Tail.
destruct(Yf20 Yf3 _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
exact(YhJi Y7M mid u p ltac:(vm_compute;reflexivity)(YQ _ _ _ _ Mem M)(Yx1 en mid M Base Mem)Mark Rest).
Qed.
End QbxP.
Module QbxQ.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb85 Qqj Qmd QT Qag QbFV Qax Qan Qco QbL Qi3 QbFX QQ Qfl QfE Qrh Qa0 Qaf Qao QJ QaS Qkc QN Qj1 Qq6 Qfy Qae.
Open Scope N_scope.
Import panLang.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import alignment.
Local Definition before_ripe:=fst(split_sequence 6 YEk).
Local Definition from_ripe:=snd(split_sequence 6 YEk).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "ripemd160_init")|_=>false end.
Local Example late_checks:forallb(YaG YQE YPJ)(functions guestAst)=true/\
init_spine YQE YPJ 6 YEk=true/\
init_spine YQE YPJ 2 from_ripe=true/\
forallb(YaG ripe_mark writer_family)(functions guestAst)=true/\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)YWI=true/\
excludes_site Yl1 Ymb after_blake=true/\
YjY[]after_blake=true/\Yhm after_blake=true/\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 Ypg)) &&
(snd gc<=?w2n YG))YWI=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Theorem YhJk {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
(forall key span,In(key,span)YWI ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->YQE p=true ->reached Ypg s p u ->exists hp,Yo u hp/\YG4 u(w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed&First&Next&Ripe&Keeps&NoInit&Marks&Pure&Old).
change(reached(Yi guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(Yf20 Yf3 _ s u p(proj1 M)eq_refl Mark Path)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M)as Ma.
destruct(Yf20 Ymr _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(Yf20 YmX _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwo s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(YQ _ _ _ _ Sponge Mb))as Cc.
destruct(Ybcz _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d&Before&T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(YcRV 6 YEk c d Before)as ToD.
pose proof(YP _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem&Early&Mk&Wr).
assert(Heap:YaJ(w2n YG)(globals d)).
{ refine(Ynf YEk c(w2n YG)Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(YaU _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex. }
destruct Heap as(hd&Ptr&Low&High).
assert(Members:forall key span,In(key,span)YWI ->In(key,span)statT).
{ unfold YWI,statT;cbn[In];tauto. }
assert(Initial:YG4 d(w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K&Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 Ypg),s)=(None,d))by
exact(join_none _ _ _ _ _ Mem(join_none _ _ _ _ _ Sha(join_none _ _ _ _ _ Sponge Before))).
rewrite(Yar _ _(YGJ _ _(Members _ _ I)) (fst(split_sequence 9 Ypg),s) (proj1 M)K _ _ Run)in G;cbn[snd]in G;rewrite(Zero _ _ I)in G.
injection G as<-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(Ybcz _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e&Both&Tail).
change(evaluate(Seq YfcN(Seq YfcO panLang.Skip),d)=(None,e))in Both.
destruct(Ya3 _ _ _ _ Both)as(mid&R&Rest).
destruct(Ya3 _ _ _ _ Rest)as(last&B&Stop).
rewrite evaluate_eqn in Stop;injection Stop as<-.
destruct(YfcS d mid last hd CodeD Ptr High Initial R B)as(he&Pe& (_&Max) &Rooms).
pose proof(YP from_ripe d CodeD _ _(YcRV 2 from_ripe d last Both))as Ce.
assert(End:YaJ(w2n he)(globals u)).
{ refine(Ynf after_blake last(w2n he)Ce _ YQE(proj2 input_key_marks)Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(YaU _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp&Q&Le&_);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(Yal _ _(YGJ _ _(Members _ _ I))after_blake last p u Ce(proj1(forallb_forall _ _)Keeps(key,span)I)Tail))in G.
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
Import Qij QbmM QkK QT Qag QpI QbFV Qav Qaj QbGG Qa7 Qbj QjC QoJ QaZ Qcd QbFX QcU QQ Qab Qaf Qxk QJ QfC QbE QbC QN QG Qq6 Qda Qae Qam Qay Qanm.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YhJl input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ygs u ->exists hp,Yo u hp/\YG4 u(w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in*.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)YWI ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold YWI in I;unfold statT;cbn[List.In]in*;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(Ybed key(n2w 0)guestAst _ _ false(fun Bad=>False_rect _(Bool.diff_false_true Bad))D(proj1(proj1(andb_true_iff _ _)Check))). }
destruct(YhJk entry u Ygs M Base Zero eq_refl Tail)as(q&Hq&Room).
exists q;auto.
Qed.
End QbxQ.
Module QbxR.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import words.
Import panProps.
Import Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qak QbB QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QeG QbC QQ Qau QbH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qak QbB QU QgP QaT Qfe Qc5 QaN QbC QaO Qbw Qax Qdg Qdm QaX Qbj.
Import QKB Qb85 QkK.
Definition sys_bad:=[strlit "main"].
Definition sys_allowed f:=negb(existsb(fun g=>bool_decide(f=g))sys_bad).
Example sys_closed:forallb(YaG YQE sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Strategy opaque[sys_allowed].
Fixpoint rel_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with|[],panLang.Call(Some(_,Some(_,(_,q))))f _=>YQE p&&sys_allowed f&&excludes_site YQE sys_allowed q|seq_first::r,Seq a b=>negb(YQE p) &&excludes_site YQE sys_allowed b&&rel_check r a|seq_second::r,Seq a b=>negb(YQE p) &&excludes_site YQE sys_allowed a&&rel_check r b|declaration_tail::r,Dec _ _ _ b=>negb(YQE p) &&rel_check r b|binding_tail::r,DecCall _ _ f _ b=>negb(YQE p) &&sys_allowed f&&rel_check r b|_,_=>false end.
Theorem rel_sound {F} ds:forall p(s w:state 64 F)q,rel_check ds p=true ->code s=Yh ->reached p s q w ->YQE q=true ->follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[rel_check]in Chk;try discriminate Chk.
repeat match type of Chk with context[match ?v with _=>_ end]=>is_var v;destruct v;try discriminate Chk end.
repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end.
destruct(Ya2 _ _ _ _ R)as[(-> & ->)|(a&t&Step&More)];[split;reflexivity|exfalso].
pose proof(Yfi _ _ _ _ C Step)as Ct.
inversion Step;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(YaU _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence.
+match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaU _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(Ya2 _ _ _ _ R)as[(<- & <-)|(a&t&Step&More)].
{ exfalso;destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];repeat match type of Chk with(_&&_)%bool=true=>apply andb_true_iff in Chk as[Chk _]end;apply negb_true_iff in Chk;congruence. }
pose proof(Yfi _ _ _ _ C Step)as Ct.
destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end;inversion Step;subst;try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;pose proof(YaU _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence end);try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaU _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Definition sys_route_edges:=List.app(spine_route(fun p=>match p with Seq a _=>YQE a|_=>false end)(Yi guestFn_main)) [seq_first].
Example sys_route_checked:rel_check sys_route_edges(Yi guestFn_main)=true/\ route_distinct sys_route_edges(Yi guestFn_main)=true/\YQE Ygs=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Theorem YhJm {F}(sys w1 w2:state 64 F):code sys=Yh ->reached(Yi guestFn_main)sys Ygs w1 ->reached(Yi guestFn_main)sys Ygs w2 ->w1=w2.
Proof.
intros C R1 R2;destruct sys_route_checked as(Chk&Dst&Mk).
exact(Yef8 _ _ _ _ _ _ C Dst(rel_sound _ _ _ _ _ Chk C R1 Mk)(rel_sound _ _ _ _ _ Chk C R2 Mk)).
Qed.
Lemma YhJn {F}(s t:state 64 F):code s=Yh ->reached QG.entry_call s Ygs t ->reached(Yi guestFn_main)(set_locals FEMPTY(dec_clock s))Ygs t.
Proof.
intros M Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite M,entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
exact Tail.
Qed.
End QbxR.
Module QbxS.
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
Import Qij QbmM QbmN QT Qag QpI QbFV Qav Qaj QbGG Qa7 Qbj QjC QoJ QaZ Qcd QbFX QcU QQ Qab Qaf Qxk QJ QfC QbE QbC QN QG Qq6 Qda Qae Qam Qay Qanm QdK QbxP QbxQ QbxM QbxR QaVD QaVh QkK Qbi.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Example input_globals:root_keeps Ygs=true/\root_keeps YnP=true/\
keeps_key Yhy(sallow Yhy)Ygs=true/\keeps_key Yhy(sallow Yhy)YnP=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhJo input ctxt s0 k st pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo st ->Y1z start pl ->exists digits hdr,FLOOKUP(globals st)(strlit "u256_ws")=Some(ValWord digits) /\w2n digits+640<=w2n pl/\
FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n pl/\YG4 st(w2n pl).
Proof.
intros D start Site(d0&hp&Entry&Ptr&Bound).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae guestAst _ s0 D)as Base.
pose proof(YhJn _ _(proj1 M)Entry)as Main.
destruct(Ya2 _ _ _ _ Site)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Path:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(Ycjv HostMemory _ start _ st _ M Path Tail eq_refl)as(d&c&At&Run&Suffix).
pose proof(YhJn _ _(proj1 M)At)as Main2.
pose proof(YhJm _ _ _(proj1 M:code(set_locals FEMPTY(dec_clock start))=Yh)Main Main2)as ->.
destruct(YcmF start d Ygs M Base(YGW _ _ D)eq_refl At)as(dg&_&GD&base&H&DigitBound&_).
destruct(YhJj start d Ygs M Base eq_refl At)as(hdr&GH&base2&H2&Bound2&_).
destruct(YhJl input ctxt s0 k d D At)as(base3&H3&Rooms).
unfold Yo in Ptr,H3;rewrite Ptr in H,H2,H3;injection H as<-;injection H2 as<-;injection H3 as<-.
destruct input_globals as(G1&G2&D1&D2).
pose proof(YP _ _(proj1 M)_ _ At)as CodeD.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)CodeD)as Cc.
assert(Keep:forall key span,List.In(key,span)statT ->FLOOKUP(globals st)key=FLOOKUP(globals d)key).
{ intros key span Member.
unfold root_keeps in G1,G2;rewrite forallb_forall in G1,G2.
rewrite(proj2(Yal _ _(YGJ _ _ Member)_ _ _ _ Cc(G2 _ Member)Suffix)).
exact(Yar _ _(YGJ _ _ Member)(Ygs,d)CodeD(G1 _ Member)_ _ Run). }
exists dg,hdr;refine(conj _(conj(N.le_trans _ _ _ DigitBound Bound)(conj _(conj(N.le_trans _ _ _ Bound2 Bound)_)))).
- rewrite(proj2(Yal _ _ YeQv _ _ _ _ Cc D2 Suffix)).
rewrite(Yar _ _ YeQv(Ygs,d)CodeD D1 _ _ Run);exact GD.
- rewrite(Keep header_key 96 ltac:(right;right;left;reflexivity));exact GH.
- intros key span value I G.
rewrite(Keep key span ltac:(unfold statT;cbn[List.In]in I|-*;tauto))in G.
exact(N.le_trans _ _ _(Rooms key span value I G)Bound).
Qed.
End QbxS.
Module QbxT.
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
Import Qij QbxS QbxM QbFe QbFu QbFp QbB6 QT QbFh Qag QpI QbFV Qan Qap Qbt QaT QaF QbGG QJo QbFa Qbi QoJ QbFo QbFn QbGF QbFv QbFx QbG7 QbG8 QbGI QbFU QbFQ QgC QY2 QFq QiF QbFi QbFL Qaf Qao QJ QbFy QbG1 QIK QJJ Qaa QN QbFb QG Qq6 Qae QbX QrB.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma remaining_cases name:List.In name Yfcx ->name=YfdC \/List.In name YfdH \/name=YYh \/name=YW5 \/name=pR \/name=mR.
Proof.
unfold Yfcx,YfdC,YfdH,YYh,YW5,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.
 
Theorem YhJp input ctxt s0 k f s head child bs hp a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi f)s ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached(Yi f)s(Yi guestFn_frame_start)head ->YF head child ->YH child ->w2n YG<=w2n bs ->Y1z start bs ->Yo head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->Yfbx head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Front Name Ptr High Above Bound.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbFa.quiet_after_init as(Closed&Init&Static&Delegate&K).
assert(Bad:Yfc Yd4 ProofBatch0085.QbFa.YfcW ProofBatch0085.QbFa.YfcX(Yi f)=false)by(destruct Kind as[->| ->];assumption).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&Q&InitAt&Path).
pose proof(Yc4 Yd4 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YhJo input ctxt s0 k st bs D InitAt Name)as(ws&hdr&Dig&Fit&Header&Limit&Rooms).
pose proof(YP _ _ C _ _ InitAt)as Cs.
pose proof(Yn _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YG4 head(w2n a)).
{ refine(YfcI _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(Yfei head hp a(YP _ _ C _ _ Root)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)High)))_).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:YF entry child)by(unfold YF;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YG4 handler(w2n a))by(unfold YG4;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply Yn;[exact Site|];eapply Yn;[exact Reach|].
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(call_child site u _ args _ ls rt Here Dispatch))At). }
assert(Mark:YL5 p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeQo input ctxt s0 k p entry D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:QgC.bodyof(strlit "pre_sha256")=Yi guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfc5 entry actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yi guestFn_frame_start)head).
{ exact(Yn _ _ _ _ _ _ Site Reach). }
destruct(YeTo input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(YfcJ head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YD8 entry h x pad)by(unfold YD8;rewrite G;exact RG).
assert(B:QgC.bodyof(strlit "pre_ripemd160")=Yi guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfcG entry actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Ye0(QgC.bodyof b2R)handler a).
{ refine(Yfcr entry actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof b2R,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfcy name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yal _ _ YeQv _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,reached(QgC.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yo z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YfdB YfdF kzg_in entry actual als art child a(proj1 kzg_check)YfdG M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfdZ entry name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Yfdl entry actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeQs input ctxt s0 k p entry D Caller Mark)as(_&Layout).
exact(Yfdx entry actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YfeF entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfH4 input ctxt s0 k p entry D Caller Mark sub z).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p entry)
(call_child p entry _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yal _ _(YGJ _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(Yfea entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold YkL;lia. }
assert(Full:Ye0(QgC.bodyof name)handler a).
{ refine(Yfcw entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End QbxT.
Module QbxU.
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
Import Qij Qbd8 QbxT QbxM QY QT Qag Qan QZ Qf1 Qaj QbG QQ Qab QbFL Qaf QJ Qby Qaa QN QG Qks Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhJq input ctxt s0 k op h en t ev rec tail root stack ws hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yi(YaA op))h ->
(op=244 \/op=250) ->reached(Yi(YaA op))h Ybo en ->YgeN en t ev rec tail root stack ->Y1z(set_clock k s0)ws ->w2n YG<=w2n ws ->Yo en hp ->w2n hp<=scratchStart ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros D Site Op Path(entry&last&child&cr&cm&out&At&Run&Back&Active&Cur&Fr&Lo&Gap&_&_&Ptr&Q&_&_&_&_&_&_&_&_&_&_&Keys&Low)World Front Heap Hi a Above Below.
rewrite(f_equal fst Back:memory t=memory last),<-(Low a ltac:(lia)).
pose proof(Yn _ _ _ _ _ _ Path At)as Reach.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yez input ctxt s0 k _ _ _(strlit "evm_empty")D Root(or_introl eq_refl))as Empty.
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
assert(Hp:Yo entry hp)by(unfold Yo;rewrite Keys;[exact Heap|left;reflexivity]).
pose proof(YhJp input ctxt s0 k(YaA op)h entry child ws hp a
D Site Kind Reach Active Fr Front World Hp Hi Above Below)as Keep.
assert(Link:Yaa(memory entry)child 112=cm).
{ unfold Yaa;unfold Yj in Ptr;rewrite Ptr;reflexivity. }
refine(Yfbz entry last child cr out a(path_mapped _ _ _ _ M Root)Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base&Fit&_);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbxU.
Module QbxV.
Import Qk1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qkp Qcy QT Qc7 Qcs Qax Qix QbL Qi3 Qbj QkV QcU QQ Qdu Qaw QfR QdG Qaf QJ QN Qmz QNw QG Qj1 Qad.
Open Scope N_scope.
Import Qao QZ1 Qcw Qai Qau QbFE Qce QdZ QaF QbG QbD Qap QZ Qac QkT Qag QlN Qcr QaK Qav Qaa QY QlO QOq QbFF QoB QMi Qj4 Qcx Qby Qam.
Local Opaque evaluate Yh guestAst.
Import Qp7.
Theorem YhJr input ctxt s0 k head last child rec ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yi guestFn_frame_start)head ->mapped head ->Ya5 head child rec ->YH child ->w2n rec+104<=w2n child ->YiC head(Yaa(memory head)child 112) ->evaluate(Yi guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->forall off,off=168 \/off=176 ->Yj last child off=Yj head child off.
Proof.
intros D Root M(Ev&Cur&Em&Placed)Fr Gap Quiet Run off Off.
destruct(YfTN child rec off Fr Gap Off)as(Away&High).
set(a:=(child+n2w off)%w)in*.
refine(proj2(Y0D head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
assert(Active:YF en child)by(change(YF(Yl en)child);now rewrite Frame).
set(msg:=Qby.Yaa(memory head)child 112)in*.
assert(Ptr:Yj en child 112=panSem.Word msg).
{ change(Yj(Yl en)child 112=panSem.Word msg);rewrite Frame;exact(Qcx.Ybp head child 112). }
assert(Q:YiC en msg)by(change(YiC(Yl en)msg);now rewrite Frame).
refine(YfYw input ctxt s0 k en child msg a r t D(Yn _ _ _ _ _ _ Root Site)Active Fr _ _ Ptr Q Body Flow).
*exact(N.le_trans _ _ _(proj1 Fr)High).
*right;exists off;auto.
Qed.
End QbxV.
Module QbxW.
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
Import QaA Qlw QhF Qb5 QY Qk5 Qcx QZ QHk QbxV QbFG QdE Qmj QQ Qfq Qab Qbl Qpa Qce QJ QwR Qby Qaa QqS Qbh Qad4 QN Qas QG Qks Qae QeQ Qcp Qau Qad.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import lemmas.
Local Opaque evaluate Yh guestAst.
Theorem YhJs input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder msg fence first a b hp top:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybo s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y8 s ->child_arena s rec ->Yjo ev rec tail ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->mapped s ->Ymd s ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall q,w2n bs<=w2n q ->w2n q+8<=w2n hp ->memory t q=memory s q) ->YtP bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site Ev Arenas Ar Geo G Run M Q Ix Hp Pt Al Span Bs Ts Keep.
destruct(YdFM input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder msg fence first a b D Site Ev Arenas Ar Geo G Run)as(head&last&out&child&cr&Reach&Fr&Sep&Low&Gap& (St&_& (hx&A&B&_) &_) &Body&End&_&AtStart).
pose proof(path_mapped _ _ _ _ M Reach)as Mh.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
pose proof(Yfbr input ctxt s0 k head last child cr out D Root Mh St Fr Gap(AtStart Q)Body)as New.
pose proof(YhJr input ctxt s0 k head last child cr out D Root Mh St Fr Gap(AtStart Q)Body)as Slots.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(Yfaz s t bs pl rows n bo arr tx log builder msg fence first hp top Ix Hp Pt Al Span Bs Ts Dom Byte Keep)|].
exists child,cr,a,b;refine(conj Fr(conj Low(conj Gap(conj(Yh7 last t child cr End New)_)))).
destruct G as(Tables& (floor&Rows) &Links).
pose proof Rows as(A0&B0&_).
assert(Handles:forall i,i=168 \/i=176 ->Yj t child i=Yj s ev i).
{ intros i I;unfold Yj at 1;rewrite(f_equal fst End:memory t=memory last).
fold(Yj last child i);rewrite Slots by exact I;rewrite !Ybp.
destruct I as[->| ->];[now rewrite<-A,<-A0|now rewrite<-B,<-B0]. }
split;[exact(proj1(proj1(Yfaz s t bs pl rows n bo arr tx log builder msg fence first hp top Ix Hp Pt Al Span Bs Ts Dom Byte Keep)))|].
assert(Le:w2n hp<=w2n child).
{ destruct Fr as(Lo&_);change(w2n Yz)with scratchStart in Span;lia. }
clear A B.
rename Tables into G,Rows into R,Links into L.
destruct(YEA s bs pl rows n bo arr tx log builder msg fence first ev floor a b G R(proj1 L)(proj2 L))as(h&H&Al0&Lim&R').
assert(h=hp)by(unfold Yo in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(YdD4 s bs pl rows n bo arr tx log builder msg fence first ev floor a b G R(proj1 L)(proj2 L))as(A&B).
pose proof G as(h&_&_&_&Ptr&_&_&BT&TF&Fence&Top&First&_).
assert(h=hp)by(change(Yo s h)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yki bs pl rows n bo arr tx log builder fence first)as Prefix.
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(P:forall r,YaP s hp r ->Yaw owns r ->YaP t hp r).
{ intros r Row Apart;apply(Yeq s t hp r Row Dom Byte);intros base len addr Seg(Start&End0).
pose proof(proj1 Row)as Ready.
pose proof Row as((Base&Width&Wide&Rep) &_).
pose proof(Ycw s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound).
pose proof(Yet6 s hp r bs base len Ready Seg(Apart _ _ base len Prefix Seg)).
apply Keep;lia. }
assert(C:forall i,i=168 \/i=176 ->Yaa(memory t)child i=Yaa(memory s)ev i)by(intros i I;unfold Yaa;f_equal;exact(Handles i I)).
assert(Msg:forall i,i=152 \/i=160 ->Yaa(memory t)msg i=Yaa(memory s)msg i).
{ intros i I;unfold Yaa;f_equal;apply Keep;rewrite Off by lia;lia. }
destruct R' as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
split.
- exists hp;unfold YeV;rewrite !C by auto.
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj(Y73 s hp a child(proj1 Ra)Le)
(Y73 s hp b child(proj1 Rb)Le))))))))).
- unfold Ybg in*;rewrite !C,!Msg by auto;exact L.
Qed.
End QbxW.
Module QbxX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV Qbvr QbY1 QbbE QbW5 Q1z QbbY QRi Q7T QbcQ Q55 Qbcv QIy Q37 QbmH QNO QbXz QbY0 QTS QSP Qbvv Qyq QbVo QbYD Qar QY QT Qkh QYF QEB Qb0 Qap QbU QbK QaD Qgv Qbn QpP QdE Qk3 QQ Qfb Qfq Qab Qao QJ Qac Qah Qk7 QN QG QAs Qam QEs QbRO Qau Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhJt start h pre f0 r ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yi f0)h ->Yl h=Yl s ->evaluate(YdM(Yi f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->YgTc s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Ygdl bs pl rows n bo arr tx log buf msg fence first h f0 ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in(forall site args x p ls rt v z,Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(YdM(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\(Layout x ->Layout z)) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
LayoutS Init Safe Price Layout Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>Layout x/\Links ev x/\Tables x/\Ylw s x ev msg).
assert(Shift:forall x z,Ypa x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(YYB start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((YkD s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y8 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->
((YkD s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y8 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgQ Yhd _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YhH8 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yqt s x z rec Rx(Y3Y start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymj in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(YdM(Yi f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YE4 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygdn s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YFh(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yid opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgTE opcode h x site args Op Mh Visit Here _).
destruct(wmark(YgV opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y6t x ev ls Fr(proj2(proj2 I0))).
exact(YgSi opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y4q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgTK x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ exact(YhH9 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(Yqt s x z rec Rx(YRr x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yql s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(YdM(Yi f0))h YiW en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(Y13 en z val(fun y=>Live ev rec a y/\record_words s y rec/\Layout y)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(YYB start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(Yga7 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YhGz start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)].
destruct Fresh as(_&_&_&_&Hi).
exact(Yqt s u y rec Ru(YRr u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiW en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yqt s x y rec Rx Kp)(Pass(Yjj start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yqt s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(Yjj start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QbxX.
Module QbxY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q1z QRi Qbcv QbxX Qbvs QIy Qyq Qar QT Qb0 Qan Qap QbK Qaj QaD Qbn Qk3 QQ Qa6 Qai QJ Qac Qk7 Qaa QN QG Qaz Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhJu input ctxt s0 k sys lower h pre f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(YdM(Yi f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ygdm s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
refine(YhJt s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre f0 r ev rec kb Kind(Yn _ _ _ _ _ _ Sys Hit)H Exec Flow
Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing _ Seed).
intros site args x p ls rt v z.
exact(YhH0 address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Hit U P Time Sponge Order Before KeyGap After Gap).
Qed.
End Loss.
End QbxY.
Module QbxZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qxl QNO Qyq Qar QaD QN QEL Qwc QbmH QoF QbP QQ.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yh guestAst.
Import panLang.
Section Transport.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Lemma YhJv(head s t:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->refund_path s t ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->G t.
Proof.
intros G M Gs Path StKey.
assert(Frame:memaddrs t=memaddrs s/\be t=be s/\
forall k,List.In k YiF ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ clear M Gs StKey.
induction Path as[x y(Gl&D&B&_)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- split;[exact D|split;[exact B|intros;now rewrite Gl]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact D|split;[exact B|]].
intros key I;apply(proj1(proj2(Ytj stmt x y ev rec fuel r Check M Fr St Run Flow))).
apply in_or_app;now right.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact D|split;[exact B|]].
intros key I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- destruct IH as(D&T&K);destruct J as(E&V&L).
split;[exact(eq_trans E D)|split;[exact(eq_trans V T)|]].
intros key I;exact(eq_trans(L key I)(K key I)). }
destruct Frame as(D&B&Keys).
exact(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t
M D B Keys StKey(Ygym s t Path)Gs).
Qed.
End Transport.
End QbxZ.
Module Qbxa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qxl QNO Qyq Qar QN QEL Qwc QbmH QoF QbP QQ QbqY Qqz Qd6 QaI Qad Qae QbQE Q1z Qbqv Qlw Qap QRi QmA Qb5 QY QaD Qce QoT.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yh guestAst.
Import panLang.
Section Transport.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Lemma YhJw(s t:S):refund_path s t ->memaddrs t=memaddrs s/\be t=be s/\
forall k,List.In k YiF ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Path.
induction Path as[x y(Gl&D&B&_)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- split;[exact D|split;[exact B|intros;now rewrite Gl]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact D|split;[exact B|]].
intros key I;apply(proj1(proj2(Ytj stmt x y ev rec fuel r Check M Fr St Run Flow))).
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
Lemma YhJx(origin pre:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo ev rec a:YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ye9 origin bs pl rows n bo arr tx log buf address msg fence first lo ev rec a pre ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first pre.
Proof.
intros Fr Low Gap(((_& (St&_) &_) & (_&aa&ak&Linked) & (Ix&_) &_) &Buf&_).
split;[exact Ix|split].
- exists ev,rec,aa,ak;exact(conj Fr(conj Low(conj Gap(conj St Linked)))).
- exists ev,rec;exact(conj Fr(conj Gap(conj St Buf))).
Qed.
End Qbxa.
Module Qbxb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QLP Qd2 Qgv QZ Qap Qb0 QkJ QY.
Import Parameters.
Import Qbxa QbXy QCV Q0E Q1z QRi QdE Qlw QbmH QoF Qar Qdv.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhJy(s t:S)ev rec i(bs tx msg fence first:word 64):YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->
(i=168 \/i=176) ->YrS s t ev ->Yj t ev i=Yj s ev i/\Yaz t ev rec/\QNO.refund_path s t.
Proof.
intros Fr Gap Live I Tail.
pose proof Fr as(_&Roof&_).
set(a:=(ev+n2w i)%w).
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
assert(Clr:Yex ev rec a).
{ split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[apply Ne;lia|lia]|split;[lia|split;apply Ne;lia]]. }
assert(Cell:cellP s ev rec a(memory s a)).
{ split;[exact Live|split;[|reflexivity]].
pose proof Live as((_&_&_&base&sp&cap&fp&top&B&_&C&_&_&_&Fit&_) &_).
intros b c Hb Hc;rewrite B in Hb;injection Hb as<-;rewrite C in Hc;injection Hc as<-;right;lia. }
destruct(Tail s bs tx msg fence first rec a Fr Gap Clr
ltac:(intros j J;apply Ne;unfold YjD in J;cbn in J;lia)
(conj(fun owns R=>ex_intro _ owns(conj R(fun _ _ H=>H)))Cell))as((_&St&_&Same) &Path).
exact(conj Same(conj St Path)).
Qed.
Lemma YhJz(origin pre t:S)bs pl rows n bo arr tx log buf address msg fence first lo ev rec a:YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ye9 origin bs pl rows n bo arr tx log buf address msg fence first lo ev rec a pre ->YrS pre t ev ->YtP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first t.
Proof.
intros Fr Low Gap(((_&St&_) & (_&aa&ak&Linked) &Tables&_) &Buf&_)Tail.
pose proof(YhJy pre t ev rec 168 bs tx msg fence first Fr Gap St(or_introl eq_refl)Tail)as(A&New&Path).
pose proof(proj1(YhJy pre t ev rec 176 bs tx msg fence first Fr Gap St(or_intror eq_refl)Tail))as B.
destruct(YhJw pre t Path)as(D&Byte&K).
pose proof(Ygym pre t Path)as Keep.
assert(Keys:forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals pre)k).
{ intros k I;apply K;apply in_or_app;now left. }
split.
- exact(proj1(Yxs bs pl rows n bo arr tx log buf msg fence first pre t Tables Keys D Byte Keep)).
- exists ev,rec,aa,ak;refine(conj Fr(conj Low(conj Gap(conj(proj1 New)_)))).
exact(YyR pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Keys D Byte Keep ltac:(intros i[->| ->];assumption)).
Qed.
End Qbxb.
Module Qbxc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QTF QbbE Q1z QRi QbxY QIy QbmH QbXy QbXx Qyq QbVo QbY4 Qar QT Qfa Qb0 Qan Qap QaF QbK QEr Q0E QaD QbG QaU Q8y Qbn Qk3 QaN QQ QbS QjI Qa6 Qab Qai Qcr Qpa QJ QaV Qac Qah Qk7 Qaa QN QG Qaz Qks Qau Qa5 Qwc QbxZ Qqz QbP QeE Qag Qlw Qbxb.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhK0 input ctxt s0 k sys lower h t f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let Qr:=YtP bs pl rows n bo arr tx log builder msg fence first in(forall pre en mid,evaluate(YdM(Yi f0),h)=(None,pre) ->Yy pre=Yy en ->reached(Yi f0)h Ybo en ->Ymd en ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->Qr mid) ->Qr t.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Qr Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcE s ev rec St)as Lo.
pose proof(YhJu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(YdM(Yi f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->YrS pre t ev ->Qr t).
{ intros pre L Tail;exact(YhJz s pre t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Gap L Tail). }
assert(Args:exists op,(op=244 \/op=250) /\fst(YkC(Yi f0))=fst(YkC(Yoy op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target Yhd[] (Yi f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(YkC(Yi f0)))QEr.after_started))by(destruct Kind as[->| ->];reflexivity).
pose proof(YaO _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
-
destruct(YfSq op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(Y3X bs pl rows n bo arr tx log builder msg fence first mid t(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YgSb en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(Reject pre LiveP(YgSh h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit)).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YfSr op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L);exact(Reject t LiveP(YYE t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya6 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Ywe input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP(YgSn h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End Qbxc.
Module Qbxd.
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
Import Qbd8 Qbcu Qb83 QbxN QbxO QTF QbmE QbT3 QbcV Q5T QbxM QbxU QbYH QbcX QbxW Qbxc Qlw Q8Y QbY7 QTS Qbe1 Qyq Qbd5 Qar QY QT Qb0 Qan QaJ Qbg QbV QaF Qf1 Qwo QaD QoT QdE Qyh QQ QaK Qbk Qab QjN Qai QJ QaV Qac Qaa QN QG Qaz Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhK1 op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl ->
(exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->w2n pl+64<=w2n bs ->Y1z start pl ->YtP bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)Layout SP(stop&Hstop&Al&Lim)PL Input.
destruct(Ygyi start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YhJg s t op bs pl rows n bo arr tx log builder msg fence first
Ms ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YhK0 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h y(YaA op)r ev rec kb D Root(Yn _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))_).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre(value&Result)ReturnFrame.
pose proof(Yn _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(Yn _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygca input ctxt s0 k sys s s op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(YgcX s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YgTW s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YgTG s bs pl rows n bo arr tx log buf address msg fence first lo
start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout(ex_intro _ aa(ex_intro _ ak L))h(YaA op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Mark) &Msg&High) &_).
pose proof(Y8H s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Record Slot)as Up.
pose proof(Yn _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(Ywe input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(Yep pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:YoH en ev rec).
{ unfold YoH,Yj;rewrite<-(f_equal fst Data:memory pre=memory en).
exact(YSs _ _ _ _ Up(YOQ _ _ _(proj1(proj1(proj2 X))))). }
pose proof(Ygdk en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaM en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yie pre en ev rec _(eq_sym(f_equal fst Data))
(Y6M s pre ev rec tail root stack Chain N Up)))). }
pose proof(YgeO en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(YhJf en mid _ Men Launch)as Keys.
pose proof LayoutPre as(w&q&items&_&PW&_&_&Cache&_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yo en top)by(unfold Yo;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yo mid stop).
{ change(Yo(Yl mid)stop);rewrite<-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Yggm en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
assert(Keep:forall p,w2n pl<=w2n p ->w2n p+8<=w2n top ->memory mid p=memory pre p).
{ intros p Above Below.
rewrite(f_equal fst Data:memory pre=memory en).
exact(YhJq input ctxt s0 k op h en mid ev rec tail root stack pl top
D GlobalHit Op Reach Entry Input SP He HighTop p Above Below). }
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be en=be pre)by(rewrite B0;exact(reached_byte_order _ _ _ _ Reach)).
refine(YhJs input ctxt s0 k en mid ev rec[]bs pl rows n bo arr tx log builder msg fence first a b top stop
D Here(proj1(proj1 St))Aen _(conj Fr(conj Sep _))
(Yol pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Data)Dom Byte New)Launch Men Args(lookup_handles_data pre en _ _ _ _ _ _ _ _ _ _ _ _ IxPre(eq_sym Data)Dom Byte)He Hz Al(conj Growth Lim)
(Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))_).
- destruct Aen as(hp0&fp&sp& (_&Fp&Sp) &_&_&_&Fit&_).
pose proof(proj1(proj2 St))as(base&cap&top0&_&_&T&Bound&_).
rewrite Sp in T;injection T as<-.
exists fp,sp;exact(conj Fp(conj Sp(conj Fit Bound))).
- intros word0 I0;inversion I0.
- intros word0 A0 B2;rewrite<-(f_equal fst Data:memory pre=memory en);apply Keep;lia.
Qed.
End Qbxd.
Module Qbxe.
Import Qcz QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QEy Qey Qhe QPB Qb6 Qblo Qbme QKp QgK QeH QY QT Qag Qav QcR Qap Qbg QaT QaF Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QaU QQ QbS Qa6 Qab Qai Qbl Qc9 QdT QdG QzQ Qaf Qao Qts QJ Qb8 Qaa QN QdC QG Qaz Qbv Qar QbkP Qbk6 Qyq Qan Qbqr Qbqs Qwc Q6P Qbk5 QdX Qqz.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yh guestAst.
Import extra.
 
Theorem YhK2 head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj origin y bs pl rows n bo arr tx log buf address anchor fence first lo kb in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys prologue en ->storage_layout start origin bs pl rows n bo arr tx log buf address anchor fence first lo kb ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybv en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/Ycb en bs tx anchor fence first sender) ->
(YcL bs recipient \/Ycb en bs tx anchor fence first recipient) ->YF origin parent ->YfB origin bs pl rows n bo arr tx log buf address anchor fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir anchor fence first floor packet stop en ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Ybr head bs pl rows n bo arr tx log buf cell dir anchor fence first floor packet stop t/\ YqX(set_locals ls(dec_clock s))t bs tx anchor.
Proof.
intros builder Step D start U P Sys ProSite Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR Parent Packet L0 PL Out BA Low SP Nib OriginHead FP FB Ge.
pose proof(Yn _ _ _ _ _ _ Sys ProSite)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good Qey.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCy input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YIc input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf' &log' &jstop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlR;lia).
assert(Order:Yak block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite(proj2(Yal _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QPB.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8j en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycg en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcD s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YuW en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb8 en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,YcL block key \/Ycb en block tx anchor fence first key ->YcL block key \/Ycb m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yca en m _ _ _ _ _ _ Preserve K)]. }
refine(Yh6v head cell dir floor packet stop parent input ctxt s0 k sys origin m t v lower buf address lo kb block pl rows n bo arr tx j anchor fence first sender recipient
D Sys(Yn _ _ _ _ _ _ ProSite Move)Layout AfterKey _ Initial U P Run Time Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)Parent Packet PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead FP FB _ _).
- apply(Y7P origin block pl rows n bo arr tx j buf address anchor fence first lo kb Before BeforeTx en m);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))).
- refine(Yvb head block pl rows n bo arr tx j buf cell dir anchor fence first floor packet stop en m
Me Dom(reached_byte_order _ _ _ _ Visit)_ _ _ Ge).
+intros;now rewrite G.
+now rewrite G.
+intros a _;exact(f_equal(fun d=>fst d a)Same).
- intros u last rv key Seen Su Ready Gu A Read Commit.
destruct(Y7i origin block pl rows n bo arr tx j buf address anchor fence first lo start parent kb Layout Packet Parent)as(ws&item&items&Placed&Gap&Seed&Prefix).
destruct(Su ws item items Placed Gap Seed Prefix)as((prior& (rn&State) &Fl) &_).
refine(Yh6w input ctxt s0 k head u last block pl rows n bo arr tx j buf cell dir floor packet stop anchor fence first address key rv
D M(Yn _ _ _ _ _ _ At Seen)Gu _ PL Before BeforeTx Out BA Low Order Read A Commit).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl].
Qed.
End Qbxe.
Module Qbxf.
Import Qcz QdD.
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
Import QFa QCd QPy QI1 QNr Qb6 Qblo Qbmf QY QT Qap QaF Qaj QaU QQ Qab Qai QdG Qao QJ Qb8 Qac Qah QoD Qaa QN QdC QG Qks Qbmk Qyq Qbk5 Qar Qbxe Qan Qwc Q6P QdX QaD Qqz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ynj origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhK3 head cell dir floor packet stop parent sys input ctxt s0 k lower(en entry p:S)child cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ybo en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step p ->Yy en=Yy pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybo en(Yi guestFn_frame_start)entry ->
(forall key,List.In key Yyc ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->YYw pre en bs tx msg fence first ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YF entry child ->YH child ->Yj entry child 112=panSem.Word cm ->reached(Yi guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->lower<=clock(snd(evaluate(prologue,p))) ->YF origin parent ->YfB origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop p ->forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\ YqX(set_locals ls(dec_clock s))t bs tx msg.
Proof.
intros D start U P Sys Main Layout Old Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time Parent Packet L0 PL Out BA Floor SP Nib OriginHead FP FB Ge.
pose proof(Yn _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YgkE pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YO0 pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.
destruct Seed as(Tp&R&K&Links).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
exact(YhK2 head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys(Yn _ _ _ _ _ _ Main(Yn _ _ _ _ _ _ At Pro))Layout Old Whole Time ltac:(unfold YF;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgW entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A)
(YgW entry p _ _ _ _ _ recipient(Ya4 entry p _ _ _ _ _ E)C)Parent Packet L0 PL Out BA Floor SP Nib OriginHead FP FB Ge site s args body ls rt
Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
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
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QFa QbqY QbeI QI1 Qb8V Qar Qmj Qd6 Qah QN QdC Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Definition YhK4(x:S):Prop:=Ready x/\YJ9 x bs tx msg.
Lemma YhK5(x y:S)hp stop:YhK4 x ->Yo x hp ->Yo y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs") ->FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts") ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->YhK4 y.
Proof.
intros(Init&Reads)H P Al Span BG TG D B Keep.
split;[exact(YghI pre bs pl rows n bo arr tx log builder msg fence first x y hp stop Init H P Al Span BG TG D B Keep)|].
destruct(proj1(proj1 Init))as(h&old&fresh&warm&L).
pose proof(proj1 L)as Eq;unfold Yo in H,Eq;rewrite H in Eq;injection Eq as<-.
refine(proj1(Yh6U x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L P(proj1 Span)D B _ Reads)).
intros a I;apply Keep;[exact(YIi x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a I)|exact(Ytc x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a I)].
Qed.
Lemma YhK6(x y:S):Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->YhK4 x ->YhK4 y.
Proof.
intros E D B R.
destruct(proj1(proj1(proj1 R)))as(h&old&fresh&warm&P&Al&Lim&_).
assert(G:globals y=globals x)by exact(f_equal snd E).
refine(YhK5 x y h h R P _ Al(conj(N.le_refl _)Lim)_ _ D B _).
- unfold Yo;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros;now rewrite(f_equal fst E:memory y=memory x).
Qed.
End Prologue.
End Qbxg.
Module Qbxh.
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
Import QFa QbWX QbWZ QbeJ Qbxg Qar Qcs QT Qag Qa2 Qci Qav QcR QjA QZ Qap QaF Qaj Qco QfX QQ Qab QgI Qc9 QvJ QRP QdG Qaf Qao QJ Qbu Qaa QN QdC QG QkT.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(YhK4 pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YhK7 input ctxt s0 k(p:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->sourceBase<=w2n bs ->forall site args,YN site(strlit "run_precompile")args ->YcF prologue p Ready site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yhh)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
destruct(YYn x y(strlit "run_precompile")args Yhh ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(Range:Ygg en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yae _ _ _ D)as Base.
assert(Pure:Yhm Yhh=true)by(vm_compute;reflexivity).
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)
(Yhh,en)Hit Pure _ _ Run(YZt r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YhK5 pre bs pl rows n bo arr tx log builder msg fence first x y hp stop Init Ptr End Align Span _ _ Dom Byte _).
- exact(Yar _ _(proj1 block_pointer_after_init)(Yhh,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yar _ _(proj1 message_transaction_pointer)(Yhh,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Above Below.
exact(YghJ input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim Above Below Run Flow).
Qed.
Lemma YhK8 input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)x ->YH child ->YF x child ->scratchStart<=w2n floor ->YgX x child floor ->Ready x ->evaluate(Yi guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ready y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgOd x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YhK5 pre bs pl rows n bo arr tx log builder msg fence first x y hp top Init Ptr Stop Align Span _ _ Dom Byte _).
- exact(YbI _ _(Ybx(strlit "bs")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- exact(YbI _ _(Ybx(strlit "ts")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- intros a _ Low.
refine(YZl input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
End Prologue.
End Qbxh.
Module Qbxi.
Import QbeH.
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
Import QFa QI1 Qbxg Qbxh Qqz Qar Qe0 QT Qag Qci QcR QjA Qap QjW QaF Qaj QaU QQ Qab QdT Qj8 Qw2 QdG Q5J Qaf Qao QJ QYG Qaa QN QdC QG QkT.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(head:S)(buf cell dir:word 64)(low:N)(packet stop:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(YhK4 pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YhK9 input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->scratchStart<=w2n floor ->YgX p child floor ->
(forall w,w2n floor<w2n w ->YwM p w) ->sourceBase<=w2n bs ->Ready p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Yxr pre bs pl rows n bo arr tx log builder msg fence first t/\ YqX(set_locals ls(dec_clock s))t bs tx msg) ->Ready z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Low Init Run Flow Time Move.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof YghF as Check.
refine(Yux prologue p Ready(YhK6 pre bs pl rows n bo arr tx log builder msg fence first)YGw _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y3D f Name)as[->|[->| ->]].
- intros x b ls rt v y At Prev Enter Body Good.
destruct(Move site x args b ls rt At Here Enter v y Body Good)as(H&Re).
exact(conj H(proj1(Re(proj2(YhK6 pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))))).
- exact(YhK7 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Root Ev Fr Low site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:YgX x child floor).
{ apply(YtJ p x child floor Fr Fresh).
intros w Later.
refine(YW7 input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YP _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcD x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yi guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(YhK6 pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev)as TablesX.
exact(YhK8 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
Qed.
End Prologue.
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
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QFa QI1 Qbxg Qqz Qar QT Qag Qe5 Qd2 Qf5 Qcc QZ QbD Qap QaF QbG QaU QQ QdG QJ Qac QN QdC QbAF QlO QxC Qgx Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(YhK4 pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YhKA(x y:S):Yl y=Yl x ->Ready x ->Ready y.
Proof.
intros E(H&R);split.
- exact(YO0 pre bs pl rows n bo arr tx log builder msg fence first x y E H).
- exact(proj1(YyV x y bs tx msg E R)).
Qed.
Lemma YhKB(x y:S)ev rec:Ready x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YdAE ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,YeF ev rec a ->memory y a=memory x a) ->Ready y.
Proof.
intros R Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1(proj1 R)))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
refine(YhK5 pre bs pl rows n bo arr tx log builder msg fence first x y hp hp R Ptr _ Al _ _ _ Dom Byte _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Lim).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _ Bound;apply Keep;destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
change(w2n Yz)with scratchStart in Lim;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhKC(s t:S)ev rec ret:mapped s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yi guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yaf r ->Ready z) ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ready t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YTE _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yar _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yar _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Ready before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(YhKA z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yhz handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhR z(strlit "evm_empty")).
refine(Ytt _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YKU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(YhKA u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
exact(YhKB st u ev rec(YhKA z st Hst(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R&Prev).
apply(YhKA last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YJV _ _ _ _ R Tail)as(G&W).
refine(YhKB before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End Qbxj.
Module Qbxk.
Import Qcz QdD.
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
Import QFa Qbk5 Qbk6 QbqY Q6P Qbxf QNW Qbxi QI1 Qbxg Qbxj Qwc QbxM Qb8V QbfZ QNr QbfT Qqz Qyq Qbmh QbP QeE Qar QT Qag QjA Qan QZ Qbg QaF Qaj QaD QbG Qd6 QQ Qab Qai QJ QaV Qac Qah Qaa QN QdC QG Qks Qae QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ynj origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhKD head cell dir floor packet stop parent sys input ctxt s0 k lower(en t:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ybo en ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->Yy en=Yy pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybo,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YYw pre en bs tx msg fence first ->YgzZ en t rec ->memaddrs t=memaddrs en ->be t=be en ->let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped pre ->G pre ->YF origin parent ->YfB origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Y1z start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YJ9 pre bs tx msg ->YhK4 pre bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&Keys&Older&Globals)Dt Bt G Mpre Gpre Parent Packet L0 PL Out BA FL Nib OriginHead Input FP FB Reads.
pose proof(Yn _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
refine(YhK6 pre bs pl rows n bo arr tx log builder msg fence first final t End(eq_trans Dt(eq_sym(eq_trans Df Di))) (eq_trans Bt(eq_sym(eq_trans Bf Bi)))_).
refine(YhKC pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaO _ _ _ _ Pro))as TimeP.
destruct(YgkG pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
assert(Initial:Step p).
{ apply(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E).
pose proof(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&_).
assert(H:Yo entry hp).
{ unfold Yo;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(YgzX origin pre entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr0 H Al(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte)_ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros ws item _ _ a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
assert(Gp:G p).
{ apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E).
refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre entry Mpre(eq_trans Di Dom) (eq_trans Bi Byte)_ _ _ Gpre).
- intros key I0;rewrite(Keys key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- assert(Check:forallb(Qag.entry_ok(Yag true)Yhr)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(K:keeps_key(Yag true)Yhr Ybo=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _ Check _ _ _ _(proj1 Me)K At)),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros a Bound;rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(YhK3 pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first head cell dir floor packet stop parent sys
input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
assert(ReadP:YJ9 p bs tx msg).
{ refine(proj1(YyV entry p bs tx msg E _)).
destruct(proj1 T)as(hp&old&fresh&warm&L).
assert(H:Yo entry hp).
{ unfold Yo;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact(proj1 L). }
refine(proj1(Yh6U pre entry bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm L H(N.le_refl _) (eq_trans Di Dom) (eq_trans Bi Byte)_ Reads)).
intros a I.
pose proof(Ytc pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a I)as Bound.
pose proof(proj1(proj2(proj2 L)))as Lim;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
refine(YhK9 pre bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Low(conj Seed ReadP)Body Flow TimeP _).
- change(YgX(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y0f input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
exact(proj2(Frame site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
End Prologue.
End Qbxk.
Module Qbxl.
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
Import QaA QcI QbkM Qxl Qyq QEP Qar Qsq QaD QkZ Qmj Qd6 QmQ Qbh QN Qaq Qae Qad Qb8p Qwc QY QZ QbP QmA Qea Qvv QQ.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import ListNotations.
 
Lemma YhKE {F}(head start x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir address msg fence first floor packet stop lo kb:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped x ->Yo x hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
(forall a,(w2n bs<=w2n a \/w2n YG<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory x a) ->Yj t pl 48=Yj x pl 48 ->Yj t pl 56=Yj x pl 56 ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem P48 P56(ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows) (Pair& (Warm&Fields) &Early).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&_).
pose proof(Yc3 x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(LK:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[left;exact(YIi x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(Ytc x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(Yf4M x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia)After _ LK).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros[];apply Keys;cbn;tauto.
+intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+split.
*apply(Yrv x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(YhK x t tx Fields);intros spec I;pose proof(YCz spec I).
unfold Yj;apply LK;right;left;unfold YB;rewrite Yq by lia;lia.
+intros a Hit;rewrite<-(Early a Hit).
destruct Hit as[Hit|(_&Bound&LowWord&_)];[|apply Mem;lia].
destruct Hit as[<-|[<-|[<-|[<-|[]]]]];[exact P48|exact P56| |];apply Mem;rewrite Yq by lia;lia.
Qed.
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
Import QaA QcI QbkM Qxl Qyq QEP Qar Qsq QaD QkZ Qmj Qd6 QmQ Qbh QN Qaq Qae Qad Qb8p Qwc QY QZ QbP QmA Qea Qvv QQ.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import ListNotations.
Import Qbxl Q55 QOZ.
Section Catalog.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
 
Definition YhKF(x:state 64 F):Prop:=forall y,Yln x y ->G y.
Lemma YhKG x:mapped x ->G x ->YhKF x.
Proof.
intros M Gx y(Gl&D&B&Low).
refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M D B _ _ Low Gx).
- intros;now rewrite Gl.
- now rewrite Gl.
Qed.
Lemma YhKH x y:Yln x y ->YhKF x ->YhKF y.
Proof.
intros(Gl&D&B&Low)Old z(Gz&Dz&Bz&Lz).
apply Old;refine(conj(eq_trans Gz Gl)(conj(eq_trans Dz D)(conj(eq_trans Bz B)_))).
intros q L;exact(eq_trans(Lz q L)(Low q L)).
Qed.
Lemma YhKI x:YhKF x ->G x.
Proof. intro H;apply H;repeat split;intros;reflexivity. Qed.
Lemma YhKJ start x y address lo kb:mapped x ->mapped y ->fresh_step x y ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhKF x ->YhKF y.
Proof.
intros M My(hp&top& [P T Al Span _ _ D B Old] &Keys&_)PL Before After Low O BA FB Layout Q.
apply(YhKG y My).
refine(YhKE head start x y hp top bs pl rows n bo arr tx log buf cell dir address msg fence first floor packet stop lo kb
M P T Al Span D B _ Before After Low O BA FB(fun a _=>Old a)_ _ Layout(YhKI x Q)).
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- destruct Layout as(_&_&_&_&_&_&_& (_&_&_&p&_&_&_& (H&_&_&_&TF&FM&MT&FH&_) &_) &_).
pose proof(Yc3 x hp p P H)as ->;pose proof(w2n_lt hp).
unfold Yj;apply Old;rewrite Yq by lia;lia.
- destruct Layout as(_&_&_&_&_&_&_& (_&_&_&p&_&_&_& (H&_&_&_&TF&FM&MT&FH&_) &_) &_).
pose proof(Yc3 x hp p P H)as ->;pose proof(w2n_lt hp).
unfold Yj;apply Old;rewrite Yq by lia;lia.
Qed.
End Catalog.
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
Import asm.
Import Ast.
Import Qadr Qbe QaB QU QEB Qbc QQ Qaw Qab QJ Qac Qah QN Qae Qbo QeD Qau Qad.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate Yh guestAst.
Import Q55.
 
Lemma YhKK {F}(s t:state 64 F)ret(P:state 64 F->Prop):mapped s ->evaluate(YiW,s)=(Some(panSem.Return ret),t) ->
(forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x,P x ->Y8 x) ->(forall x y,mapped x ->mapped y ->fresh_step x y ->P x ->P y) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->P t.
Proof.
intros M Run Keep Arena Fresh Code.
assert(Same:forall x y:state 64 F,Yl y=Yl x ->P x ->P y).
{ intros x y E;exact(Keep x y(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(Ydq _(YbV 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Keep x y G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdGb,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yao3 _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YQ _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdGc,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(YbV 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
assert(Py:P y)by(exact(Keep mid y Ec D B(Same z mid eq_refl Pz))).
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YQ _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YR4 YdGd,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YR4,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read YR4 gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard).
- pose proof(Read YR4 gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YQ _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(YgTR after fin(strlit "da")YdGf YdGe ret Ma(Arena _ Pa)Decision)as(u&out&Step&R&Q&Eq).
apply(Same out fin Eq);exact(Read YdGe u out _(path_mapped _ _ _ _ Ma R) (Fresh _ _ Ma(path_mapped _ _ _ _ Ma R)Step Pa) (proj2(proj2 delegation_readers))Q).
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
Import Ast HostMemory.
Import Qk3 QdE QkL Qij Q0x QbVj QCV QbXz QDN Qo3 Qar QY Qh7 QZ Qap QbK Qye QaD QaU QQ Qi2 Qxn Qao QJ QN Qdv QG Qae Qam Qau Qad Qwc QbP QeE Qag.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Lemma YhKL(head start x t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site args p ls rt r:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz x ev rec ->Yad x ev ->Y8 x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->G x ->G t.
Proof.
intros G Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl Gx.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x t M Dom Be _ _ Low Gx).
- intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try(apply K;cbn;tauto).
+refine(Yar(strlit "bal_accounts")Yhr _(Yda,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
+refine(Yar(Yag false)Yhr _(Yda,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
- refine(Yar(Yag true)Yhr _(Yda,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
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
Import Parameters.
Import SourceSemantics.
Import Qmf QaB Qjt Qwc Qqz QbN8 QbHN Qar QY QT QU QC1 Qcx QZ Qap QaF QQ QbO Qbl Qac Qby Qbm Ql9 QN Qas QcY QhO Qae Qcp Qad Qam Qa3 QuY Qk3 QTS QwR QJ QaU Qao.
Import lemmas.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import extra.
Import alignment.
Lemma YhKM {F}(head s t:state 64 F)ev r hp addr ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yx r) ->YJX(Yx r)(array_order(table_arrays_at r))(YcX(table_arrays_at r))addr hp(Yau r) ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 Ready Before Low O After Init.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycg s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygp 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t(eq_trans EndFrame Inner)).
exact(YfyS head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp addr(n2w 1)rv Men(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)Before Low O After(or_introl S152)
(YhF s en hp r eq_refl eq_refl eq_refl Row)Hp Ready eq_refl eq_refl eq_refl SetCall).
Qed.
Lemma YhKN(head x z:state 64 HostMemory.HostMemory)ev args p ls rt v bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet stop:w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->mapped x ->YH ev ->YF x ev ->YjS x bs pl rows n bo arr tx log builder msg fence first ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YFh(set_locals ls(dec_clock x))ev ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros Before Low O After M Fr Act Root Enter.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(s:=set_locals ls(dec_clock x)).
intros Run(addr&Key&start&Start&Rel)Old.
destruct(YOb x s bs pl rows n bo arr tx log builder msg fence first ev eq_refl Root)as(a&b&Tables& (fl&Rows) &A&B).
destruct(YEA s bs pl rows n bo arr tx log builder msg fence first ev fl a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yx a=Yaa(memory s)ev 168)by congruence.
assert(Field:Yj s msg 152=panSem.Word(Yx a))by(rewrite Addr,A;apply Ybp).
assert(Slot:Yj s ev 168=Word(Yx a))by(rewrite Addr;apply Ybp).
rewrite<-Addr in Rel;pose proof H as H0;unfold Yo in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Yaa in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
exact(YhKM head s z ev a hp addr v bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Fr M Act Slot Ra H0 Limit Key Run Field Rel Before Low O After(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x s eq_refl Old)).
Qed.
End Qbxp.
Module Qbxq.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QwN Qjt QbMi QbHR Qbih Qwc Qqz Qar QT QU QbHP QbHQ Qan QZ Qaj QaD QgB Qr1 QQ QbS Qa6 QbO Qab Qai Qce QJ QaV QeI Qgl Qac Qaa QaI QN QG Qaz Qam QdX Qau Qad QbXp QPA QO4.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem YhKO input ctxt s0 k sys ex ef v lower head buf cell dir floor packet stop bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G ex ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YfR ex tx(YE bs) ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->Yd6 ex bs tx target ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ef.
Proof.
intros D start builder G Sys Visit U P Time Sponge Gap After SP Nib OriginHead PL O BA Low Prefix RM C Idx Order Addr Mode Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yi guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh1 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbZ en bs tx)by exact(YdO ex en _ _ eq_refl Idx).
assert(Key:Yd6 en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YKg true ex en tx target eq_refl A)(YDY ex en bs target eq_refl B)). }
destruct(Yf5 en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yao en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(VisitEn:reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_get_account)en).
{ exact(Qaa.Yn _ _ _ _ _ _ Visit ltac:(rewrite Sh;exact In)). }
pose proof(Ygrm input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target v1
D M0 Sys VisitEn U P(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ex en eq_refl Prefix)PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb Kaddr Body ltac:(lia))as CacheZ.
destruct(Y92 input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi9 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yao u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfR u1 tx(YE bs))by exact(Yi9 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yi guestFn_ext_code_of=Yi guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh1 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yh(strlit "get_code")=Some(ps,(Yi guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yao en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfR en2 tx(YE bs))by exact(Yi9 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yi guestFn_ext_code_of)ex(Yi guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOE input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Yfxj head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en2 z2 v2(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z en2 eq_refl CacheZ)C2 PL(proj1 Order)Gap ltac:(lia)O BA Low Me2 Sk Body2)as Cache2.
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 last2 Final(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z2 u2 eq_refl Cache2)).
Qed.
End Qbxq.
Module Qbxr.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QIy Q37 QbmC Qyq QbVo Qar QT Qkh Qb0 Qan Qaj QaD Qyh QQ Qa6 Qfq Qab Qai Qao QJ QaV Qk7 Qaa QN QG Qaz Qam QbcY Q1z Qap Qx7 Qbp Qbvz Qbxm Qbxq Qwc Qqz QdX.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhKP head cell dir floor packet stop address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YH ev ->w2n rec+104<=w2n ev ->Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(before_mark Yb0(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->let L:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb/\
YhKF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y in
record_words x z rec/\(L x ->L z).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After SP Nib OriginHead PL O BA Low Fr Gap St Handles Here At Enter Run Key L.
destruct(YhHE address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Handler U P Time Sponge Order Before KeyGap After Fr Gap St Handles Here At Enter Run Key)as(Rec&Pass).
split;[exact Rec|intros(Lay&Cat);split;[exact(Pass Lay)|]].
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
apply(YhKG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(YQ _ _ _ _ Run M)).
exact(YhKO input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first target
D Sys Path U P ltac:(lia)Sponge KeyGap After SP Nib OriginHead PL O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl(YhKI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x Cat))RM C Idx Order Addr Mode Run).
Qed.
End Qbxr.
Module Qbxs.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3h QCV QbcJ QbcO QHV Q1z QbbY QRi QbfI QbfU Qee QIy Qbbu QPD QTS Qyq Qar Qx7 QY QT QU Qkh Qan QZ Qap Qbp QaF Qf1 Qaj QaD QgB Qgv Qk3 QQ Qa6 QSw Qab Qai Qao QJ Qac Qaa QN QG Qam Qau Qad QbfV Qblt Qhe QbmT Qxl QfM Qblo Qjp QaV Qm5 QEP Qjh QbNG Qb8 Qbih Qbip QbqX Qqz Qwc Q6P Qbk5 QbVo QdX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhKQ head cell dir floor packet stop input ctxt s0 k sys h op ev rec a lower kb:let f0:=YaA op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->YF h ev ->Yl h=Yl s ->Y8 s ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Yj4 bs pl rows n bo arr tx log buf msg fence first s ->YcB bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->cellP s ev rec a(memory s a) ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb0(Yi f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
Packet PL O BA Low SP Nib OriginHead site f args x p ls rt val z Names Here At LiveX Enter Run Sender LayoutX Gx.
destruct Names as[->| ->].
- destruct(Ygk6 bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter(YZQ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yd6 en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YoS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Yf5 en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Ygrm input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val
D M0 Sys Path U P(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
+assert(Held:Ycb en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(Yhg x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(Ylf en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
refine(proj1(Ygrw input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val
D M0 Sys Path U P(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)_ PL Before After O BA Low SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T))).
destruct(Yjj start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl LayoutX)as(ws&it&items&_&_&_&_&_&_&prior& (rn&State) &Base).
exists prior;split;[exists rn,items;exact State|exact Base].
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YWz op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Le as((_& ((Rz&Cz) &_) & (Ix&_) &_) &_).
refine(Yh6S input ctxt s0 k sys head cell dir floor packet stop en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Layout(proj1 Ix)Addr KeyArg _ Run(Y7i s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet(proj1(proj1(proj1 Cell))))PL O BA Low SP Nib OriginHead(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)).
intros w q list0 P0 G0 F0 C0;exact(conj(Rz list0 F0)(Cz w q kb C0)).
Qed.
End Loss.
End Qbxs.
Module Qbxt.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV Qbvr Qxo Qbvz QbbE Qbw0 QbW5 Q1z QbbY Q0H QbcY QRi Q7T QbcQ Q55 QbfV Qee QIy Q37 QbmH QNO QbXz QbY0 QTS QSP Qbvv Qyq QbVo Qar Qx7 QY QT Qkh QYF QEB Qb0 Qan Qap QbU Qbp QaF Qf1 QbK Qaj QaD Qgv Qbn QpP QdE Qk3 QQ Qa6 Qfb Qab Qai Qao QJ Qac Qah Qaa QN QG Qaz QAs Qam QbRO Qau Qa5 Qbxm Qbxn Qbxo Qbxp Qqz Qwc Qbxr QdX Qbxs Q6P.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhKR head cell dir floor packet stop input ctxt s0 k sys lower h pre op r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->
(op=241 \/op=242) ->Yl h=Yl s ->evaluate(before_mark Yb0(Yi f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->YgTc s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcB bs tx msg fence first s ev ->let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb/\YhKF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target G0 SP Nib OriginHead PL FL O BA FB Gs Packet.
pose proof(YhKH head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as ShiftQ.
pose proof(YhKG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as SeedQ.
pose proof(YhKI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as HereQ.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(Ygcc s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>YhKP head cell dir floor packet stop address lo kb buf input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After SP Nib OriginHead PL O BA FL Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\YhKF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x).
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Ev:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ygk8 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ylw s x ev msg).
assert(Shift:forall x z,Ypa x z ev ->Extra x ->Extra z).
{ intros x z D0((Lx&Qx) &T);exact(conj(conj(YYB start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(ShiftQ x z(proj1 D0)Qx))(Move x z D0 T)). }
enough(Result:((YkD s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y8 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YgZb s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((YkD s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y8 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ split;[exact(YhH8 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX(proj1 Lx0))|].
exact(SeedQ z(YQ _ _ _ _ Body Mx)
(YhKL head start x z ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good(HereQ x(proj2 Lx0)))). }
2:{ exact(Yqt s x z rec Rx(Y3Y start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ymj in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(before_mark Yb0(Yi f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YE4 bs tx(set_locals ls'(dec_clock y)))as Key.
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
apply Join;[exact Lz|exact(Yqt s x z rec Rx W)|].
split;[exact(YhHF s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender(proj1 Lx0))|].
exact(SeedQ z(YQ _ _ _ _ Body Mx)
(YhKQ s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop
input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
Packet PL O BA FL SP Nib OriginHead site f args x p ls rt val z Account Here Visit I0 Enter Body Sender(proj1 Lx0)(HereQ x(proj2 Lx0)))). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YFh(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgTO op h x site args Op Mh Visit Here _).
destruct(wmark(YgV op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y6t x ev ls Fr(proj2(proj2 I0))).
exact(YgTN op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y4q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgTK x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ split;[exact(YhH9 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key(proj1 Lx0))|].
exact(SeedQ z(YQ _ _ _ _ Body Mx)
(YhKN head x z ev args p ls rt val bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet stop Before FL ltac:(lia)ltac:(lia)Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Enter Body Key(HereQ x(proj2 Lx0)))). }
2:{ exact(Yqt s x z rec Rx(YRr x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yql s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb0(Yi f0))h YiW en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(YhKK en z val(fun y=>Live ev rec a y/\record_words s y rec/\LayoutAt y)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ split;[|refine(ShiftQ u y _(proj2 Su))].
2:{ refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
refine(YYB start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _) (proj1 Su)).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Mu My Fresh(Lu&Ru&Su);split.
-- exact(Yga7 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(YhGz start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh(proj1 Su))|exact(YhKJ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop start u y address lo kb Mu My Fresh PL Before ltac:(lia)FL O BA FB(proj1 Su) (proj2 Su))]].
destruct Fresh as(_&_&_&_&Hi).
exact(Yqt s u y rec Ru(YRr u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiW en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yqt s x y rec Rx Kp)(Pass(conj(Yjj start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl(proj1 Lx0)) (ShiftQ x en(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) (proj2 Lx0)))))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yqt s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(conj(Yjj start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)(SeedQ h Mh(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h H Gs)))|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qbxt.
Module Qbxu.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbdp Qbdr QTF Q6P Qbxm Q7E Qbxt Q1z QRi Qwc Qlw Qee QIy Qbxb QbXy Qyq QbY4 Qar Qx7 QT Qfa Qb0 Qan Qap Qbp QaF Qf1 QbK QaD QaU Qbn Qk3 QaN QQ Qa6 Qai QJ QaV Qac Qah Qaa QN QG Qaz Qks QdX Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhKS head cell dir floor packet stop input ctxt s0 k sys lower h t op r ev rec kb:let f0:=YaA op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->
(forall pre u en mid val,evaluate(before_mark Yb0(Yi f0),h)=(None,pre) ->
(exists target,caller_path Yb0 target u(Yi f0)h) ->Yy pre=Yy u ->r=Some(panSem.Return val) ->reached(Yi f0)h Ybo en ->YF en ev ->Yy en=Yy u ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->YEx u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->YtP bs pl rows n bo arr tx log builder msg fence first mid) ->YtP bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout G SP Nib OriginHead PL FL O BA FB Gs Packet Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcE s ev rec St)as Lo.
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark Yb0(Yi f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre/\YhKF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Run Fl;exact(YhKR s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target SP Nib OriginHead PL FL O BA FB Gs Packet). }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->YrS pre t ev ->YtP bs pl rows n bo arr tx log builder msg fence first t).
{ intros pre L Tail;exact(YhJz s pre t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Gap L Tail). }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygg2 h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L&Q).
exact(Reject t LiveP(YYE t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L&Q).
pose proof(YhKI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q)as Gpre.
destruct(classic(YrS pre t ev))as[Tail|No].
{ exact(Reject pre LiveP Tail). }
assert(Arenas:forall en,reached(Yi f0)h Ybo en ->Y8 en).
{ intros en Here.
pose proof(Yn _ _ _ _ _ _ Hit Here)as A.
refine(Ywe input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys A)_).
pose proof(YaO _ _ _ _ A)as T.
destruct(evaluate(Ybo,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(YggH f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
exact(Y3X bs pl rows n bo arr tx log builder msg fence first mid t Back(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L Gpre)).
Qed.
End Loss.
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
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qbcu Q5T QQF Qbsv QbfQ QbfS Qbd7 QY QT Qa2 QU Qb0 Qcx QcZ QZ QbD Qap QjW Qbg QbV QaF Qaj QtM QbG QQ QbO QiZ QC3 Qgp Qx9 Qo1 Qab Qai QJ QaV Qac Qah Qby QiW Qkl Qaa QN QG Qxv Qp7 Qks Qae Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma YhKT input ctxt s0 k s t msg kind ret hp fp sp hA hK:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yi guestFn_frame_open)s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->YaK s hp fp sp ->Ybz hp fp sp ->w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->w2n(Yaa(memory s)msg 120)+63<dimword 64 ->Yj s msg 152=panSem.Word hA ->Yj s msg 160=panSem.Word hK ->w2n hA+32<=scratchStart ->w2n hK+32<=scratchStart ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
Yj t child 168=panSem.Word hA/\Yj t child 176=panSem.Word hK.
Proof.
intros D start R Kd Ms P O Low Fit F120 GA GK BA BK Run.
assert(LA:Yaa(memory s)msg 152=hA)by(unfold Yaa;unfold Yj in GA;rewrite GA;reflexivity).
assert(LK:Yaa(memory s)msg 160=hK)by(unfold Yaa;unfold Yj in GK;rewrite GK;reflexivity).
destruct(Yd1U input ctxt s0 k s t msg kind ret hp fp sp D R Kd Ms P O Low Fit F120
ltac:(intros i[-> | ->];[rewrite LA;exact BA|rewrite LK;exact BK])Run)as(child& -> &Ev& (CA&CK) &_&_).
exists child;split;[reflexivity|split;[exact Ev|split]].
- rewrite Ybp,CA,LA;reflexivity.
- rewrite Ybp,CK,LK;reflexivity.
Qed.
Lemma YhKU input ctxt s0 k lower(s t:S)ev rec tail root stack aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Ybo s ->lower<=clock(snd(evaluate(Ybo,s))) ->Yj s ev 168=panSem.Word aa ->Yj s ev 176=panSem.Word ak ->w2n aa+32<=scratchStart ->w2n ak+32<=scratchStart ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YoH s ev rec ->Ygdi false s t ev rec ->YAb s ->exists child cr,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\
Yj t child 168=panSem.Word aa/\Yj t child 176=panSem.Word ak.
Proof.
intros D start U Pairs Root Time HA HK BA BK.
intros Chain Nest Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_)Between(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len)Rows.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
destruct(YgeH Ybo s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaK en hp fp msg)by(unfold YaK;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:Ybz hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YL2;rewrite(proj2 Ms)in Valid;exact Valid).
unfold Ybz;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YGE en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(unfold Ybh;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yqo en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y5z en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YQ _ _ _ _ Open Me)as Mo.
pose proof(YG7 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YT0 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(YgeI Ybo s ready endcall cr rv
After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y3g en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YTD en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40)(Ybp en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YVm en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yy t=Yy final).
{ transitivity(Yy last);[exact(f_equal(@Yy _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i&I& ->);rewrite Yq in H by lia;lia. }
pose proof(YgeJ en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:Yyw entry child cr msg).
{
- split.
+apply NNPP;intro Miss.
refine(Ygk0 s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
*constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yi guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbI _ _(Ybx _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfTO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(YtJ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YbV3 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
destruct(YhKT input ctxt s0 k en opened msg(n2w 1) (ValWord child)hp fp msg aa ak
D(Yn _ _ _ _ _ _ Root LocalOpen)K M P Ord(N.le_refl _)Room CodeRoom
ltac:(unfold Yj;rewrite(f_equal fst Data:memory en=memory site);exact(eq_trans Addr HA))ltac:(unfold Yj;rewrite(f_equal fst Data:memory en=memory site);exact(eq_trans Stor HK))BA BK Open)as(c& [= <-] &_&AA&AK).
pose proof(Yn _ _ _ _ _ _ Root LocalStart)as Reach.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D Reach(or_introl eq_refl))as Empty.
assert(Mapped:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ LocalStart))as Tf.
rewrite Body in Tf.
destruct(YhBD input ctxt s0 k lower entry final child cr out msg D Mapped Reach Empty Ev' Cur' Fr Gap Bottom Ptr Q U Pairs Tf Body)as(Ef&Cf&_&KeepF).
exists child,cr;unfold YF in*;rewrite(f_equal snd Final:globals t=globals final).
refine(conj Ef(conj Cf(conj Fr(conj Bottom(conj Gap _))))).
assert(L:forall i,i=168 \/i=176 ->Yj t child i=Yj opened child i).
{ intros i I;destruct(YfTN child cr i Fr Gap I)as(Away&Hi).
unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
rewrite KeepF by first[lia|now right|left;right;exists i;auto|exact Away].
apply Above;lia. }
rewrite !L by auto;auto.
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
Import Qbxg Qlw Qbqv QB4 Qb5 QY Qap QaF QdE QmA Qce Qby Qbh QaI QN Qas.
Open Scope N_scope.
Local Opaque Yh evaluate.
Lemma YhKV {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->w2n(Yaa(memory s)ev 168)+32<=scratchStart/\w2n(Yaa(memory s)ev 176)+32<=scratchStart.
Proof.
intros((hp&old&fresh&warm&H&_&Lim&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&R) &L).
destruct(YUi s hp bound ev msg old fresh warm a b _ W Group R L)as(_&Ta&Tb).
destruct R as(A&B&_);rewrite<-A,<-B.
change(w2n hp<=scratchStart)in Lim.
assert(Bound:forall r,Ybd s hp r ->w2n(Yx r)+32<=scratchStart).
{ intros r(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str(Yx r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
lia. }
exact(conj(Bound a(proj1 Ta))(Bound b(proj1 Tb))).
Qed.
Lemma YhKW(pre t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ev child cr:YhK4 pre bs pl rows n bo arr tx log builder msg fence first t ->Yby pre msg ->Ybg pre ev msg ->YF t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj t child 168=panSem.Word(Yaa(memory pre)ev 168) ->Yj t child 176=panSem.Word(Yaa(memory pre)ev 176) ->
(exists e r,Ya5 t e r) ->YtP bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros(((T&_) &_&Slots&_) &Reads)Order(A&B)Ev Cur Fr Lo Gap AA AK(e&r&St).
pose proof St as(E&C&_);unfold YF in*;rewrite Ev in E;injection E as<-.
rewrite Cur in C;injection C as<-.
assert(M:forall i,i=152 \/i=160 ->Yaa(memory t)msg i=Yaa(memory pre)msg i).
{ intros i I;unfold Yaa;f_equal;apply Slots;destruct I as[->| ->];cbn;auto. }
refine(Yh71 t child cr bs pl rows n bo arr tx log builder msg fence first T _ Reads Fr Lo Gap St _).
- unfold Yby;rewrite !M by auto;exact Order.
- unfold Ybg;rewrite !M by auto;rewrite<-A,<-B.
unfold Yaa at 1 3;unfold Yj in AA,AK;rewrite AA,AK;auto.
Qed.
End Qbxw.
Module Qbxx.
Import QlU.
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
Import Qbd8 Qbcu Qbk5 Qb83 QbxO QTF QbmE QbT3 Q6P Q5T QbdI QbTI Qbxk Qbxu QbdG QNW Q1z QbbY Qbxv Qbxw QRi QbdF Qwc QbxM QbQE Qlw QbfI QbfQ Q8Y QNr QbfS QbfU Qbxa QbY7 Qyq Qbd5 Qty Qar QY QT Qb0 Qan Qcx QaJ Qbg QbV QaF Qf1 Qwo QaD QoT Qbn Qk3 QQ QaK Qbk Qab QjN Qai Qce QJ QaV Qac Qah Qby Qaa QN QG Qaz QdX Qau.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhKX cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc start pl ->Y1z start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
(exists e c,Ya5 t e c) ->YtP bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)Layout Good SP L0 PL BO BA FL Nib Inp FP FB Gs Post.
destruct(Ygyi start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YhJg s t op bs pl rows n bo arr tx log builder msg fence first
Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
pose proof(Yn _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:YaA op=guestFn_op_call \/YaA op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):YjS s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Yj4 bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(YhKS s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout Init Seed Target SP Nib(Ykk input ctxt s0 k sys driver head D Root Path)PL ltac:(lia)ltac:(lia)BA FB Gs Good _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Gpre.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact E).
assert(Flow:YaX(@None(result 64)))by exact Logic.I.
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygei s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Ygk7 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(Ygef s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Yged s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(Yga9 s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YgTe s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
pose proof(YhJx s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as JointPre.
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&MarkPre) &Msg&High) &_).
pose proof(Y8H s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(Yn _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ AtEn))as Clock.
assert(Aen:Y8 en).
{ refine(Ywe input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yy en=Yy pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(Yep pre en ev rec Same Stack)as St.
pose proof(YSs _ _ _ _ Up(YOQ _ _ _(proj1(proj1(proj2 X)))))as Log.
assert(PreChain:YaM pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y6M s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws&item&labels&Work&PW&Placed&Loc&Prefix&Gap0&Regions).
destruct(Y4d pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions(proj1 IxPre)OrderPre MarkPre)as(Tables&Journal).
pose proof(YZQ s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YAb en).
{ refine(Y3j _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(YYv h pre u ev(YaA op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(Ygk3 pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YYi h pre u en ev(YaA op)target bs tx msg fence first
Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.
assert(BaseLow:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Floor;lia).
assert(Initial:Ynj s pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros w q list0 P0 G0 F0 C0;exact(conj(proj1(proj2 Ok)list0 F0)(proj2(proj2 Ok)w q kb C0)). }
pose proof(Ygzb pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(YhKD pre bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop ev sys
input ctxt s0 k lower en mid rec D U P Root AtEn Before After SP Layout Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt(YQ _ _ _ _ Exec Mh)Gpre E Good L0 PL BO BA FL Nib(Ykk input ctxt s0 k sys driver head D Root Path)Inp FP FB(YQ3 pre bs pl rows n bo arr tx log builder msg fence first JointPre))as Heap.
destruct(YhKV pre bs pl rows n bo arr tx log builder msg fence first ev a b New)as(BA0&BK0).
assert(LenLog:YoH en ev rec).
{ unfold YoH,Yj;rewrite(f_equal fst Same:memory en=memory pre);exact Log. }
assert(Cen:YaM en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yie pre en ev rec _(f_equal fst Same) (proj2(proj2 PreChain))))). }
assert(K:forall i,Yj en ev i=panSem.Word(Yaa(memory pre)ev i)).
{ intros i;unfold Yj;rewrite(f_equal fst Same:memory en=memory pre);exact(Ybp pre ev i). }
destruct(YhKU input ctxt s0 k lower en mid ev rec tail root stack _ _ D U P Here Clock(K 168)(K 176)BA0 BK0 Cen N Men Aen Fr Sep St LenLog(Ygdj false en mid ev rec(proj1 Men)Aen Fr Sep St LenLog Logic.I Gen)Rows)as(ch&cr&ActC&CurC&Fc&LowC&GapC&AA&AK).
refine(YhKW pre mid bs pl rows n bo arr tx log builder msg fence first ev ch cr Heap(proj1(proj1(proj2 Gpre))) (proj2(proj2 New))ActC CurC Fc LowC GapC AA AK _).
destruct Post as(e&c&S0).
exists e,c;exact(Yqw t mid e c(eq_sym(eq_trans(End value Ret)Out))S0).
Qed.
End Qbxx.
Module Qbxy.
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
Import QGo Q0x Qjp Qhe Qbet Qbn4 Qbk5 QhH QfM Qxl QDN QbNG Qyq QbVo QEP Qar QT Qan Qr8 QaJ Qbg QaD Qa6 Qai QJ Qac QN QdC QG Qaz Qae Qbf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhKY input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site
bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>Ynj s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call boot main sys ->reached main sys YA d ->reached YA d(Yi guestFn_start_child)en ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl d=Yl s ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->Ycb en bs tx msg fence first ca ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->reached root a site en ->globals en=globals a|+ (strlit "scratch_ptr",ValWord m) ->scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->creation_trace en ca z ->Yl t=Yl z ->storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->storage_layout boot t bs pl rows n bo arr tx log buf address msg fence first lo kb/\Step t.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Stored Old.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall ws item L,Ycf a ws bs ->YgC bs pl bo tx log msg fence L item ->Ybw a bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->YbG a ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\
YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first/\Ycf t ws bs).
{ intros ws item L Placed Gap Ra Ca.
pose proof Stored as(w&q&_&Work&_&_&_&C&_).
destruct(live_cache_unique a ws item w q(proj1 Ca)(proj1 C))as(-> & ->).
destruct(Yla a ws bs item(proj1 Ca)Placed)as(Base&Span).
pose proof(YbD _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(Yh0S input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock(Yjj boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Tables K Floor Order High After Work Base Span Gap _ _ Trace)as Result.
- pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YwG a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+constructor;[exact H|unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(YxV ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Outside;lia.
- destruct Result as(Rz&Cz&Band).
refine(conj(YcN z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End Rz)
(conj(YcK z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Cz)_)).
apply(Yhe a t ws bs item kb pl rows n bo arr tx log builder msg fence first Ca Placed).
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
End Qbxy.
Module Qbxz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QbbW QZc QU7 QbbE Q1z QbbY QIy Qbvv Qyq QbVo Qar QT QU Qkd Qb0 Qap QaD QaZ QQ Qab QJ Qac Qah Qby Qadl QaR QN Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhKZ(start x t:S)ev rec ca kb:let a:=(ev+n2w 112)%w in
mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya x(strlit "contract_address")ca ->Yw7 x(Yaa(memory x)ev 168)ca ->Live ev rec a x ->evaluate(YtS,x)=(None,t) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga)Write Layout.
destruct(Ykg x ev rec 112 Fr Gap(proj1(proj2 Wa))eq_refl)as(_&_&_&_&Cell).
unfold YtS in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")YnY p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as<-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[YnY extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look]. }
exact(Yjj start z(set_locals(locals x)z)bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl(YhH9 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a YnY p l sh _
M Fr Gap Cls Before After Lx Bf Ga Cell Enter Body I(ex_intro _ ca(conj Arg Safe))Layout)).
Qed.
Definition YhKa(start:S)kb(post last:S)ev rec ca o:Prop:=exists u w final,reached after_sender post YgO u/\Yl u=Yl post/\
evaluate(YtS,u)=(None,w) /\reached after_sender post YgaB w/\
Ya w(strlit "contract_address")ca/\Live ev rec(ev+n2w 112)%w w/\
storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb/\
record_words post w rec/\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,Y7 w bs tx msg fence first owns/\owns ca 24) /\
evaluate(YgaB,w)=(o,final) /\Yl last=Yl final.
Theorem YhKb(start:S)kb(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya post(strlit "contract_address")ca ->Yw7 post(Yaa(memory post)ev 168)ca ->Live ev rec(ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,Y7 post bs tx msg fence first owns/\owns ca 24) ->storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yga0 post last o ->YhKa start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Warm.
destruct(YgaF s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap St Before After Key Safe L Flow Own Warm)as(u&w&final&At&Eq&Call&Site&Kw&Lw&Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya in Kw;rewrite(YhL _ _ _ _ Call)in Kw;exact Kw).
assert(SafeU:Yw7 u(Yaa(memory u)ev 168)ca).
{ change(Yw7(Yl u)(Yaa(memory(Yl u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
exact(YhKZ start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call(Yjj start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)).
Qed.
End Loss.
End Qbxz.
Module Qby0.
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
Import QCV QbbZ QZc Qbxz QfM QbbE Qxl Q1z QbbY Qbbn Qbmu Qblo Qyq QEP Qar QT QU Qfa Qb0 Qan Qap QaD QQ Qa6 QSw Qab Qai QJ Qac Qaa QaR QN QG Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhKc(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YTd v/\Ya v(strlit "contract_address")ca/\
Live ev rec(ev+n2w 112)%w v/\
storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\
evaluate(YTd,v)=(o,final) /\Yl last=Yl final.
Theorem YhKd input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhKa s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->YhKc start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(u&w&fin&_&_&_&At&Key&L&LayoutX&_&High& (owns&R&Own) &Run&Exit).
destruct(YgaH w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Ygab input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(Yhg w en bs tx msg fence first owns eq_refl R)Own))Le Read)as((more&Rz&Oz) &Lz&Keep).
exists v,final;refine(conj(Yn _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yla w ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:Yre en z ws bs).
{ exact(Ygzy ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work(ex_intro _ owns(conj(Yhg w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhe w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(YcE s ev rec St)Q))).
- exists more;exact(conj(Yhg z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qby0.
Module Qby1.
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
Import Qbbp QMK QZc Qby0 QNP QbbG Q1z QbmH QNO Qyq Qar QY QU Qap Q0E QaD QQ Qhy Qab QJ Qac Qaa QaR QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhKe x z ev:YH ev ->gas_step x z ev ->refund_path x z.
Proof.
intros Fr(G&D&B&W).
refine(refund_memory x z(conj G(conj D(conj B _)))).
intros a A;apply W;intros i I;apply Yqj;[exact Fr|cbn in I;lia|lia].
Qed.
Definition YhKf(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YGc v/\Ya v(strlit "contract_address")ca/\
Live ev rec(ev+n2w 112)%w v/\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\
(exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\
evaluate(YGc,v)=(o,final) /\Yl last=Yl final.
Theorem YhKg start kb post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhKc s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
(exists v,Live ev rec(ev+n2w 112)%w v/\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\Yv3 ev rec v last/\refund_path v last) \/YhKf start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&Lv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(Ygar ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YQP post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:Yv3 ev rec v final).
{ refine(YgZ0 ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[YjD List.In]in*;tauto. }
split;[|exact(refund_trans v final last(YhKe v final ev Fr(conj G(conj D(conj B W))))(YBX final last Exit))].
exact(YwF ev rec v final last Back(YJO ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(Ygaf s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YQP post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(YYB start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhKe v u ev Fr Move)Lv)as StoredU.
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qby1.
Module Qby2.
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
Import QCV QbZc QfM Qxl Q1z QbbY Qbbu Qblt Qyq QEP Qar QT QU Qan Qap Qaj QaD QQ Qa6 QSw Qab Qai QJ QaV Qac Qah Qfc Qaa QaR QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Definition deploy_checks:=match Yi guestFn_account_deployable with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yi guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YhKh input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_account_deployable)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->C en ->evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->exists x last,reached(Yi guestFn_account_deployable)en deploy_checks x/\Ya x(strlit "addr")target/\
Held x/\C x/\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yl z=Yl last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YkT o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(Ygb3 input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys(Yn _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al(ex_intro _ owns(conj(Yhg en e bs tx msg fence first owns eq_refl R)Own))Le Get)as((more&Rm&Om) &Lm&High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(Yhg mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yla en ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof Live as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique en ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhe en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Le as((_&_& ((Ix&_) &_) &_) &_).
destruct(YUH e bs tx msg fence first target(ex_intro _ owns(conj(Yhg en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk&Bk).
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaO _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
pose proof(Ygxg input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.
End Qby2.
Module Qby3.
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
Import QCV Qbbp QMK QZc Qby1 Qby2 Qbbw QbbE Q1z QbbY Qyq QbVo Qar QY QT QU Qkd Qb0 Qan Qap QaD QQ Qa6 QSw Qab Qai QJ Qac Qaa QaR QN QG Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhKi(start:S)kb(post last:S)ev rec ca o:Prop:=exists x exit z v final,reached after_sender post deploy_checks x/\Ya x(strlit "addr")ca/\
Live ev rec(ev+n2w 112)%w x/\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj x ev i=Yj post ev i) /\
(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
Yl z=Yl exit/\reached after_sender post gc_t2 z/\
Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem YhKj input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhKf s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->YhKi start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(w&fin&At&Key&L&Stored&Rec&Fields& (owns&R&Own) &Run&Exit).
destruct(Ygb6 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YhKh input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(QbVo.Yjj start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored)
(ex_intro _ owns(conj(Yhg w en bs tx msg fence first owns eq_refl R)Own))Le Read)as(x&exit&SiteX&KeyX&Held&Lx&StoredX&Keep&Rest&Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YQP w x x ev rec Fr Gap Keep Self)as(Rx&Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(Yn _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End Qby3.
Module Qby4.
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
Import QCV Qbbp QMK QZc QbZc Qby3 Qbc3 Qbmw QfM QbbE Qxl Q1z QbbY Qbc7 Qblo Qyq QbcA QEP Qar QY QT QU Qkd Qb0 Qan Qap QaD QQ QSw Qab Qai QJ Qac Qah Qaa QaR QN QG Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhKk(start:S)kb(post last:S)ev rec ca o:Prop:=exists z v final,reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\
FLOOKUP(locals z)(strlit "deployable")=Some v/\
Live ev rec(ev+n2w 112)%w z/\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj z ev i=Yj post ev i) /\
(exists owns,Y7 z bs tx msg fence first owns/\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem YhKl input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->aligned 3 ca ->YhKi s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->YhKk start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al(x&exit&z&v&final&At&Key&L&Stored&Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End).
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yla x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q0&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q0(proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>Y7 u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u/\Hold u/\Yre x u ws bs/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(I&H&Band&Keep).
refine(conj(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yy HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I)
(conj(Yhg a b _ _ _ _ _ _ E H)(conj _ _))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl)))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(Ygbe _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm&Rm&Bm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YUH m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
pose proof(Yh09 ws m y ca r bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q))))).
destruct(Move y a Ea Oy)as(La&Ra&Ba&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)as(Held&Hb&Lb).
pose proof(Yh08 ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q)))))). }
destruct(Move exit z Ez Result)as(Lz&Rz&Bz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YQP x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- pose proof Lz as((_& ((R1&C1) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhe x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End Qby4.
Module Qby5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbcb QCV Qbch Qbmq Qbcg QHs QbwH Qbdj Qbca QfM Qxl QbW5 Q1z QRi QbcD QbfJ Qee QIy Q37 QbmH QNO QbXz QbY0 QTS QSP Qbvv Qyq QbVo QEP Qar QY QT Qag Qkh Qav Qd2 Qb0 Qan QaJ Qap QbK Qaj QaD Qgv QbEM Qcd QYH Qbn QpP QdE Qk3 QQ Qa6 Qfb Qab Qai Qao QJ Qac Qah Qaa Qkc QN QG Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhKm input ctxt s0 k sys d lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d(Yi(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->Yl h=Yl s ->evaluate(QbcD.creation_cut early second,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yex ev rec watch ->YeF ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->Live ev rec watch pre/\record_words s pre rec/\
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
pose proof(Yn _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(Yn _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Out:Ygci s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(Ygcm s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor YgdB YgdD).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start d YA M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yal _ _ Cs YA d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yal _ _ Cp YA d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb5;rewrite A,B;exact Scratch.
}
pose proof(YhHd s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ylw s x ev msg).
assert(Shift:forall x z,Ypa x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(YYB start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((YkD s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y8 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(Ygbm s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h early second Mh _ Pair h r pre(reached_root _ _)_ Run Flow).
2:{
split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(Yjj start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((YkD s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y8 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x/\YN q f args).
{ destruct early;[exact(YgQ YLK _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(Ygfs s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YgjT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz&W&_).
apply Join;[exact Lz|exact(Yqt s x z rec Rx W)|].
destruct Lx0 as(ws&item&items&Work&PW&Placed&Loc&Cx&_).
destruct(Yla x ws bs item(proj1 Cx)Placed)as(Low&End).
pose proof Layout as(w&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof I0 as((_& ((_&CC) &_) &_) &_).
pose proof Lz as((_& ((Rz&Cz) &_) &_) &_).
destruct(live_cache_unique x ws item w q(proj1 Cx)(proj1(CC w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj Loc(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(Yhe x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work)as Band.
intros q0 Low0 High0;apply Band;lia. }
subst f.
{ destruct(YgQ Yjk _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YhH8 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yqt s x z rec Rx(Y3Y start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
Qed.
End Loss.
End Qby5.
Module Qby6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QHs Qby5 QbbE Q1z QRi Q8Y QIy QbY7 Q8O QbXz QTS Qyq Qbcq Qbd5 Qar QY QT Qd2 Qb0 Qes Qan QaJ Qap QbV QbK QaD Qgv Qbn Qk3 Qa6 QbO Qai QJ Qac QN QG Qae Qau Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhKn input ctxt s0 k sys d lower h pre second r ev rec kb tail root stack l hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d(Yi(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->Yl h=Yl s ->evaluate(creation_prefix second,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->YaM s ev rec tail ->Yo s hp ->w2n hp<=scratchStart ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YeA bs tx msg fence first s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\YAI s pre ev rec/\
YeA bs tx msg fence first pre/\
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow Before After Buf Arena Fr Gap St
Nest Xs Chain Hp Hi LayoutTick Init Seed Old.
pose proof(proj1 Old ev(proj1 Chain))as Target.
destruct Init as(a0&b0&Linked).
pose proof(ex_intro _ a0(ex_intro _ b0 Linked):YjS s bs pl rows n bo arr tx log builder msg fence first ev)as Init.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->Yex ev rec' watch ->YeF ev rec' watch ->cellP s ev rec' watch(memory s watch) ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre/\
QIy.record_words s pre rec' /\storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros rec' watch Gap' Cls Hand Cell.
exact(YhKm s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow
Before After Buf Arena Fr Gap' (proj1 Cell)Cls Hand Cell LayoutTick Init Seed Target). }
destruct(Ykg s ev rec 112 Fr Gap(proj1 Xs)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre&Keep&LayoutPre).
pose proof LivePre as(((Pres&Stack&_&Slot) & (Data&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_).
assert(Ok:YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
pose proof(Y8H s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj s msg i).
{ intros i[<-|I];[exact Msg|].
refine(YVI s pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
refine(conj LivePre(conj Keep(conj Up(conj _ LayoutPre)))).
refine(Y8q s pre ev rec tail root stack bs tx msg fence first
Chain Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y2e _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
Qed.
End Setup.
End Qby6.
Module Qby7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjN BBCopy QoU QbT2 QgR QfP QT Qkd Qes QaJ Qba QbV QbK QcM QQ QaK QbO Qbk Qai Qcw QJ Qac QeN Qaa QN QG Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
End Qby7.
Module Qby8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qij Q0x Qxl QbMY Qyq QbVo Qar QT Qag QU QbEY Qe5 QaJ Qf1 QaD QaU QbEV QQ Qbk QaE Qcr Qce QJ Qac Qah QoF Qil QN Qat Qad.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhKo(start s u:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,u) ->
(forall h t r,reached YA s(Yi(YaA op))h ->Yl h=Yl s ->evaluate(Yi(YaA op),h)=(r,t) ->Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl t)) ->Q u.
Proof.
intros Q M Before After K Fetch Call Step.
destruct(YaL YI YA s)as(j&W).
pose proof(YiN _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaZ s(n2w op))=Yh)by exact(proj1 M).
destruct(Yha s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached YA s(Yi(YaA op))h/\
Yl h=Yl s/\evaluate(Yi(YaA op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yfa1 _ s _ z op rv C Cen Hop DL Run)|exact(YfZi _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(Yjj start t(set_locals(locals s)z)bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached YA s(Yi(YaA op))h/\
Yl h=Yl s/\evaluate(Yi(YaA op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yfa2 _ s _ z op exn C Cen Hop DL Run)|exact(YfZj _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout&Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YQ _(YaZ s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yjj start t entry bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin Layout)as(ws&item&items&Work&PW&Placed&Loc&Cache&Sep&Rows).
destruct(Yh7 t entry ev rec(f_equal(@Yy _)Fin)St)as(Ev&Cur&Empty&_).
destruct(YtI entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
apply(Yjj start last u bs pl rows n bo arr tx log buf address msg fence first lo kb Before After End).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Sep _)))))).
+apply(Yhe entry last ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Words;change(w2n Yz)with scratchStart in Max;lia.
+refine(YxV ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first entry last _ _ D B _ Cache).
*intros key J0;apply Keys;apply in_or_app;now left.
*exact(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
*intros q Bound;apply Words;lia.
+apply(Yfx9 bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items Before After entry last(Yi guestFn_frame_exception)_ Rows Exec).
*intros key In;apply Keys;apply in_or_app;now left.
*intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar key allow _((Yi guestFn_frame_exception),entry)(proj1 Mz)_ _ _ Exec);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
*intros q Bound;apply Words;lia.
Qed.
End Qby8.
Module Qby9.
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
Import QCV QoU QbbS QHs Q0m Qby5 Qby6 Qby7 Qb83 Qby8 Q6P QbbE QgR Q1z QRi QbcD Qbfb Q8Y QIy Qyq QbVo Qbcq QTl Qar QT Qkd Qb0 Qan QaJ QbD Qap QaF Qf1 Qwo QaD QaU QoT QYH Qk3 QaN QQ QaK Qbk Qab Qai Qcr Qce QJ Qac Qah Qaa QN QG Qaz Qa5 Qee Q5T QbO QbV QbT3 QbmE.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhKp(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
Yi(YaA op)=creation_body second ->reached YA s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YcB bs tx msg fence first s ev ->YoH s ev rec ->
(exists tail root stack,YaM s ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->caller_path Yjk(YCd second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbF ls rt ->reached(creation_body second)h YbF en ->Y1c u en mid y r ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YAI s pre ev rec ->YeA bs tx msg fence first pre ->Q pre ->evaluate(YbF,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgkR en mid ev bs tx msg fence first o ->Q y/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl y).
Theorem YhKq op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->YhKp start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old
Layout Good SP Next.
pose proof Old as(Target0&Marks&_).
destruct(Ygyi start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YhKo start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yi(YaA op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):YjS s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Yj4 bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
pose proof(YhKn s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
destruct(YPv h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_&St&_) &_) &_) &_&_&_&Y).
split;[exact Y|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(Yz0 _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yl pre=Yl en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Ynu bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybh en)by(unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbF,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl y=Yl mid))as(o&Body&Flow&Throw).
{ destruct(YgZn en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
split;[exact(Yjj start pre y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Y LP)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(Yh7 pre y ev rec(f_equal(@Yy _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(Ykg s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa5.Yds in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhKm s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E)
(YOQ _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _).
change(w2n hp<=scratchStart)in Hi.
exact(YgkS en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qby9.
Module QbyA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeQ Qby4 Qbbp QMK QZc Qby1 QB9 Q1z Qee QbmH Qyq Qar QY QT QU Qap QaD QQ Qab QJ Qac Qaa QaR QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhKr(start:S)kb(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yi guestFn_increment_nonce)en/\
Ya en(strlit "addr")addr/\Ycv bs tx msg fence first en addr/\
Live ev rec(ev+n2w 112)%w en/\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb/\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj en ev i=Yj post ev i) /\
(exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\
evaluate(Yi guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin/\Ya after(strlit "contract_address")ca/\
Ya after(strlit "sender_address")addr/\
reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.
Theorem YhKs start kb(x z last:S)ls rt val addr ev rec ca o:code x=Yh ->QJ.entry_call x(strlit "get_account")sender_args(Yi guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhKk s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->YhKr start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&v&final&At&CA&Val&L&Stored&Rec&Fields& (owns&R&Own) &Run&End).
pose proof(Ygha x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(Yghd u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(Ygaf s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(YQP p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(Yn _ _ _ _ _ _ At To)as Here.
pose proof(YYB start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhKe p en ev Fr G)Stored)as Storage.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(Yn _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ylu bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj Storage(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own))
(conj Body(conj Out(conj _(conj _(conj(Yn _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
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
Import Qjh QCV QbdC QbbV Qhe QfM QbbE Qxl QHV Q1z QbbY Qbfh Qee Qblt Qblo Qyq QEP Qar QT QU Qkd Qb0 Qan Qap Qaj QaD QgB QQ Qa6 Qhy Qai QJ QaV Qac Qaa Qm3 QN QG Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhKt input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached QG.entry_call start main sys ->reached main sys YbF en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yl pre=Yl en ->Live ev rec a pre ->YIF en x ev ->reached YbF en(Yi guestFn_get_account)g ->Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post.
pose proof(proj1(Ygkg s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls z val target
D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_& ((Rz&Cz) &_) &_) &_).
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YIF pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YIF;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YgeX s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yla pre ws bs item(proj1 Cx)Placed)as(Low&End).
pose proof Layout as(w&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique pre ws item w q(proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(Yhe pre post ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
assert(High:w2n bs<=scratchStart).
{ destruct(proj1(proj1 Ix))as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Hi;lia. }
enough(Band:Yre g z ws bs).
{ intros q0 Low0 High0;change(memory z q0=memory pre q0).
rewrite(Band q0 ltac:(lia)High0).
apply(proj2(proj2(proj2 Frame)));intros i I;apply Yqj;[exact Fr|cbn in I;lia|lia]. }
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yd6 g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YoS g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Yf5 g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgxZ input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Addr Low End(proj1(proj1 Ix))).
+assert(Key:Ycb g bs tx msg fence first target).
{ refine(Yca en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yi0 en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Yqj;[exact Fr|cbn in I;lia|lia]. }
destruct(Ylf g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Ygxg input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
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
Import Qjp Qhe QbkL Qbk5 QhH QfM Qxl Q1z Qee QbNG Qyq Q0f Qty QEP Qar QT QCZ QU Qr8 QaJ Qap QCC QaD QQ Qa6 QJ Qaa QN QG Qaz.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhKu input ctxt s0 k d kb ev rec(u t:S)v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(Yi guestFn_modify_state_commit)u ->mapped start ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycv bs tx msg fence first u addr ->Live ev rec(ev+n2w 112)%w u ->evaluate(Yi guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Ynj s t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run.
destruct LiveU as(((_&Stack&_) & ((Rows&Cache) &_) & ((Ix&_) &Fields&Links) &_) &_).
destruct Layout as(ws&item&L&Work&PW&Placed&LL&Cx&Sep&Seed).
destruct Stored as(w&q&items&_&_&Pu&_&Cu&_).
destruct(live_cache_unique u ws item w q(proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(Y4d u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)as((RM&Index&Floor&All) &J).
pose proof At as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(Ylm input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
assert(Kind:YoB tx addr \/Ycb u bs tx msg fence first addr).
{ destruct Key as[[Older|Upper]|Made];[left;left;lia|left;right;exact Upper|now right]. }
destruct(YgzT u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Kind Run)as(_&_&_&_&_&_&Band).
assert(Step:forall w q labels,Ycf s w bs ->QbNG.YgC bs pl bo tx log msg fence labels q ->Qr8.Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels ->YbG s w q kb bs pl rows n bo arr tx log builder msg fence first ->Qr8.Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels/\
YbG t w q kb bs pl rows n bo arr tx log builder msg fence first).
{ intros w q labels Pl Gap0 Rs Cs.
destruct(Yla s w bs q(proj1 Cs)Pl)as(Low&Top).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u t v addr labels w q kb
M0(Yn _ _ _ _ _ _ Site Path)Low Top Gap0 Order High After(conj RM(conj Index(conj Floor All)))K(Rows labels Rs)(Cache w q kb Cs)Arg Key Run). }
split;[|intros w q labels Pl G;exact(Step w q labels Pl(proj1 G))].
destruct(Step ws item L Placed Sep Seed Cx)as(Rt&Ct).
exists ws,item,L;refine(conj Work(conj PW(conj _(conj LL(conj Ct(conj Sep Rt)))))).
apply(Yhe u t ws bs item kb pl rows n bo arr tx log builder msg fence first Cu Pu).
destruct(Yla s ws bs item(proj1 Cx)Placed)as(Low&Top).
intros a L1 H1;apply Band;lia.
Qed.
End Loss.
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
Import Qjh QkL QCV Qhe QCd QSa Qbbt QfM QbbE QbeT Qxl QHV Q1z QbbY Qee Qb6 Qbbu Qblt Qbfg Qblo Qyq QEP Qar QT QU Qb0 Qan Qap Qaj QaD QgB QQ Qa6 QSw Qai QJ QaV Qac Qah Qaa QaR QN QkC QG Qae Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhKv input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=Yi guestFn_increment_nonce in
reached QG.entry_call start main sys ->reached main sys nonce x ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->mapped x ->Ya x(strlit "addr")addr ->Ycv bs tx msg fence first x addr ->Live ev rec a x ->(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->exists u last v,reached nonce x(Yi guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\
Ycv bs tx msg fence first u addr/\Live ev rec a u/\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\(exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(Yi guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns&R&Own)Run.
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Read:forall g z val,reached nonce x(Yi guestFn_get_account)g ->Yl g=Yl x ->Ya g(strlit "addr")addr ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->Live ev rec a z/\YeT g z bs tx msg fence first/\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yy _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(Yca x g bs tx msg fence first addr(Ya4 x g _ _ _ _ _ E)Mode)as Key.
destruct(Ygb3 input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_&Lz&High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg&St&_) & (_&aa&ak&Linked) & (Ix&Fields&_) &_) &_).
destruct(Ylf g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk&Bk).
destruct(YeX g ev rec St)as(sp&Sp&Low&Cap).
destruct(Ygkf input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_&_&_&_&Preserve&_).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:Yd6 g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoS g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(YgTf input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaO _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Reads).
destruct(Yf5 g bs tx addr Reads KeyArg)as(Kp&Kb).
exact(Y6T input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(Yghh x t rv addr M Arg _ Run)as Case.
2:destruct Case
as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&Key&Out&Edit&End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid&Preserve&High).
destruct(Ygb2 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(Yhg x g bs tx msg fence first owns E R))as(more&Rz&Ext).
assert(KeyU:Ycv bs tx msg fence first u addr).
{ apply(YgW z u _ _ _ _ _ addr Keep).
apply(Ylu bs tx msg fence first g z addr Preserve).
exact(YgW x g _ _ _ _ _ addr(Ya4 x g _ _ _ _ _ E)Mode). }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yla x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
pose proof Finish as((_& ((R1&C1) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhe x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yo in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia)ltac:(lia)).
rewrite<-(f_equal memory E:memory g=memory x).
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yy _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_&_& (Ix&_) &_) &_).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaO _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
enough(Band:Yre g z ws bs)by exact(Band q0 ltac:(lia)High0).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yd6 g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(YoS g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(Yf5 g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgxZ input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Get(N.le_trans _ _ _ Time T)Work Floor addr Kp Kb Addr Low Top(proj1(proj1 Ix))).
+pose proof(Yca x g bs tx msg fence first addr(Ya4 x g _ _ _ _ _ E)Mode)as Held.
destruct(Ylf g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Ygxg input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))))).
destruct(YeX s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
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
Import QIx QFa QZc QbyA Qbk5 Qbk6 QCd QB9 QbyC QbyD QOZ Q1z Qbfi Qee Qb6 Qyq QbVo Qar QY QT QU Qb0 Qan QaJ QZ Qap QaD QQ Qa6 Qab Qai QJ Qac Qah Qaa QaR QN QkC QdC QG Qaz.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhKw(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\
(exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\
Ybv after bs pl rows n bo arr tx log builder msg fence first/\
Yaz after ev rec/\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Ynj s after bs pl rows n bo arr tx log buf address msg fence first lo kb/\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
Ym7 u after bs tx msg fence first/\
Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\
Ycv bs tx msg fence first after addr/\
reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.
Theorem YhKx input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped start ->w2n(YE bs)+64<=w2n log ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YhKr s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->exists hit,YhKw start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Stored&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yn _ _ _ _ _ _ Body Site)as Path.
destruct(YhKv s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys(Yn _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run)as(u&t&v&At&A&KeyU&Lu&StoredU& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(YhKu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT&Step).
destruct(Ygki s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)Order Before After Layout
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yy _)E:Yy after=Yy t)as Data.
pose proof(YeO u t after bs tx msg fence first Keep(Ya4 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yel t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yep t after ev rec Data St)|].
split;[exact(Yjj start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(Y7P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QOZ.Yln(Yl t)(Yl after));rewrite E;repeat split;intros;reflexivity. }
split.
*destruct(YeX s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(Ygw t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgW u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End QbyE.
Module QbyF.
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
Import QbeV Qbms Qby4 QbcF Qbcl Q0m Qby9 Qbcn Qhe Qby0 Qby1 Qbei QbyA Qbmt QbyB Qbcp Qbxz Qby3 Qbk5 Q5T QB9 QbyE Qbfh Qee QbmH Qyq Qar QY QT QU Qav Qh5 Qb0 Qsq Qan QaJ QZ QbD Qap QbV QaF Qf1 QaD QaU QbEM Qcd Qbn QQ Qa6 QbO Qbk Qab Qai Qcr QJ Qac Qaa QN QdC QG Qaz Qi1.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhKy(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,Yi(YaA op)=creation_body second ->reached YA s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->YgiD y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaz after ev rec ->Ybv after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Ycb after bs tx msg fence first ca ->YoH after ev rec ->Yj after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,YaM after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Q after ->Ynj s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->Q y/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl y).
Theorem YhKz op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->YhKy start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhKp start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold YhKp.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit).
set(en:=set_locals ls(dec_clock u))in*.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YhKt s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
destruct(Ygkg s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(Ygzw _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund&Steps)|Warm].
- assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygzx u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St&Back).
split;[exact(YYB start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Fresh)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(Ygbs h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Yc3 prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start _ YA M Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h Yc9 Yc8 YG).
{ unfold Yb5;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YgdR h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgdV h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(YhKd s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow(YhKb s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm))as Alive.
destruct(YhKg s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v&Lv&Sv&Rec&Handles&Reject&Path)|Deploy].
{ assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygzx u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St&Back).
split;[exact(YYB start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Sv)|].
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
pose proof(YhKj s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy)as Checks.
pose proof(YhKl s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks)as Collision.
pose proof(YhKs s bs pl rows n bo arr tx log buf address msg fence first lo start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YhKx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site(Yn _ _ _ _ _ _ LocalHit(Yn _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce)as(hit&entry&after&stop&sender&LiveU&Band&Slots&Held&Tables&St&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(Yghj after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(Ygzv after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygzx u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy&Back).
split;[exact(YYB start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Stored)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgVp prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(YgiF _ _ _ _ _ _ _ Out Body(eq_trans Exit Final))
(Yn _ _ _ _ _ _ At0(Yn _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YSs _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(YgdX _ _ _(proj1 Me)_ _ Caller).
*unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(YpA s after ev rec _ _(proj2(proj2 Chain)) (proj1(YpS _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End QbyF.
Module QbyG.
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
Import Qhe Qbea QbfC Qbxy Qbn1 QbyF QO1 Qbet QblJ Qbk5 QCd Q5T Qee Qyq QbVo Qar QY Qgw QT QU Qb0 Qan QaJ QZ QbD Qap Qbg QbV QFy QaD QQ Qa6 QbO Qab Qai QAn QJ QaV Qah Qaa Qm3 QN QkC QdC QG Qaz Qbf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhL0(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached YA s YfK z/\evaluate(YfK,z)=(Some(panSem.Return v),last) /\
mapped z/\YH ev/\w2n rec+104<=w2n ev/\
w2n m+176<=w2n sp/\w2n sp<=w2n rec/\
Ybh z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\
YiZ z(strlit "csnap"::YfI) /\Ya z(strlit "child_mark")sp/\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca/\
Yj z m 16=panSem.Word sender/\Yj z m 32=panSem.Word ca/\
Ybv z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ycv bs tx msg fence first z sender/\Ycb z bs tx msg fence first ca/\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec/\Yaz a ev rec/\Yaz z ev rec/\
YoH a ev rec/\Yj a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,YaM a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Ynj s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start last bs pl rows n bo arr tx log buf address msg fence first lo kb.
Theorem YhL1 op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->YhL0 start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhKy start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold YhKy.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
pose proof(Yn _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Entry At))as Ma.
destruct(Yh0P a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YgiO a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(Ygii en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YgwK input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhKY input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
destruct(YeX a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Ygj1 a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
destruct(Yghz en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(Yjj start z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Sz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(Yep z y ev rec(f_equal(@Yy _)E)Ready))))). }
split;[|intros;destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];congruence].
refine(Yjj start last y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_trans Back Exit)_).
rewrite Done in Eval.
pose proof(Yn _ _ _ _ _ _ Reach(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfI ->Ya en key val ->Ya z key val).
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
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgW a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yi0 a en bs tx msg fence first owns R(YbD _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End QbyG.
Module QRd.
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
Import QFa Qbmz Qbn0 QOy QbyG Qbf2 QOz Qbf1 Qbk5 Qbk6 QCd QfM Q6P Qxl QxN Qbfl Qee Qb6 Qblo Qyq Qbmh QEP Qar QY QT Qag Qan QaJ QZ QbD Qbg QaD QQ QiZ Qai Qcr QJ QaV Qac Qaa QN QG Qae Qbf Qau.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Y5h:forallb(fun k=>forallb(Qag.entry_ok k Yd3Y)(functions guestAst) &&Qag.keeps_key k Yd3Y(Yi guestFn_frame_open))YqC=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst Yh.
Theorem YhL2 input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycl s ->YhL0 boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaO _ _ _ _ Dispatch))as Time.
unfold YhL0.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Ygir YA s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YXH input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YU3 op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YU2 op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Ym7 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya4 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgW z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key YqC ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)Y5h key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yar _ _ Cl(Yi guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:Ynj s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(YgzX s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al(conj(N.le_refl _)Lim) (eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
pose proof(Yh0O z bs pl rows n bo arr tx log s buf address lo kb msg fence first sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(Last:Ynj s last bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Y7P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final last _ Final).
refine(conj(f_equal snd End)(conj _(conj _ _))).
- rewrite Dl,Df,(YbD _ _ _ _ At);exact(YbD _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst End:memory last=memory final). }
destruct(Y7i s bs pl rows n bo arr tx log buf address msg fence first lo boot parent kb Layout Good E0)as(w&q&list0&P0&G0&F0&C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid&CacheMid).
destruct Stored as(ws&item&L&Work&PW&Placed&Loc&Prefix&_).
destruct(live_cache_unique z ws item w q(proj1 Prefix) (proj1(proj2(Prior w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;refine(conj Work(conj PW(conj _(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
apply(Yhe z last ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
destruct(Yla z ws bs item(proj1 Prefix)Placed)as(Bot&Top).
assert(Name:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite Keys by(cbn[YqC List.In];auto 8).
destruct Prefix as((_&_&_&_&_&N0&_) &_);exact N0. }
assert(Band0:Yre z entry ws bs).
{ intros q I Jq;apply Lower.
pose proof(proj1 Tbl)as(hp1&old1&fresh1&warm1&_&_&Lim1&BT&TF&FM&MF&FH&_).
change(w2n hp1<=scratchStart)in Lim1;lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log builder msg fence first ws sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)Bot Top Work(proj1 Work)Name Band0 Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as(_&Band).
intros q I Jq;rewrite(f_equal fst End:memory last=memory final);apply Band;lia.
Qed.
End QRd.
Module QbyH.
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam Qac Qaf Qcf Qah QF0 Qawv Qzp QjF Qbp QY QPP QUe Q8D QbGG.
 
Theorem YhL3 {F}(s t:state 64 F)ret:mapped s ->Y8 s ->evaluate(Yi guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->exists key hp,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals t)Yef=Some(ValWord key) /\Yo t hp/\
w2n hp=w2n key+128.
Proof.
intros M A Run;destruct YeL3 as(Checked&Good).
destruct(YeL0 _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u&last&Path&At&_&Tail).
destruct(YjU _ _ _ _ _ Path _ _ Tail)as(z&Same&Exit);rewrite Run in Same;injection Same as<-.
destruct(YfJ _ _ _ _ _ Path)as(c&Prefix&SameGlobals).
destruct(YafX Yy6 YIE _[]Good s c None M A(fun k I=>False_rect _ I)Prefix Logic.I)as(key&fp&sp& (H&_) &Base&Limit&_&_&_&Al&_).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YaD(Yls Yef 32)_ u last ret eq_refl Tail)as(b&Key&Rest).
destruct(Ysx u b Yef 32 key C H Limit eq_refl Key)as(Grow&High&_&G).
set(next:=Yab key(n2w 32))in*.
destruct(YaD(Yls(strlit "pre_hdr_buf")96)_ b last ret eq_refl Rest)as(y&Header&End).
assert(P:Yo b next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Ysx b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' &High' &_&G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
exists key,(Yab next(n2w 96));refine(conj Base(conj Al(conj _(conj _ _))));[| |].
- change(FLOOKUP(globals(Yl t))Yef=Some(ValWord key));rewrite Exit;change(FLOOKUP(globals y)Yef=Some(ValWord key));rewrite G',G,!FLOOKUP_UPDATE;reflexivity.
- change(Yo(Yl t)(Yab next(n2w 96)));rewrite Exit;change(Yo y(Yab next(n2w 96)));unfold Yo;rewrite G',!FLOOKUP_UPDATE;reflexivity.
- apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
change(w2n key<=2952790016)in Limit.
pose proof(YcPm key 4 Al ltac:(change(dimword 64)with 18446744073709551616;lia))as First.
change(w2n next=w2n key+32)in First.
assert(Next:w2n next mod 8=0)by(rewrite First,N.add_mod by lia;rewrite Al;reflexivity).
pose proof(YcPm next 12 Next ltac:(change(dimword 64)with 18446744073709551616;lia))as Second.
change(w2n(Yab next(n2w 96))=w2n next+96)in Second;lia.
Qed.
Lemma YhL4 {F}(s t:state 64 F):mapped s ->Y8 s ->evaluate(YQK,s)=(None,t) ->exists key hp,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals t)Yef=Some(ValWord key) /\Yo t hp/\w2n hp=w2n key+128.
Proof.
intros M A Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&z&Args&Look&Ev&_& ->).
assert(Fn:FLOOKUP Yh(strlit "evm_init")=Some([],(Yi guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YhL3(set_locals ls(dec_clock s))z v M A Ev)as(key&hp&B&Al&K&P&Range);exists key,hp;refine(conj B(conj Al(conj K(conj P _))));lia.
Qed.
End QbyH.
Module QbyI.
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
Import QbH Qmd QvU QT Qag Qav QUe Qax QaT Qaj QcG Qa7 Qaww Qbi Qbj QaZ Qcd QcU QQ Qab Qaf Qao QJ QfC QaS QbE QbC Qaa Q8D Qjg QN QG Qj1 QeL Qda Qae Qam Qay Qau Qanm.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qb85 QbGG QbyH.
Definition YhL5 {F}(x u:state 64 F)p:=reached YEj x p u/\
exists key hdr hp,FLOOKUP(globals x)Yef=Some(ValWord key) /\
FLOOKUP(globals x)header_key=Some(ValWord hdr) /\Yo x hp/\
w2n hdr+96<=w2n hp/\w2n hp=w2n key+128.
Lemma YhL6 {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YQE Y1E a&&arena_check Yy6 a)xs=true ->mapped e ->Y8 e ->YQE p=true ->reached(YPS xs)e p u ->let x:=YSp e(List.app xs[YQK])in reached(YPS xs)e YEj x/\YhL5 x u p.
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(Yf20 YQK YEj e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
destruct(YhL4 e t M A Run)as(kb&hp&_&_&B&Ptr&Eq).
destruct(Yfec e t M A Run)as(hdr&top&W&H&Bound).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
unfold YSp;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
split;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run)]|].
split;[exact R|exists kb,hdr,hp;split;[exact B|split;[exact W|split;[exact Ptr|lia]]]].
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(Yf20 a(YPS rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YQ _ _ _ _ Run M)(Yv9 Yy6 YIE _ Good e mid None M A Run Logic.I)Mark R)as(Seen&End).
unfold YSp;cbn[List.app List.fold_left];rewrite Run;split;[|exact End].
eapply Yn;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run)]|exact Seen].
Qed.
Theorem YhL7 {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YQE p=true ->reached QG.entry_call start p u ->reached QG.entry_call start YEj(Y5I start) /\YhL5(Y5I start)u p.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq Yf3(YPS Y7M))en p u)in Tail.
destruct(Yf20 Yf3 _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(YhL6 Y7M mid u p ltac:(vm_compute;reflexivity)(YQ _ _ _ _ Mem M)(Yx1 en mid M Base Mem)Mark Rest)as(Seen&End).
unfold Y5I,YSp;fold en;cbn[List.fold_left];rewrite Mem;split;[|exact End].
eapply Yn;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact(seq_right_run _ _ _ _ Mem)]|exact Seen].
Qed.
End QbyI.
Module QbyJ.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb85 Qqj Qmd QT Qag QbFV Qax Qan Qco QbL Qi3 QbFX QQ Qfl QfE Qrh Qa0 Qaf Qao QJ QaS Qkc QN Qj1 Qq6 Qfy Qae.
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
Import QbH Qmd QvU QT Qag Qav QUe Qax QaT Qaj QcG Qa7 Qaww Qbi Qbj QaZ Qcd QcU QQ Qab Qaf Qao QJ QfC QaS QbE QbC Qaa Q8D Qjg QN QG Qj1 QeL Qda Qae Qam Qay Qau Qanm.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Definition YhL8(p:prog 64):=match p with|Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "fork_init")
|_=>false end.
Example fork_prefix_marks:forallb(YaG YhL8 Y1E)(functions guestAst)=true/\
forallb(YaG YhL8 writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YhL9 {F} p q(e u:state 64 F)target:YhL8(Seq p q)=false ->code e=Yh ->excludes_site YhL8 Y1E p=true ->YhL8 target=true ->reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros Skip C Check Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 fork_prefix_marks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Local Definition before_ripe:=fst(split_sequence 6 YEk).
Local Definition from_ripe:=snd(split_sequence 6 YEk).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "ripemd160_init")|_=>false end.
Local Example late_checks:forallb(YaG YhL8 YPJ)(functions guestAst)=true/\
init_spine YhL8 YPJ 6 YEk=true/\
init_spine YhL8 YPJ 2 from_ripe=true/\
forallb(YaG ripe_mark writer_family)(functions guestAst)=true/\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)YWI=true/\
excludes_site Yl1 Ymb after_blake=true/\
YjY[]after_blake=true/\Yhm after_blake=true/\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 Ypg)) &&
(snd gc<=?w2n YG))YWI=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Theorem YhLA {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
(forall key span,In(key,span)YWI ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->YhL8 p=true ->reached Ypg s p u ->exists hp,Yo u hp/\YG4 u(w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed&First&Next&Ripe&Keeps&NoInit&Marks&Pure&Old).
change(reached(Yi guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(YhL9 Yf3 _ s u p eq_refl(proj1 M)eq_refl Mark Path)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M)as Ma.
destruct(YhL9 Ymr _ a u p eq_refl(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YhL9 YmX _ b u p eq_refl(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwo s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(YQ _ _ _ _ Sponge Mb))as Cc.
destruct(Ybcz _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d&Before&T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(YcRV 6 YEk c d Before)as ToD.
pose proof(YP _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem&Early&Mk&Wr).
assert(Heap:YaJ(w2n YG)(globals d)).
{ refine(Ynf YEk c(w2n YG)Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(YaU _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex. }
destruct Heap as(hd&Ptr&Low&High).
assert(Members:forall key span,In(key,span)YWI ->In(key,span)statT).
{ unfold YWI,statT;cbn[In];tauto. }
assert(Initial:YG4 d(w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K&Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 Ypg),s)=(None,d))by
exact(join_none _ _ _ _ _ Mem(join_none _ _ _ _ _ Sha(join_none _ _ _ _ _ Sponge Before))).
rewrite(Yar _ _(YGJ _ _(Members _ _ I)) (fst(split_sequence 9 Ypg),s) (proj1 M)K _ _ Run)in G;cbn[snd]in G;rewrite(Zero _ _ I)in G.
injection G as<-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(Ybcz _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e&Both&Tail).
change(evaluate(Seq YfcN(Seq YfcO panLang.Skip),d)=(None,e))in Both.
destruct(Ya3 _ _ _ _ Both)as(mid&R&Rest).
destruct(Ya3 _ _ _ _ Rest)as(last&B&Stop).
rewrite evaluate_eqn in Stop;injection Stop as<-.
destruct(YfcS d mid last hd CodeD Ptr High Initial R B)as(he&Pe& (_&Max) &Rooms).
pose proof(YP from_ripe d CodeD _ _(YcRV 2 from_ripe d last Both))as Ce.
assert(End:YaJ(w2n he)(globals u)).
{ refine(Ynf after_blake last(w2n he)Ce _ YhL8(proj2 fork_prefix_marks)Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(YaU _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp&Q&Le&_);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(Yal _ _(YGJ _ _(Members _ _ I))after_blake last p u Ce(proj1(forallb_forall _ _)Keeps(key,span)I)Tail))in G.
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
Import Qij QbmM QkK QT Qag QpI QbFV Qav Qaj QbGG Qa7 Qbj QjC QoJ QaZ Qcd QbFX QcU QQ Qab Qaf Qxk QJ QfC QbE QbC QN QG Qq6 Qda Qae Qam Qay Qanm.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YhLB input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YEj u ->exists hp,Yo u hp/\YG4 u(w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in*.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)YWI ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold YWI in I;unfold statT;cbn[List.In]in*;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(Ybed key(n2w 0)guestAst _ _ false(fun Bad=>False_rect _(Bool.diff_false_true Bad))D(proj1(proj1(andb_true_iff _ _)Check))). }
destruct(YhLA entry u YEj M Base Zero eq_refl Tail)as(q&Hq&Room).
exists q;auto.
Qed.
End QbyJ.
Module QbyK.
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
Import Qij QbmM QbmN QT Qag QpI QbFV Qav Qaj QbGG Qa7 Qbj QjC QoJ QaZ Qcd QbFX QcU QQ Qab Qaf Qxk QJ QfC QbE QbC QN QG Qq6 Qda Qae Qam Qay Qanm QdK QbxP QbxQ QbxM QbxR QaVD QaVh QkK Qbi.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Example input_globals:root_keeps Ygs=true/\root_keeps YnP=true/\
keeps_key Yhy(sallow Yhy)Ygs=true/\keeps_key Yhy(sallow Yhy)YnP=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QbyI QbyJ QB0 QhQ Qaww Q8D QUe.
Local Example stat_after_key:root_keeps YEj=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhLC input ctxt s0 k st pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo st ->YLV start pl ->YhA start pl ->exists digits hdr,FLOOKUP(globals st)(strlit "u256_ws")=Some(ValWord digits) /\w2n digits+640<=w2n pl/\
FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n pl/\YG4 st(w2n pl).
Proof.
intros D start Site Key Dig.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae guestAst _ s0 D)as Base.
destruct(Ya2 _ _ _ _ Site)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Path:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(Ycjv HostMemory _ start _ st _ M Path Tail eq_refl)as(d&c&At&Run&Suffix).
destruct(YcmF start d Ygs M Base(YGW _ _ D)eq_refl At)as(dg&Hdg&GD&_).
destruct(YhL7 start d Ygs M Base eq_refl At)as(Reach&Visit&kb&hdr&hp&K&GH&Ptr&Limit&Size).
destruct(YhLB input ctxt s0 k _ D Reach)as(base3&H3&Rooms).
unfold Yo in Ptr,H3;rewrite Ptr in H3;injection H3 as<-.
pose proof(Key kb K)as Bound.
pose proof(Dig dg Hdg)as DigitBound.
pose proof(YP _ _(proj1 M)_ _ Reach)as C0.
destruct input_globals as(G1&G2&D1&D2).
pose proof(YP _ _(proj1 M)_ _ At)as CodeD.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)CodeD)as Cc.
assert(Keep:forall key span,List.In(key,span)statT ->FLOOKUP(globals st)key=FLOOKUP(globals(Y5I start))key).
{ intros key span Member.
unfold root_keeps in G1,G2;rewrite forallb_forall in G1,G2.
rewrite(proj2(Yal _ _(YGJ _ _ Member)_ _ _ _ Cc(G2 _ Member)Suffix)).
rewrite(Yar _ _(YGJ _ _ Member)(Ygs,d)CodeD(G1 _ Member)_ _ Run).
pose proof stat_after_key as G3;unfold root_keeps in G3;rewrite forallb_forall in G3.
exact(proj2(Yal _ _(YGJ _ _ Member)_ _ _ _ C0(G3 _ Member)Visit)). }
exists dg,hdr;refine(conj _(conj DigitBound(conj _(conj _ _)))).
- rewrite(proj2(Yal _ _ YeQv _ _ _ _ Cc D2 Suffix)).
rewrite(Yar _ _ YeQv(Ygs,d)CodeD D1 _ _ Run);exact GD.
- rewrite(Keep header_key 96 ltac:(right;right;left;reflexivity));exact GH.
- lia.
- intros key span value I G.
rewrite(Keep key span ltac:(unfold statT;cbn[List.In]in I|-*;tauto))in G.
pose proof(Rooms key span value I G);lia.
Qed.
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
Import Qey Qij QbmO QbFe QbFu QbB6 QT QbFh Qag QpI Qci QbFV Qan Qap Qbt QaT QaF QbGG QaP QbGJ QJo QbFa Qbi QoJ QaU QbFo QbFn QbGF QbFx QbG8 QbFM QbFU QbFQ QgC QY2 Q8o QgI QIR QdG QiF QbFi Qaf Qao Qts QJ QbG1 QIK QJJ Qaa QN QbFb QG Qq6 Qae QbX QrB QbxM QbxS.
Open Scope N_scope.
Local Opaque evaluate.
 
Import QbyK QB0 QhQ.
Theorem YhLD input ctxt s0 k s head child bs hp a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue s ->reached prologue s Yhh head ->YF head child ->YH child ->w2n YG<=w2n bs ->YLV start bs ->YhA start bs ->Yo head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->evaluate(Yhh,head)=(r,t) ->Yaf r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Front Key Digits Ptr High Above Bound Run Flow.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbFa.quiet_after_init as(_&_&_&_&K).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Init).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Qey.prologue_requires_initialization Site)as(q&st&Q&InitAt&Path).
pose proof(Yc4 Yd4 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YhLC input ctxt s0 k st bs D InitAt Key Digits)as(ws&hdr&Dig&Fit&Header&Limit&Rooms).
pose proof(YP _ _ C _ _ InitAt)as Cs.
pose proof(Yn _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YG4 head(w2n a)).
{ refine(YfcI _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(YP _ _ C _ _ Root)as Code.
refine(YfGF head t r(YiE a(memory head a))Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(Yfc0 head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qci.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qci.bodyof name=QgC.bodyof name)by(unfold Qci.bodyof,QgC.bodyof;reflexivity).
rewrite Alias in Enter|- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,reached(QgC.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail)z ->exists hp',Yo z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(YeQq handler z name(w2n hp)y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YG4 handler(w2n a))by exact HeadRooms.
assert(Caller:reached QG.entry_call start p head)by exact(Yn _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:YL5 p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeQo input ctxt s0 k p head D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:QgC.bodyof(strlit "pre_sha256")=Yi guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfc5 head actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yhh)head).
{ exact(Yn _ _ _ _ _ _ Site Reach). }
destruct(YeTo input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(YfcJ head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YD8 head h x pad)by exact RG.
assert(B:QgC.bodyof(strlit "pre_ripemd160")=Yi guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfcG head actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Ye0(QgC.bodyof b2R)handler a).
{ refine(Yfcr head actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof b2R,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfcy name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yal _ _ YeQv _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,reached(QgC.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yo z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0085.QbGJ.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YfdB YfdF kzg_in head actual als art child a(proj1 kzg_check)YfdG M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfdZ head name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Yfdl head actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeQs input ctxt s0 k p head D Caller Mark)as(_&Layout).
exact(Yfdx head actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YfeF head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfH4 input ctxt s0 k p head D Caller Mark sub z).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p head)
(call_child p head _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yal _ _(YGJ _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(Yfea head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold YkL;lia. }
assert(Full:Ye0(QgC.bodyof name)handler a).
{ refine(Yfcw head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End QbyL.
Module QbyM.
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
Import QaA QcI QbkM Qxl Qyq QEP Qar Qsq QaD QkZ Qmj Qd6 QmQ Qbh QN Qaq Qae Qad Qb8p Qwc QY QZ QbP QmA Qea Qvv QQ QaI.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import ListNotations.
 
Lemma YhLE {F}(head x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped x ->Yo x hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
(forall a,(w2n bs<=w2n a \/w2n YG<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory x a) ->Yj t pl 48=Yj x pl 48 ->Yj t pl 56=Yj x pl 56 ->Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem P48 P56(p&old&fresh&warm&Lay) (Pair& (Warm&Fields) &Early).
pose proof(Yc3 x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(LK:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[left;exact(YIi x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(Ytc x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(Yf4M x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia)After _ LK).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros[];apply Keys;cbn;tauto.
+intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+split.
*apply(Yrv x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(YhK x t tx Fields);intros spec I;pose proof(YCz spec I).
unfold Yj;apply LK;right;left;unfold YB;rewrite Yq by lia;lia.
+intros a Hit;rewrite<-(Early a Hit).
destruct Hit as[Hit|(_&Bound&LowWord&_)];[|apply Mem;lia].
destruct Hit as[<-|[<-|[<-|[<-|[]]]]];[exact P48|exact P56| |];apply Mem;rewrite Yq by lia;lia.
Qed.
End QbyM.
Module QbyN.
Import Qcz QdD Qb87 Qan.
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
Import QaA QcI QbkM Qxl Qyq QEP Qar Qsq QaD QkZ Qmj Qd6 QmQ Qbh QN Qaq Qae Qad Qb8p Qwc QY QZ QbP QmA Qea Qvv QQ QaI.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import ListNotations.
Lemma YhLF {F}(head x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped x ->Yo x hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory x a) ->
(forall a,Yf2A head bs pl bo a ->memory t a=memory x a) ->Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem Protect(p&old&fresh&warm&Lay) (Pair& (Warm&Fields) &Early).
pose proof(Yc3 x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(LK:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[exact(YIi x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(Ytc x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(Yf4M x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia)After _ LK).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros[];apply Keys;cbn;tauto.
+intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+split.
*apply(Yrv x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(YhK x t tx Fields);intros spec I;pose proof(YCz spec I).
unfold Yj;apply LK;right;left;unfold YB;rewrite Yq by lia;lia.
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
Import QkL QCV QfM QbW5 Q1z Qb6 Qbc6 Qyq Qbc5 QEP Qar Qan QaD QlU Qai Qce QJ QaV Qaa QkC QG QbyM Qwc QdX Qaj Qbcu Q5T Qbd7 QY QT Qag Qa2 Qb0 QNa Qcx QcZ QZ QbD Qap QbV QaF QV7 QtM QkZ QQ QbO Qgp Qo1 Qab Qac Qah QiW Qkl QN Qks QQ1 Qau QbmF QbP QeE.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") ||bool_decide(key=strlit "ts")then YeZA else Yhr.
Local Example stable_keys:forallb(fun key=>forallb(Qag.entry_ok key(allowed key))(functions guestAst) &&keeps_key key(allowed key) (Yi guestFn_ws_storage_root_of))stable=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhLG(s t:S)r:mapped s ->evaluate((Yi guestFn_ws_storage_root_of),s)=(r,t) ->forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Run key I.
pose proof(proj1(forallb_forall _ _)stable_keys key I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yar _ _ Closed((Yi guestFn_ws_storage_root_of),s)(proj1 M)Checked _ _ Run).
Qed.
Import SourceSemantics Parameters.
Theorem YhLH head cell dir floor packet limit input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_ws_storage_root_of)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->C en ->evaluate(Yi guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->let Cat:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Cat en ->Cat z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout(((Regions&Cell) & ((Rows&Cache) &Links) &Tables&Target) &Buf&Ga)Run Cat PL O BA LowFloor FB SP NibOrder OriginHead Cen.
pose proof(proj1(proj1(proj1 Tables)))as RM.
destruct Layout as(ws&item&items&Work&_&Placed&_&Original&_).
pose proof(Yla o ws bs item(proj1 Original)Placed)as(_&Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front&_&_&nib&Nib&Below).
pose proof(eq_trans(Ykk input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(YaO _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(YeX en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof RM as(hp&_&_&_&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(YgbV input ctxt s0 k en z lower pl hp nib sp rec ret D(Yn _ _ _ _ _ _ Sys Visit)U P ltac:(lia)H Al ltac:(lia)SP Now(NibOrder nib Nib)Run Low Cap Sp)as(stop&Out).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
destruct Out as[_ Ptr Align Span _ Dom Byte Mem _].
refine(YhLF head en z hp stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
M H Ptr Align Span Dom Byte(YhLG en z _ M Run)Before ltac:(lia)LowFloor O BA FB _ _ RM Cen).
- intros;apply Mem;lia.
- intros x[Early|(Small&BoundX&FrontX&_&Nx)].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Mem;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+destruct(YgbV input ctxt s0 k en z lower x hp nib sp rec ret D(Yn _ _ _ _ _ _ Sys Visit)U P ltac:(lia)H Al ltac:(lia)FrontX Now(Nx nib(eq_trans OriginHead Nib))Run Low Cap Sp)as(next&OutX).
destruct OutX as[_ _ _ _ _ _ _ Keep _];apply Keep;lia.
Qed.
End QbyN.
Module QbyO.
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
Import Qey Qij QbmO QbFe QbFu QbB6 QT QbFh Qag QpI Qci QbFV Qan Qap Qbt QaT QaF QbGG QaP QbGJ QJo QbFa Qbi QoJ QaU QbFo QbFn QbGF QbFx QbG8 QbFM QbFU QbFQ QgC QY2 Q8o QgI QIR QdG QiF QbFi Qaf Qao Qts QJ QbG1 QIK QJJ Qaa QN QbFb QG Qq6 Qae QbX QrB QbxM QbxS.
Open Scope N_scope.
Local Opaque evaluate.
 
Theorem YhLI input ctxt s0 k s head child bs hp a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue s ->reached prologue s Yhh head ->YF head child ->YH child ->w2n YG<=w2n bs ->Y1z start bs ->Yo head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->evaluate(Yhh,head)=(r,t) ->Yaf r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Front Name Ptr High Above Bound Run Flow.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbFa.quiet_after_init as(_&_&_&_&K).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Init).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Qey.prologue_requires_initialization Site)as(q&st&Q&InitAt&Path).
pose proof(Yc4 Yd4 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YhJo input ctxt s0 k st bs D InitAt Name)as(ws&hdr&Dig&Fit&Header&Limit&Rooms).
pose proof(YP _ _ C _ _ InitAt)as Cs.
pose proof(Yn _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YG4 head(w2n a)).
{ refine(YfcI _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(YP _ _ C _ _ Root)as Code.
refine(YfGF head t r(YiE a(memory head a))Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(Yfc0 head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qci.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qci.bodyof name=QgC.bodyof name)by(unfold Qci.bodyof,QgC.bodyof;reflexivity).
rewrite Alias in Enter|- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,reached(QgC.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail)z ->exists hp',Yo z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(YeQq handler z name(w2n hp)y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YG4 handler(w2n a))by exact HeadRooms.
assert(Caller:reached QG.entry_call start p head)by exact(Yn _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:YL5 p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeQo input ctxt s0 k p head D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:QgC.bodyof(strlit "pre_sha256")=Yi guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfc5 head actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yhh)head).
{ exact(Yn _ _ _ _ _ _ Site Reach). }
destruct(YeTo input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(YfcJ head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YD8 head h x pad)by exact RG.
assert(B:QgC.bodyof(strlit "pre_ripemd160")=Yi guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfcG head actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Ye0(QgC.bodyof b2R)handler a).
{ refine(Yfcr head actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof b2R,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfcy name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yal _ _ YeQv _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,reached(QgC.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yo z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0085.QbGJ.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YfdB YfdF kzg_in head actual als art child a(proj1 kzg_check)YfdG M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfdZ head name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Yfdl head actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeQs input ctxt s0 k p head D Caller Mark)as(_&Layout).
exact(Yfdx head actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YfeF head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfH4 input ctxt s0 k p head D Caller Mark sub z).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p head)
(call_child p head _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yal _ _(YGJ _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(Yfea head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold YkL;lia. }
assert(Full:Ye0(QgC.bodyof name)handler a).
{ refine(Yfcw head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End QbyO.
Module QbyP.
Import QbyL Qb86 Qb87 QbyN.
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
Import QFa QbW0 QPy QeH QY QT Qag Qvc Qa7 Qm5 QQ QJ Qah QoD Qm3 QN QdC Qks Qae QaW Qab Qaj Qar QbeD QbeE Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbg QaF QI1 QbWX QbWZ QjA Qa2 Qxn Qzg Qbo QZ QbeF Qe0 Qw2 Q5J Qj8 QYG QkT QjW Qaf QcR QdT Qfb Qci Qbu QbeI QbeJ QRP QgI Qcs Qco Qav QfX Qc9 QvJ Qad QbmU QxN QbeK Qbmh Qbk5 Qyq QcI QfM QaD QOK Qan QbyM Qwc QbyO QbxM QbP QeE QNa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") ||bool_decide(key=strlit "ts")then YeZA else Yhr.
Local Example stable_keys:forallb(fun key=>forallb(Qag.entry_ok key(allowed key))(functions guestAst) &&keeps_key key(allowed key)Yhh)stable=true.
Proof. vm_compute;reflexivity. Qed.
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Lemma YhLJ head cell dir floor packet limit input ctxt s0 k(p:S)child sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->
(exists q,reached(Yi guestFn_process_unchecked_system_transaction)sys q head) ->reached QG.entry_call start prologue p ->YF p child ->YH child ->sourceBase<=w2n bs ->w2n YG<=w2n pl ->Y1z start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
forall site args,YN site(strlit "run_precompile")args ->YcF prologue p(fun u=>Ready u/\G u)site(strlit "run_precompile")args.
Proof.
intros D start Sys(q&HeadPath)Root Ev Fr BaseBs Front Input PL Before After Low O BA FB G site args Here x b ls rt r y At(Init&Old)Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yhh)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
destruct(YYn x y(strlit "run_precompile")args Yhh ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(Range:Ygg en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yae _ _ _ D)as Base.
assert(Pure:Yhm Yhh=true)by(vm_compute;reflexivity).
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)
(Yhh,en)Hit Pure _ _ Run(YZt r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))as Mx.
assert(Keep:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Above Below;exact(YhLI input ctxt s0 k p en child pl hp a r y D Root Visit A Fr Front Input Ptr Lim Above Below Run Flow). }
split.
- exact(YghK pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr BaseBs site args Here x Yhh ls rt r y At Init Enter Run Flow).
- refine(YhLF head x y hp stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
Mx Ptr End Align Span Dom Byte _ Before ltac:(lia)Low O BA FB _ _(proj1(proj1 Init))Old).
+intros key I0.
pose proof(proj1(forallb_forall _ _)stable_keys key I0)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yar _ _ Closed(Yhh,en)C Checked _ _ Run).
+intros;apply Keep;lia.
+intros a[Early|(Small&Bound&SP&Work&_)].
*destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*destruct(proj1(Yf28 input ctxt s0 k sys q head a D Sys HeadPath)Work)as(Dig&Key).
exact(YhLD input ctxt s0 k p en child a hp a r y D Root Visit A Fr SP Key Dig Ptr Lim(N.le_refl _)ltac:(lia)Run Flow).
Qed.
End Prologue.
End QbyP.
Module QbyQ.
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
Import QFa QI1 QbeG Qblo Qar QT Qag Qe5 Qd2 Qf5 Qcc QZ QbD Qap QaF QbG QaU QQ QdG QJ Qac QN QdC QbAF QlO QxC Qgx Qad Qij Q0x QbMY Qbk5 Qbk6 QoF QaD Qah Qwc Qqz QbP.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(head:S) (bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Step:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Lemma YhLK(x y:S):Yl y=Yl x ->Step x ->Step y.
Proof. exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y). Qed.
Lemma YhLL(s t:S)ev rec ret:mapped s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yi guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yaf r ->Step z) ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YTE _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yar _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yar _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before/\Step before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
split;[change(mapped(Yl before));rewrite S0;exact(YQ _ _ _ _ B Men)|].
exact(YhLK z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yhz handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhR z(strlit "evm_empty")).
refine(Ytt _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YtI st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys&Words).
destruct(YKU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
split;[change(mapped(Yl before));rewrite Res;exact(YQ _ _ _ _ Hand Mst)|].
apply(YhLK u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop st u
Mst D Byte Keys _ _(YhLK z st Hst(Keep en z _ Site Entry B eq_refl))).
+set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar(Yag true)allow _(Yi guestFn_frame_exception,st)(proj1 Mst)_ _ _ Hand);vm_compute;reflexivity.
+intros q Bound;apply Words;lia. }
destruct Pre as(R&Mb&Prev).
apply(YhLK last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YJV _ _ _ _ R Tail)as(G&W).
refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop before last Mb D Byte _ _ _ Prev).
- intros;now rewrite G.
- now rewrite G.
- intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Prologue.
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
Import alignment.
Import SourceSemantics Parameters.
Import QFa QbW0 QPy QeH Qvc Qa7 Qm5 Qah QoD QdC Qks QaW Qaj QbeD QbeE Qb6 QaU Qai QdG Qac Qao Qaa Qbg QI1 QjA Qxn Qzg Qbo Qbmh QOK QkZ Qij QcI Qbk5 QbkT QbXS QbWX QbkU QbkV QbkS QbSD Q6P Qbgy Qyq Qar QY QT Qag Qa2 Qap QfQ QaF QaD Qd6 QQ Qab QJ Qm3 QN Qaq QG Qae QZ Qwc Qb8L QbWZ QbP QmA Qea Qvv.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log buf:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Lemma YhLM head cell dir low packet stop input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)x ->YH child ->YF x child ->scratchStart<=w2n floor ->YgX x child floor ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop x ->Ready x ->evaluate(Yi guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Before After PL BO(Pair& (Warm&Fields) &Early)Init Run.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Lay).
pose proof Lay as(Ptr&Al&Lim&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgOd x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Old:forall a,w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Low.
refine(YZl input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
}
assert(Bs:FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by exact(YbI _ _(Ybx(strlit "bs")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by exact(YbI _ _(Ybx(strlit "ts")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
assert(Low:forall a,w2n a+8<=w2n fence ->memory y a=memory x a)by(intros;apply Old;lia).
assert(LK:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory y a=memory x a).
{ intros a I;apply Old;exact(Ytc x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a I). }
split.
- refine(Yf2x x y bs pl rows n bo arr tx log buf cell dir msg fence first low _ hp top old fresh warm
Mx Pair Lay Stop Align Span Bs Ts _ _ Dom Byte Low LK).
+exact(YbI _ _(Ybx(strlit "bal_accounts")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
+intros[].
*exact(YbI _ _(Ybx(strlit "bal_idx_stor")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
*exact(YbI _ _(Ybx(strlit "bal_idx_accts")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- pose proof(w2n_lt hp);split.
+split.
*apply(Yrv x y msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(YhK x y tx Fields);intros spec I;pose proof(YCz spec I).
unfold Yj;apply LK;right;left;unfold YB;rewrite Yq by lia;lia.
+intros a Hit;rewrite<-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
Qed.
End Prologue.
End QbyR.
Module QbyS.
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
Import QFa QbmW QI1 QbeH Qblo Qar Qe0 QT Qag Qci QcR QjA Qap QjW QaF Qaj QaU QQ Qab QdT Qj8 Qw2 QdG Q5J Qaf Qao QJ Qbu Qah QYG Qaa QN QdC QG QkT QxN QbeF Qbk5 Qbk6 QaD Qbxm QbyR Qwc Qqz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(head:S)(buf cell dir:word 64)(low:N)(packet stop:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop).
Local Abbreviation Q:=(YhKF head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop).
Local Abbreviation Both:=(fun x:S=>Ready x/\G x).
Local Abbreviation Inv:=(fun x:S=>Ready x/\Q x).
Lemma YhLN(x y:S):Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Inv x ->Inv y.
Proof.
intros E D B(Init&Old);split.
- exact(YghG pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- refine(YhKH head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop x y _ Old).
exact(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun p=>fst p a)E)))).
Qed.
Lemma YhLO input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->scratchStart<=w2n floor ->YgX p child floor ->
(forall w,w2n floor<w2n w ->YwM p w) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Both p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Both t) ->
(forall site args,YN site(strlit "run_precompile")args ->YcF prologue p Both site(strlit "run_precompile")args) ->Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Before After PL BO Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof YghF as Check.
pose proof(YhKG head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop)as Seed.
pose proof(YhKI head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop)as HereQ.
assert(Pass:forall x,mapped x ->Both x ->Inv x)by(intros x Mx(T&H);exact(conj T(Seed x Mx H))).
assert(Back:forall x,Inv x ->Both x)by(intros x(T&H);exact(conj T(HereQ x H))).
apply Back.
refine(Yux prologue p Inv YhLN YGw _ Mp _ Check p r z(reached_root _ _)(Pass p Mp Init)Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y3D f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;apply Pass;[exact(YQ _ _ _ _ Body(path_mapped _ _ _ _ Mp At))|exact(Move site x args b ls rt At Here Enter v y Body Good)].
- intros x b ls rt v y At Prev Enter Body Good;apply Pass;[exact(YQ _ _ _ _ Body(path_mapped _ _ _ _ Mp At))|].
exact(Precompile site args Here x b ls rt v y At(Back x Prev)Enter Body Good).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:YgX x child floor).
{ apply(YtJ p x child floor Fr Fresh).
intros w Later.
refine(YW7 input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YP _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcD x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yi guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(YO0 pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl(proj1 Prev))as TablesX.
apply Pass;[exact(YQ _ _ _ _ Body(path_mapped _ _ _ _ Mp At))|].
split.
+exact(YghC pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
+exact(YhLM pre bs pl rows n bo arr tx log buf msg fence first head cell dir low packet stop input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F Before After PL BO(HereQ _(proj2(YhLN x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev)))TablesX Body).
Qed.
End Prologue.
End QbyS.
Module QbyT.
Import Qcz QdD.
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
Import QFa Qhe QPh Qbk5 Qbk6 QCd Qbmm Qbmj QI1 Qbmi Qee Qb6 Qyq Qbmk Qar QY QT Qc7 Qci QcR QjA Qan QZ Qap QaF Qaj QaD QbG QQ QbS Qab Qai QAZ Qaf QJ Qac Qaa QN QdC QG Qbxe QbyP QbyQ QbyS Qwc Qqz QbxM QdX Q6P.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ynj origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhLP head cell dir floor packet stop parent sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_frame_start)entry ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->Yd8(w2n cr)(globals entry) ->YgX entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->Ycv bs tx msg fence first entry sender ->Ycb entry bs tx msg fence first recipient ->YF origin parent ->YfB origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->(exists q,reached(Yi guestFn_process_unchecked_system_transaction)sys q head) ->Y1z start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Parent Packet L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB Gentry.
pose proof(Yn _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YhLL head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YO0 pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yca entry p _ _ _ _ _ _(Ya4 entry p _ _ _ _ _ E)C)as Key.
pose proof(Ygiw input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgW entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E Gentry)as Gp.
pose proof(YhK2 head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys(Yn _ _ _ _ _ _ Main Pro)Layout Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgW entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A) (or_intror Key)Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as KeepCatalog.
refine(proj2(YhLO pre bs pl rows n bo arr tx log head buf cell dir floor packet stop msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _ Before After FP FB(conj Seed Gp)Body Flow Cut _(YhLJ pre bs pl rows n bo arr tx log buf msg fence first head cell dir floor packet stop input ctxt s0 k p child sys D Sys HeadPath Visit Act Fr Low Front Input PL Before After ltac:(lia)ltac:(lia)BA FB))).
- change(YgX(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbN _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yi guestFn_move_ether)by(rewrite(Qci.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(Yn _ _ _ _ _ _ At Seen)as Read.
refine(Yfvi input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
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
End QbyT.
Module QbyU.
Import Qcz QdD.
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
Import QFa Qbmz Qbn0 QOy QbyG Qbf2 QOz Qbf1 Qbk6 QfM Q6P Qxl QxN Qbfl Qb6 Qblo Qbmh QEP Qag QiZ Qcr Qac Qae Qau Qhe Qbea QbfC Qbxy Qbn1 QbyF QO1 Qbet QblJ Qbk5 QCd Q5T Qee Qyq QbVo Qar QY Qgw QT QU Qb0 Qan QaJ QZ QbD Qap Qbg QbV QFy QaD QQ Qa6 QbO Qab Qai QAn QJ QaV Qah Qaa Qm3 QN QkC QdC QG Qaz Qbf Qaj QRd Qwc QbxM QbyT QdX QoF QbP.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhLQ(head:S)cell dir floor packet stop(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached YA s YfK z/\evaluate(YfK,z)=(Some(panSem.Return v),last) /\
mapped z/\YH ev/\w2n rec+104<=w2n ev/\
w2n m+176<=w2n sp/\w2n sp<=w2n rec/\
Ybh z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\
YiZ z(strlit "csnap"::YfI) /\Ya z(strlit "child_mark")sp/\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca/\
Yj z m 16=panSem.Word sender/\Yj z m 32=panSem.Word ca/\
Ybv z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ycv bs tx msg fence first z sender/\Ycb z bs tx msg fence first ca/\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec/\Yaz a ev rec/\Yaz z ev rec/\
YoH a ev rec/\Yj a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,YaM a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Ynj s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last.
Local Opaque evaluate guestAst Yh.
Theorem YhLR head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycl s ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc boot pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC boot))YaH ->(exists q,reached(Yi guestFn_process_unchecked_system_transaction)sys q head) ->Y1z boot pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhLQ head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_)L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaO _ _ _ _ Dispatch))as Time.
unfold YhLQ.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior)Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Ygir YA s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YXH input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YU3 op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YU2 op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Ym7 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya4 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgW z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key YqC ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)QRd.Y5h key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yar _ _ Cl(Yi guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:Ynj s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(YgzX s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al(conj(N.le_refl _)Lim) (eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
assert(Ge0:Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry).
{ refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z entry Mz(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))_ _ _ Gz).
- intros key I0;rewrite G,<-Ge.
refine(Yar key Yd3Y _(Yi guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- rewrite G,<-Ge.
refine(Yar(Yag true)Yd3Y _(Yi guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);vm_compute;reflexivity.
- intros;apply Lower;lia. }
pose proof(YhLP z bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop parent sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke E0 Good L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB Ge0)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(Mf:mapped final)by exact(YQ _ _ _ _ Call(path_mapped _ _ _ _(path_mapped _ boot _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D))Site)At)).
refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final last Mf _ _ _ _ _ Final).
- rewrite Dl,Df,(YbD _ _ _ _ At);exact(YbD _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal snd End:globals last=globals final).
- now rewrite(f_equal snd End:globals last=globals final).
- intros;now rewrite(f_equal fst End:memory last=memory final).
Qed.
End QbyU.
Module QbyV.
Import Qcz QdD.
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
Import QGo Qjp Qhe QXT QblB QbkL QbkM QbeT QCu Qb6 QDN QbNG Qar QT QU Qan Qr8 QaJ Qaj Qvc QCC QaD QQ QbS Qa6 Qai QJ QaV Qb8 Qac Qah Qaa QN QdC QG Qaz Qab Qwc Qqz QbyM Qbqq Qbqs QSa QdX QZ QY Qae QbqY Qbqn QbqR Qd6 Qbo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yi guestFn_increment_nonce).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Theorem YhLS head cell dir floor packet stop input ctxt initial k sys d(s t:S)ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot main sys ->reached main sys YA d ->reached YA d nonce s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Ycb s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Yba boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->YgC bs pl bo tx log msg fence L item ->Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc boot pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC boot))YaH ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YqX s t bs tx msg.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call L0 PL Out BA FL Nib OriginHead SP FB Gs.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Yn _ _ _ _ _ _ Dispatch Path)as Sub.
pose proof(Yn _ _ _ _ _ _ Sys Sub)as Site.
pose proof(YaO _ _ _ _ Sub)as Bound.
change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(nonce,s))))in Bound.
rewrite Call in Bound;cbn[snd]in Bound.
assert(Read:forall g z val,reached nonce s(Yi guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Yb8 s z bs tx msg fence first/\Rows z/\Cache z).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Ya4 s g bs tx msg fence first E)as Pass.
pose proof(Yca s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Root.
destruct(YZd input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P Tg Arg K Floor Get ltac:(lia))as(New&Keep&Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|]].
exact(Ygw6 input ctxt initial k sys g z val lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Sub At)U P Clock Floor Before After Work Arg(proj1(proj2 Tg))K(YcN s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)
(YcK s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cs)Get). }
unshelve epose proof(Yghg s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Own&Rz&Cz).
pose proof(Yse z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:Yb8 s u bs tx msg fence first)by(intros X H;exact(proj1(Yxy z u bs tx msg fence first hp top Frame X(Own X H)))).
destruct(fresh_layout z u hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
Fresh Floor(proj1 Work)Before After Rz Cz)as(Ru&Cu).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Sd.
destruct(Ylm input ctxt initial k d _ u D Sd(Yn _ _ _ _ _ _ Path At))as(base&BG&K).
pose proof(proj1 New)as(_&_&_&_&_&_&_&_&_&_&_&_&B&_).
rewrite B in BG;injection BG as<-.
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(Yh6t input ctxt initial k head cell dir floor packet stop sys g z val lower bs pl rows n bo arr tx log buf address msg fence first lo L ca
D Sys(Yn _ _ _ _ _ _ Sub Visit)U P Get ltac:(pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Call Get);lia)Floor Before After(Yel s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)Arg(or_intror(Yca s g _ _ _ _ _ _(Ya4 s g bs tx msg fence first E)Key))
(YcN s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s g E Gs))as Gz.
assert(Gu:Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u).
{ destruct Fresh as[Ptr EndU Al Growth Keys Dom Byte Old _].
pose proof Live as(h&_&_&_&H&_&_&BT&TF&FM&MT&FH&_).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
refine(YhLE head z u hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(YQ _ _ _ _ Get(path_mapped _ _ _ _ M Visit))Ptr EndU Al Growth Dom Byte _ Before ltac:(lia)ltac:(lia)ltac:(lia)BA FB _ _ _ Live Gz).
- intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros;apply Old;lia.
- unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(ReadZ:YqX s z bs tx msg).
{ refine(YzP s g z bs tx msg(YyV s g bs tx msg E)_).
intros Reads.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Call Get).
exact(proj2(Yh6o g input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D(Yn _ _ _ _ _ _ Site Visit)U P(proj1 Tg)Arg(or_intror(Yca s g _ _ _ _ _ _(Ya4 s g bs tx msg fence first E)Key))Floor Get ltac:(lia) (conj Reads(fun _ _=>eq_refl)))). }
assert(ReadU:YqX z u bs tx msg).
{ destruct Frame as[Ptr Hp _ Span0 _ _ Dom Byte Old].
destruct Live as(h&old&fresh&warm&Lay).
pose proof(proj1 Lay)as H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
refine(Yh6U z u bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Hp(proj1 Span0)Dom Byte _).
intros q InQ;apply Old;exact(Ytc z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q InQ). }
enough(C:Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last/\YqX u last bs tx msg).
{ split.
- exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last t End(proj1 C)).
- exact(YzP s z t bs tx msg ReadZ(YzP z u t bs tx msg ReadU(YzP u last t bs tx msg(proj2 C)(YyV last t bs tx msg End)))). }
refine(Yh6w input ctxt initial k head u last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ca v
D M0(Yn _ _ _ _ _ _ Site At)Gu _ PL Before After Out BA FL Order(or_intror(Yca s u _ _ _ _ _ _ Pass Key))A Body).
destruct Ru as(prior& (rn&State) &Fl);subst lo;exists prior;split;[exists rn,L;exact State|exact Fl].
Qed.
End QbyV.
Module QbyW.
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
Import Qeb QaA QaB QlS QcI QGo Qjp Qhe QbkJ Qb8m Qb8q Qb6 QDN QXe QY QT Qag QU QsD Qsq Qr8 QaD QQ Qac Qah Qb8E QN Qaq QdC Qas QnQ Qne QaQ Qae Qbq QaW Qay Qad Qwc Qqz QbMe QbMa QbMb Qar Qcp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation body:=(Yi guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdZ 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem YhLT {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr ret:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->Ybv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya s(strlit "addr")addr ->Ycb s bs tx msg fence first addr ->G s ->evaluate(body,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G Map Ready Addr Safe Gs Run.
rewrite created_mark_shape in Run.
destruct(YaD created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Ypj in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybn s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yo s hp)in Ptr.
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yx stored=Yx row)by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yx stored))in Stored;change(Yj s tx 56=Word(Yx row))in Cell;congruence).
rewrite Val in Slot.
destruct(Ylk s mid 56 "addr" tx(Yx row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=Word(Yx row))by(change(Yj(Yl en)tx 56=Word(Yx row));rewrite Entry;exact Cell).
pose proof(YgVr s bs tx msg fence first addr created_row hp row Safe Member eq_refl Cell Ptr(proj1 Live))as Query.
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin(empty_locals mid)Exit).
refine(YfxU head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(Yx row)addr(n2w 1)value
Me(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Gs)_ _ T K V Body).
- right;exists created_row;split;[exact Member|split;[do 3 right;now left|exact Ce]].
- exists hp,row;exact(conj Pe(conj eq_refl(conj(Yib s en hp row Entry Live)(or_intror Query)))).
Qed.
End QbyW.
Module QbyX.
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
Import Qeb QaA QaB QlS QcI QGo Qjp Qhe QbkJ Qb8m Qb8q Qb6 QDN QXe QY QT Qag QU QsD Qsq Qr8 QaD QQ Qac Qah Qb8E QN Qaq QdC Qas QnQ Qne QaQ Qae Qbq QaW Qay Qad Qwc Qqz QbMe QbMa QbMb Qar Qcp QbqO Qbqf Qbqr QaI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation body:=(Yi guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdZ 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Lemma YhLU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:mapped s ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->YqX s t bs tx msg.
Proof.
intros Map Ready Final Addr Run.
refine(Yh6u s t bs pl rows n bo arr tx log builder msg fence first(proj1 Ready)Final _(proj1(evaluate_invariants _ _ _ _ Run))).
rewrite created_mark_shape in Run.
destruct(YaD created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Ypj in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybn s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yo s hp)in Ptr.
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yx stored=Yx row)by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yx stored))in Stored;change(Yj s tx 56=Word(Yx row))in Cell;congruence).
rewrite Val in Slot.
destruct(Ylk s mid 56 "addr" tx(Yx row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=Word(Yx row))by(change(Yj(Yl en)tx 56=Word(Yx row));rewrite Entry;exact Cell).
refine(Yh68 s en _ bs tx msg(Yh6A s en bs tx msg Entry)_).
refine(Yh68 en fin _ bs tx msg _(Yh6A fin(empty_locals mid)bs tx msg Exit)).
refine(Yh6c en fin bs pl rows n bo arr tx log builder msg fence first created_row _ value
_ Member ltac:(discriminate)ltac:(discriminate)Ce Me T _).
- exact(proj1(Yel s en _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yy Entry)(f_equal memaddrs Entry)(f_equal be Entry)Ready)).
- left;exists addr,(n2w 1);auto.
Qed.
End QbyX.
Module QbyY.
Import Qcz QdD.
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
Import QGo Qjp QbkL QblA Qyf QblC Qbet Qbfl Qbev QDN QbNG Qyq Qar Qr8 QaJ Qaj QCC Qb8 Qac QdC Qaz QY Qp6 QbiQ Qwc QbiR Qbia Qbfe QT QU Qan Qap Qm5 QaD Qcd QQ Qa6 Qai QJ Qaa QN QG QdX Qbib Qbis QIx Qb6 Qbff Qhe Qbiw Qbj4 Qbj7 Qab Qbj2 QbyV QbyW Qqz QbyX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhLV head cell dir floor packet stop input ctxt initial k sys d(s z:S)ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot main sys ->reached main sys YA d ->reached YA d(Yi guestFn_start_child)s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->Tables s ->Ycb s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Yba boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->YgC bs pl bo tx log msg fence L item ->Rows s ->Cache s ->creation_trace s ca z ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc boot pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC boot))YaH ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\YqX s z bs tx msg.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs(a&b&c&v&e&f&A& (Del&_&ret&Done) &B& (Mark&Arg&rv&Mk) &E& (Inc&Addr&ri&Run) &F)L0 PL Out BA FL Nib OriginHead SP FB Gs.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Sd.
pose proof(Yn _ _ _ _ _ _ Path Del)as Da.
pose proof(Yn _ _ _ _ _ _ Sd Da)as Sa.
pose proof(path_mapped _ _ _ _ M0 Sa)as Ma.
assert(Frame:forall x y:S,Yl y=Yl x ->Rows x ->Cache x ->Rows y/\Cache y).
{ intros x y Eq R C;exact(conj(YcN x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq R)
(YcK x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq C)). }
destruct(Frame s a A Rs Cs)as(Ra&Ca).
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first s a ca A Ts Ks)as(Ta&Ka).
destruct(Ylm input ctxt initial k d _ a D Sd Da)as(base&BG&K).
pose proof(proj1 Ta)as(_&_&_&_&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in BG;injection BG as<-.
destruct(Ygud bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb
M0 Sa Base Span Gap Order High After Ta K Ra Ca Done)as(Rb&Cb).
destruct(YgiC input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb&Kb&_).
destruct(Frame b c B Rb Cb)as(Rc&Cc).
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc&Kc).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sd(Yn _ _ _ _ _ _ Path Mark)))as Mc.
destruct(Ygw5 c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv
Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv&Cv).
destruct(YSP c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv&Pass&_).
destruct(Frame v e E Rv Cv)as(Re&Ce).
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first v e ca E Tv(Yca c v _ _ _ _ _ _ Pass Kc))as(Te&Ke).
pose proof(Yn _ _ _ _ _ _ Path Inc)as De.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s a A Gs)as Ga.
assert(Clear:Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop b/\YqX a b bs tx msg).
{ refine((fun eff=>conj(proj1(proj1 eff))(proj2(proj2(proj2(proj2(proj2(proj1 eff))))))) (YgsC input ctxt initial k head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret
D Ma Sa Ga _ PL Before After ltac:(lia)BA ltac:(lia)Order Done _ _)).
- destruct Ra as(prior& (rn&State) &Fl);subst lo;exists prior;split;[exists rn,L;exact State|exact Fl].
- intros x y Mx Gx Lx Key Ev.
exact(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order Key Ev).
- intros x y r tab q Visit _ Gx Lx Sl T Key Ev.
exact(YgsQ boot head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab q r
M0 Gx Lx PL Before After Out BA FL Sl T Key Visit Ev). }
destruct Clear as(Gb&Rb0).
pose proof(YhLT head c v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ca rv Mc Tc Arg Kc(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop b c B Gb)Mk)as Gv.
pose proof(YhLS head cell dir floor packet stop input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri
D Sys Dispatch De U P Clock(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sd De))Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run
L0 PL Out BA FL Nib OriginHead SP FB(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v e E Gv))as(Gf&ReplayE).
split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop f z F Gf)|].
refine(YzP s a z bs tx msg(YyV s a bs tx msg A)_).
refine(YzP a b z bs tx msg Rb0 _).
refine(YzP b c z bs tx msg(YyV b c bs tx msg B)_).
refine(YzP c v z bs tx msg(YhLU c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc(proj1 Tv)Arg Mk)_).
exact(YzP v e z bs tx msg(YyV v e bs tx msg E)
(YzP e f z bs tx msg ReplayE(YyV f z bs tx msg F))).
Qed.
End QbyY.
Module QbyZ.
Import Qcz QdD.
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
Import QGo Q0x Qjp Qhe Qbet Qbn4 Qbk5 QhH QfM Qxl QDN QbNG Qyq QbVo QEP Qar QT Qan Qr8 QaJ Qbg QaD Qa6 Qai QJ Qac QN QdC QG Qaz Qae Qbf QQ QbyY Qwc Qqz QdX QbqY Qd6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhLW head cell dir floor packet stop input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site
bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>Ynj s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call boot main sys ->reached main sys YA d ->reached YA d(Yi guestFn_start_child)en ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl d=Yl s ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->Ycb en bs tx msg fence first ca ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->reached root a site en ->globals en=globals a|+ (strlit "scratch_ptr",ValWord m) ->scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->creation_trace en ca z ->Yl t=Yl z ->storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc boot pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC boot))YaH ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a ->mapped a ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YqX a t bs tx msg.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Stored Old L0 PL Out BA FL Nib OriginHead SP FB Ga Ma.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct Stored as(ws&item&L&Work&PW&Placed&LL&Ca&Gap&Ra).
destruct(Yla a ws bs item(proj1 Ca)Placed)as(Base&Span).
pose proof(YbD _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
assert(Pre:YqX a en bs tx msg).
{ pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(H&_&Max&_).
refine(Yh6U a en bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay _(N.le_refl _)Dom Byte _).
- unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact H.
- intros q I;apply Outside.
pose proof(Ytc a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q I).
change(w2n hp<=scratchStart)in Max;lia. }
enough(TracePost:Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\YqX en z bs tx msg).
{ split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z t End(proj1 TracePost))|].
exact(YzP a en t bs tx msg Pre(YzP en z t bs tx msg(proj2 TracePost)(YyV z t bs tx msg End))). }
refine(YhLV head cell dir floor packet stop input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock(Yjj boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Tables K Floor Order High After Work Base Span Gap _ _ Trace L0 PL Out BA FL Nib OriginHead SP FB _).
- pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YwG a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+constructor;[exact H|unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(YxV ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Outside;lia.
- refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a en Ma Dom Byte _ _ _ Ga).
+intros key[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Outside;lia.
Qed.
End QbyZ.
Module Qbya.
Import Qcz QdD.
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
Import Qbea QbfC Qbxy Qbn1 QbyF QO1 Qbet QblJ QCd QbVo Qgw Qbg QFy QAn QaV Qah Qm3 QkC Qbf QbyU QbyZ Qwc Qqz QdX QbeV Qbms Qby4 QbcF Qbcl Q0m Qby9 Qbcn Qhe Qby0 Qby1 Qbei QbyA Qbmt QbyB Qbcp Qbxz Qby3 Qbk5 Q5T QB9 QbyE Qbfh Qee QbmH Qyq Qar QY QT QU Qav Qh5 Qb0 Qsq Qan QaJ QZ QbD Qap QbV QaF Qf1 QaD QaU QbEM Qcd Qbn QQ Qa6 QbO Qbk Qab Qai Qcr QJ Qac Qaa QN QdC QG Qaz Qi1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhLX(head:S)cell dir floor packet limit(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,Yi(YaA op)=creation_body second ->reached YA s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->YgiD y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaz after ev rec ->Ybv after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Ycb after bs tx msg fence first ca ->YoH after ev rec ->Yj after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,YaM after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Q after ->Ynj s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit y/\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl y).
Theorem YhLY head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->YhLQ head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhLX head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Next. unfold YhLX.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step Ga.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
pose proof(Yn _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Entry At))as Ma.
destruct(Yh0P a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YgiO a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(Ygii en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YgwK input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhKY input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
pose proof(YhLW head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz&Replay).
destruct(YeX a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Ygj1 a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
destruct(Yghz en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z y E Gz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(Yep z y ev rec(f_equal(@Yy _)E)Ready))))). }
split;[|intros;destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];congruence].
refine(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit last y(eq_trans Back Exit)_).
rewrite Done in Eval.
pose proof(Yn _ _ _ _ _ _ Reach(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfI ->Ya en key val ->Ya z key val).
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
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgW a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yi0 a en bs tx msg fence first owns R(YbD _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qbya.
Module Qbyb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH Qei Qbe QhN QbW4 QCV QbXv QOZ QIy QbbF QbYI QPD QSP QbXu Qx7 QyR QY QT Qot Qd2 Qcx QZ Qap QbU Qbp QbK Qgv QUH QEe Qbn Qqv QpP Qyw QQ QjI Qfb QeF Qab Q4s Qao QJ Qbu Qah Qby Qkx QN Qam Qau Q0H QYH QbEX QbEZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Import QHs.
Import QbcC QbcD Qad Qaa Qbg Qae QU.
Section Output.
Context {F:Type}(root:prog 64)(h:state 64 F)(R:state 64 F->Prop).
Definition YhLZ:Prop:=forall k size f args x hp en b ls rt val z,fills_output k size f args=true ->reached root h(panLang.Call(Some(None,None))f args)en ->mapped x ->R x ->Yo x hp ->w2n(Yab hp size)<=w2n Yz ->
(w2n hp<=w2n Yz ->w2n hp+w2n size<=w2n(Yab hp size)) ->memory en=memory x ->globals en=globals x|+(strlit "heap_ptr",ValWord(Yab hp size)) ->memaddrs en=memaddrs x ->be en=be x ->Ya en k hp ->QJ.entry_call en f args b ls rt ->evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->R z.
Lemma output_quiet k size f args:fills_output k size f args=true ->YeH f=true.
Proof.
unfold fills_output;intro A.
repeat match type of A with context[match ?u with _=>_ end]=>destruct u;try discriminate A end;apply andb_true_iff in A as[_ A];apply bool_decide_spec in A;subst f;vm_compute;reflexivity.
Qed.
Lemma YhLa:mapped h ->YhLZ ->Y3Q root h R.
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
exact(YjE(b,set_locals ls(dec_clock x))(proj1 Mx)
(Yr4 x _ _ b ls rt(proj1 Mx)Enter ltac:(vm_compute;reflexivity))_ _ B ex eq_refl). }
destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Sh as(Sh&Ret);apply bool_decide_spec in Sh,Ret.
set(en:=set_var k v(set_locals(locals x)u))in*.
set(call:=panLang.Call(Some(None,None))f args)in*.
assert(Site:reached root h(Seq call tail)en)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
destruct(evaluate(Seq call tail,en))as[o last]eqn:Run in E;injection E as<- <-.
match goal with|-R ?out=>refine(Same last out eq_refl eq_refl eq_refl _)end.
injection A as<-.
assert(Fd:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fd in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st u size v(proj1 Mx)eq_refl B)as(hp&Ptr&Room&Limit& -> &Mem&G)end.
destruct(evaluate_invariants _ _ _ _ B)as(D&_&Byte&_).
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M Site).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(call,en))as[out mid]eqn:Write in Run.
assert(AtC:reached root h call en)by(eapply reached_child;[exact Site|constructor]).
assert(Post:out=None/\R mid).
{ assert(Good:YaX out)by(destruct out;[injection Run as<- <-;exact Flow|exact Logic.I]).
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
exact(YjE(p,set_locals l(dec_clock en))(proj1 Men)
(Yr4 en _ args p l sh(proj1 Men)Ent(output_quiet _ _ _ _ Fill))_ _ Body ex eq_refl). }
destruct Post as(-> &I).
exact(Tail mid _ last(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Write))I Run Flow).
Qed.
End Output.
End Qbyb.
Module Qbyc.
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
Import QCV QbkM Qbca QSa Qxl QbW5 Q1z QRi QbcH QbcD QIy QTS Qyq Qar Qsq Qan Qap QbK QaD QQ QN Qau Qad Qbxm Qbxl Qwc Qbyb QbwH Qab QZ QY Qae.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x/\record_words s x rec).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+YJ<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Local Abbreviation Has:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Context(head:S)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Q:=(YhKF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Theorem YhLb h early second:w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->mapped h ->Ygci s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->Y3Q(creation_cut early second)h(fun x=>
((YkD s x bs tx msg fence first ev rec watch/\
(Has x/\Q x) /\Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo ev x/\
Yj4 bs pl rows n bo arr tx log buf msg fence first x/\Ylw s x ev msg) /\
Yad x ev/\Y8 x) /\record_words s x rec).
Proof.
intros SP PL FL O BA FB M Steps;apply(YhLa _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit Mx(((W& (Lx&Qx) &Rest) &Bg) &Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yab hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(Ygbl early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Yc3 x hp q H Q)as ->;exact Bound. }
destruct(Ygch s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz&RestZ) &BgZ) &Rz).
assert(Mz:mapped z)by exact(YQ _ _ _ _ Run(path_mapped _ _ _ _ M Visit)).
refine(conj(conj(conj Wz(conj(conj _ _)RestZ))BgZ)Rz).
- exact(YhHc bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Gap Floor Before After start kb x z hp _ Out Lx).
- apply(YhKG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z Mz).
destruct Out as[Ptr EndU Al Span Keys Dom Byte Old _].
refine(YhKE head start x z hp _ bs pl rows n bo arr tx log buf cell dir address msg fence first floor packet stop lo kb
Mx Ptr EndU Al Span Dom Byte _ Before ltac:(lia)FL O BA FB _ _ _ Lx(YhKI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x Qx)).
+intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+intros;apply Old;lia.
+destruct Lx as(_&_&_&_&_&_&_& (_&_&_&p&_&_&_& (H0&_&_&BT&TF&FM&MT&FH&_) &_) &_).
pose proof(Yc3 x hp p Ptr H0)as ->;unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+destruct Lx as(_&_&_&_&_&_&_& (_&_&_&p&_&_&_& (H0&_&_&BT&TF&FM&MT&FH&_) &_) &_).
pose proof(Yc3 x hp p Ptr H0)as ->;unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Prefix.
End Qbyc.
Module Qbyd.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QCV QHs Qhe QHV Q1z QbbY QRi QbfJ QbfI Qee Qblt Qblo QbXz QTS Qyq Qar QY QT QU Qkh Qan Qap Qaj QaD QgB QYH QQ Qa6 QSw Qab Qai Qao QJ QaV Qb8 Qac Qaa QN QG Qam Qbih Qbip Qqz Qwc QbVo QdX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhLc head cell dir floor packet stop input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yl h=Yl s ->Yj4 bs pl rows n bo arr tx log buf msg fence first s ->YcB bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->forall site args x p ls rt val z,YN site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run PL O BA Low SP Nib OriginHead LayoutX Gx.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Ycv bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YgjS h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yj;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(YZQ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yjk _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yd6 en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YoS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Yf5 en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Ygrm input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val
D M0 Sys Path U P(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
+assert(Held:Ycb en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(Yhg x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(Ylf en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
refine(proj1(Ygrw input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val
D M0 Sys Path U P(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)_ PL Before After O BA Low SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T))).
destruct(Yjj start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl LayoutX)as(ws&it&items&_&_&_&_&_&_&prior& (rn&State) &Base).
exists prior;split;[exists rn,items;exact State|exact Base].
Qed.
End Loss.
End Qbyd.
Module Qbye.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbcb QCV Qbch Qbmq Qbcg QHs QbwH Qbdj Qbca QfM Qxl QbW5 Q1z QRi QbcD QbfJ Qee QIy Q37 QbmH QNO QbXz QbY0 QTS QSP Qbvv Qyq QbVo QEP Qar QY QT Qag Qkh Qav Qd2 Qb0 Qan QaJ Qap QbK Qaj QaD Qgv QbEM Qcd QYH Qbn QpP QdE Qk3 QQ Qa6 Qfb Qab Qai Qao QJ Qac Qah Qaa Qkc QN QG Qau Qbxm Qbyc Qbyd Qbxo Qqz Qwc QdX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhLd head cell dir floor packet stop input ctxt s0 k sys d lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d(Yi(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->Yl h=Yl s ->evaluate(QbcD.creation_cut early second,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yex ev rec watch ->YeF ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target SP Nib OriginHead PL FL O BA FB Gs.
pose proof(YhKH head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as ShiftQ.
pose proof(YhKG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as SeedQ.
pose proof(YhKI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as HereQ.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
pose proof(Yn _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(Yn _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Out:Ygci s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(Ygcm s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor YgdB YgdD).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start d YA M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yal _ _ Cs YA d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yal _ _ Cp YA d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb5;rewrite A,B;exact Scratch.
}
pose proof(YhLb s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout head cell dir floor packet stop h early second SP PL FL O BA FB Mh Out)as Pair.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\YhKF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ylw s x ev msg).
assert(Shift:forall x z,Ypa x z ev ->Extra x ->Extra z).
{ intros x z D0((Lx&Qx) &T);exact(conj(conj(YYB start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(ShiftQ x z(proj1 D0)Qx))(Move x z D0 T)). }
enough(Result:((YkD s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y8 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(HereQ pre(proj2 Lp)). }
refine(Ygbm s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h early second Mh _ Pair h r pre(reached_root _ _)_ Run Flow).
2:{
split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(conj(Yjj start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)(SeedQ h Mh(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h H Gs)))|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((YkD s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y8 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x/\YN q f args).
{ destruct early;[exact(YgQ YLK _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(Ygfs s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YgjT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz&W&_).
apply Join;[exact Lz|exact(Yqt s x z rec Rx W)|].
split.
2:{ exact(SeedQ z(YQ _ _ _ _ Body(path_mapped _ _ _ _ Mh Visit))
(YhLc s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body PL O BA FL SP Nib OriginHead(proj1 Lx0) (HereQ x(proj2 Lx0)))). }
destruct(proj1 Lx0)as(ws&item&items&Work&PW&Placed&Loc&Cx&_).
destruct(Yla x ws bs item(proj1 Cx)Placed)as(Low&End).
pose proof Layout as(w&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof I0 as((_& ((_&CC) &_) &_) &_).
pose proof Lz as((_& ((Rz&Cz) &_) &_) &_).
destruct(live_cache_unique x ws item w q(proj1 Cx)(proj1(CC w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj Loc(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(Yhe x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work)as Band.
intros q0 Low0 High0;apply Band;lia. }
subst f.
{ destruct(YgQ Yjk _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ split;[exact(YhH8 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX(proj1 Lx0))|].
exact(SeedQ z(YQ _ _ _ _ Body Mx)
(YhKL head start x z ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good(HereQ x(proj2 Lx0)))). }
2:{ exact(Yqt s x z rec Rx(Y3Y start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
Qed.
End Loss.
End Qbye.
Module Qbyf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qij Q0x Qxl QbMY Qyq QbVo Qar QT Qag QU QbEY Qe5 QaJ Qf1 QaD QaU QbEV QQ Qbk QaE Qcr Qce QJ Qac Qah QoF Qil QN Qat Qad Qwc Qqz QbP.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhLe(head s u:S)op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let Q:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,u) ->
(forall h t r,reached YA s(Yi(YaA op))h ->Yl h=Yl s ->evaluate(Yi(YaA op),h)=(r,t) ->Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl t)) ->Q u.
Proof.
intros Q M K Fetch Call Step.
destruct(YaL YI YA s)as(j&W).
pose proof(YiN _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaZ s(n2w op))=Yh)by exact(proj1 M).
destruct(Yha s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached YA s(Yi(YaA op))h/\
Yl h=Yl s/\evaluate(Yi(YaA op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yfa1 _ s _ z op rv C Cen Hop DL Run)|exact(YfZi _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t(set_locals(locals s)z)Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached YA s(Yi(YaA op))h/\
Yl h=Yl s/\evaluate(Yi(YaA op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yfa2 _ s _ z op exn C Cen Hop DL Run)|exact(YfZj _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout&Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YQ _(YaZ s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t entry Fin Layout)as Qe.
destruct(Yh7 t entry ev rec(f_equal(@Yy _)Fin)St)as(Ev&Cur&Empty&_).
destruct(YtI entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Be&_).
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last u End).
refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry last Mz Dom Be Keys _ _ Qe).
+set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar(Yag true)allow _(Yi guestFn_frame_exception,entry)(proj1 Mz)_ _ _ Exec);vm_compute;reflexivity.
+intros q Bound;apply Words;lia.
Qed.
End Qbyf.
Module Qbyg.
Import QlU.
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
Import QCV QoU QbbS QHs Q0m Qby5 Qby6 Qby7 Qb83 Qby8 Q6P QbbE QgR Q1z QRi QbcD Qbfb Q8Y QIy Qyq QbVo Qbcq QTl Qar QT Qkd Qb0 Qan QaJ QbD Qap QaF Qf1 Qwo QaD QaU QoT QYH Qk3 QaN QQ QaK Qbk Qab Qai Qcr Qce QJ Qac Qah Qaa QN QG Qaz Qa5 Qee Q5T QbO QbV Qbn Qwc Qqz Qbye Qbyf QdX QbT3 QbmE.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhLf(head:S)cell dir floor packet stop(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
Yi(YaA op)=creation_body second ->reached YA s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YcB bs tx msg fence first s ev ->YoH s ev rec ->
(exists tail root stack,YaM s ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->caller_path Yjk(YCd second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbF ls rt ->reached(creation_body second)h YbF en ->Y1c u en mid y r ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YAI s pre ev rec ->YeA bs tx msg fence first pre ->Q pre ->evaluate(YbF,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgkR en mid ev bs tx msg fence first o ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y/\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl y).
Theorem YhLg cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->Ybc start pl ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YhLf head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old
Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0&Marks&_).
destruct(Ygyi start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YhLe head s t op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yi(YaA op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):YjS s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Yj4 bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
pose proof(YhKn s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->YaX result ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(Ykg s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa5.Yds in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(YhLd s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop
input ctxt s0 k sys s lower h pre false second result ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E)SP Nib(Ykk input ctxt s0 k sys _ head D Root Path)PL FL O BA FB Gs). }
destruct(YPv h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_&St&_) &_) &_) &_&_&_&Y).
split;[exact(Catalog y _ Early eq_refl)|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(Yz0 _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yl pre=Yl en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Ynu bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybh en)by(unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbF,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl y=Yl mid))as(o&Body&Flow&Throw).
{ destruct(YgZn en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre y Y(Catalog pre None Exec Logic.I))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(Yh7 pre y ev rec(f_equal(@Yy _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(Ykg s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa5.Yds in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhKm s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E)
(YOQ _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _(Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(YgkS en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qbyg.
Module Qbyh.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QCV QbdC QbbV Qhe QfM QbbE Qxl QHV Q1z QbbY Qbfh Qee Qblt Qblo Qyq QEP Qar QT QU Qkd Qb0 Qan Qap Qaj QaD QgB QQ Qa6 Qhy Qai QJ QaV Qac Qaa Qm3 QN QG Qa5 QbP Qbih Qbip Qqz Qwc QbVo QdX Qab.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhLh head cell dir floor packet stop input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached QG.entry_call start main sys ->reached main sys YbF en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yl pre=Yl en ->Live ev rec a pre ->YIF en x ev ->reached YbF en(Yi guestFn_get_account)g ->Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop post.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post PL O BA FL SP Nib OriginHead Gpre.
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YIF pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YIF;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YgeX s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
assert(Gg:Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop g).
{ refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre g
_(proj1(proj2 Frame))(proj1(proj2(proj2 Frame)))_ _ _ Gpre).
- change(mapped(Yl pre));rewrite E;exact(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Site)).
- intros key _;unfold g;cbn[globals set_locals dec_clock];exact(f_equal(fun gs=>FLOOKUP gs key) (proj1 Frame)).
- unfold g;cbn[globals set_locals dec_clock];exact(f_equal(fun gs=>FLOOKUP gs(Yag true)) (proj1 Frame)).
- intros q B;apply(proj2(proj2(proj2 Frame)));intros i I;apply Yqj;[exact Fr|cbn in I;intuition lia|lia]. }
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z post eq_refl).
pose proof Le as((_& ((R&_) &_) & (Ix&_) &_) &_).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yd6 g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YoS g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Yf5 g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Ygrm input ctxt s0 k lower sys head g z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val
D M0 Sys Path U P Gg PL Before ltac:(lia)O BA FL SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
+assert(Key:Ycb g bs tx msg fence first target).
{ refine(Yca en g _ _ _ _ _ _ _ Mode).
intros owns Rt.
refine(Yi0 en g _ _ _ _ _ _ Rt(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Yqj;[exact Fr|cbn in I;intuition lia|lia]. }
destruct(Ylf g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp&Kb).
refine(proj1(Ygrw input ctxt s0 k lower sys head g z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val
D M0 Sys Path U P Gg _ PL Before After O BA FL SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T))).
destruct Layout as(_&_&items&_&_&_&_&_&_&Seed).
destruct(R items Seed)as(prior& (rn&State) &Base).
exists prior;split;[exists rn,items;exact State|exact Base].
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
Import QCV QbbW QZc QU7 QbbE Q1z QbbY QIy Qbvv Qyq QbVo Qar QT QU Qkd Qb0 Qap QaD QaZ QQ Qab QJ Qac Qah Qby Qadl QaR QN Qa5 Qbxp Qqz Qwc Qbxz.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Theorem YhLi(start x t:S)ev rec ca kb:let a:=(ev+n2w 112)%w in
mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya x(strlit "contract_address")ca ->Yw7 x(Yaa(memory x)ev 168)ca ->Live ev rec a x ->evaluate(YtS,x)=(None,t) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n log<=floor ->w2n log<=w2n arr+128 ->G x ->G t.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga)Write Layout Low O Gx.
destruct(Ykg x ev rec 112 Fr Gap(proj1(proj2 Wa))eq_refl)as(_&_&_&_&Cell).
unfold YtS in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")YnY p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as<-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[YnY extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look]. }
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z(set_locals(locals x)z)eq_refl).
exact(YhKN head x z ev YnY p l sh val bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet limit
Before Low O ltac:(lia)M Fr(proj1(proj1(proj1 Cell)))Lx Enter Body(ex_intro _ ca(conj Arg Safe))Gx).
Qed.
Definition YhLj(start:S)kb(post last:S)ev rec ca o:Prop:=exists u w final,reached after_sender post YgO u/\Yl u=Yl post/\
evaluate(YtS,u)=(None,w) /\reached after_sender post YgaB w/\
Ya w(strlit "contract_address")ca/\Live ev rec(ev+n2w 112)%w w/\
storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb/\
G w/\record_words post w rec/\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,Y7 w bs tx msg fence first owns/\owns ca 24) /\
evaluate(YgaB,w)=(o,final) /\Yl last=Yl final.
Theorem YhLk(start:S)kb(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya post(strlit "contract_address")ca ->Yw7 post(Yaa(memory post)ev 168)ca ->Live ev rec(ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,Y7 post bs tx msg fence first owns/\owns ca 24) ->storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yga0 post last o ->w2n log<=floor ->w2n log<=w2n arr+128 ->G post ->YhLj start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Warm Low O Gp.
destruct(YgaF s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap St Before After Key Safe L Flow Own Warm)as(u&w&final&At&Eq&Call&Site&Kw&Lw&Rest).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya in Kw;rewrite(YhL _ _ _ _ Call)in Kw;exact Kw).
assert(SafeU:Yw7 u(Yaa(memory u)ev 168)ca).
{ change(Yw7(Yl u)(Yaa(memory(Yl u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _(conj _ Rest)))))))).
all:pose proof(Yjj start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)as Lu0.
- exact(YhKZ s bs pl rows n bo arr tx log buf address msg fence first lo start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call
Lu0).
- exact(YhLi start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0 Low O(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit post u Eq Gp)).
Qed.
End Loss.
End Qbyi.
Module Qbyj.
Import Qcz QdD.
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
Import Qbe QCV QbZc Q1z QbbY Qbbm Qyq Qap Qaj Qa6 QSw Qah Qm3 QaR Qjh QbI QaB Q1O Qp6 Qwc QbTl Qbgt Qbbl Qqz QDN Qcy Qar QT QU Qbig Qav Qan Qxq QaD QlU QOL QQ QbS Qc5 Qab Qai QbJ QJ Qac Qfc QgG QnS Qaa QN Qqq QG QdX QaV.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Theorem YhLl head cell dir floor packet stop input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in
Held en ->C en ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->G en ->G z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held(owns&R&Own)Live Run G PL O BA Low SP Nib OriginHead Ge.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YkT o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_&_& ((Ix&_) &_) &_) &_).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:Y7 x bs tx msg fence first owns)by(exact(Yi0 en x _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YUH x bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk&Bk).
assert(Gy:G y).
{ refine(YgoR bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head
main sys(path_mapped _ _ _ _ M0 Sys)_ x y target _ At(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en x eq_refl Ge)Tk Bk eq_refl B).
intros x0 y0 rv AtW Gx Read0.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x0 D Hit)as(bs' &nib&BG&Nib0&_).
pose proof(Ykk input ctxt s0 k sys after_block_read x0 D Sys AtW)as Eq.
pose proof(YaO _ _ _ _ AtW)as Cut;rewrite Read0 in Cut;cbn[snd]in Cut.
exact(YgJn input ctxt s0 k lower head x0 y0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv
D M0 Hit U P Gx PL Before ltac:(lia)O BA Low SP Nib0(Nib nib(eq_trans(eq_sym Eq)Nib0)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib0))Read0 ltac:(lia)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
lazymatch goal with|- G ?fin=>apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last fin eq_refl)end.
refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y last My Dom Byte _ _ _ Gy).
- intros key _;rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- intros q _;exact(f_equal(fun m=>m q)(f_equal fst Data)).
Qed.
End Qbyj.
Module Qbyk.
Import Qcz QdD.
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
Import QCV QbbZ QZc Qbxz QfM QbbE Qxl Q1z QbbY Qbbn Qbmu Qblo Qyq QEP Qar QT QU Qfa Qb0 Qan Qap QaD QQ Qa6 QSw Qab Qai QJ Qac Qaa QaR QN QG Qa5 Qqz Qwc Qbyi Qbyj QdX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhLm(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YTd v/\Ya v(strlit "contract_address")ca/\
Live ev rec(ev+n2w 112)%w v/\
storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Cat v/\(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\
evaluate(YTd,v)=(o,final) /\Yl last=Yl final.
Theorem YhLn input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhLj s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YhLm start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(u&w&fin&_&_&_&At&Key&L&LayoutX&Gw&_&High& (owns&R&Own) &Run&Exit)PL O BA LowFloor SP Nib OriginHead.
destruct(YgaH w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Ygab input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(Yhg w en bs tx msg fence first owns eq_refl R)Own))Le Read)as((more&Rz&Oz) &Lz&Keep).
exists v,final;refine(conj(Yn _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End))))))))).
- exact(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yla w ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:Yre en z ws bs).
{ exact(Ygzy ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work(ex_intro _ owns(conj(Yhg w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhe w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z v eq_refl).
exact(YhLl head cell dir floor packet limit input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(Yhg w en bs tx msg fence first owns eq_refl R)Own))Le Read PL O BA LowFloor SP Nib OriginHead(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit w en eq_refl Gw)).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(YcE s ev rec St)Q))).
- exists more;exact(conj(Yhg z v bs tx msg fence first more eq_refl Rz)Oz).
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
Import alignment.
Import Qbbp QMK QZc Qby0 QNP QbbG Q1z QbmH QNO Qyq Qar QY QU Qap Q0E QaD QQ Qhy Qab QJ Qac Qaa QaR QN QbbZ Qwc Qbyk Qby1 QbxZ QbXy Qbkt.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhLo(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YGc v/\Ya v(strlit "contract_address")ca/\
Live ev rec(ev+n2w 112)%w v/\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Cat v/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\
(exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\
evaluate(YGc,v)=(o,final) /\Yl last=Yl final.
Theorem YhLp start kb post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhLm s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
(exists v,Live ev rec(ev+n2w 112)%w v/\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\Cat v/\reached after_sender post YTd v/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\Yv3 ev rec v last/\refund_path v last/\YrS v last ev) \/YhLo start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&Lv&Cv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(Ygar ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YQP post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Lv(conj Cv(conj At(conj Rec(conj Fields _)))))).
assert(Back:Yv3 ev rec v final).
{ refine(YgZ0 ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[YjD List.In]in*;tauto. }
split.
{ exact(YwF ev rec v final last Back(YJO ev rec final last Exit(proj1(proj1 Back)))). }
split;[exact(refund_trans v final last(YhKe v final ev Fr(conj G(conj D(conj B W))))(YBX final last Exit))|].
refine(YgvO v final last ev _(YgvN _ _ _ Exit)).
intros orig b t m f i cont a Frame Space Cls Away Watch.
refine(YgSc orig v b t m f i ev cont a Frame Space Away v final G D B _(conj Watch(YBX v v eq_refl))).
intros x Free;apply W;intros j J;apply Free;cbn[YjD List.In]in*;tauto.
- right;exists u,stop.
destruct(Ygaf s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YQP post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(YYB start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhKe v u ev Fr Move)Lv)as StoredU.
assert(Cu:Cat u).
{ exact(YhJv head v u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit(path_mapped _ _ _ _ M At)Cv(YhKe v u ev Fr Move)ltac:(now rewrite(proj1 Move))). }
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Cu(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End)))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qbyl.
Module Qbym.
Import Qcz QdD.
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
Import QCV QbZc QfM Qxl Q1z QbbY Qbbu Qblt Qyq QEP Qar QT QU Qan Qap Qaj QaD QQ Qa6 QSw Qab Qai QJ QaV Qac Qah Qfc Qaa QaR QN QG Qbip Qqz Qwc QdX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Definition deploy_checks:=match Yi guestFn_account_deployable with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yi guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YhLq head cell dir floor packet limit input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_account_deployable)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->C en ->evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->let Cat:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Cat en ->exists x last,Cat x/\reached(Yi guestFn_account_deployable)en deploy_checks x/\Ya x(strlit "addr")target/\
Held x/\C x/\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yl z=Yl last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns&R&Own)Live Run Cat PL O BA LowFloor SP Nib OriginHead Ge.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YkT o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(Ygb3 input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys(Yn _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al(ex_intro _ owns(conj(Yhg en e bs tx msg fence first owns eq_refl R)Own))Le Get)as((more&Rm&Om) &Lm&High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Cm:Cat mid).
{
pose proof Le as((_&_& ((Ix&_) &_) &_) &_).
destruct(YUH e bs tx msg fence first target(ex_intro _ owns(conj(Yhg en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk&Bk).
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaO _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
refine(proj1(Ygrw input ctxt s0 k lower sys head e mid bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address lo target value
D M0 Sys At U P(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit en e eq_refl Ge)_ PL Before After O BA LowFloor SP Nib OriginHead Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))).
destruct Layout as(_&_&items&_&_&_&_&_&_&Seed).
pose proof Le as((_& ((Rows&_) &_) &_) &_).
destruct(Rows items Seed)as(prior& (rn&State) &Base).
exists prior;split;[exists rn,items;exact State|exact Base]. }
exists x,last;split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit mid x eq_refl Cm)|].
refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(Yhg mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yla en ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof Live as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique en ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhe en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Le as((_&_& ((Ix&_) &_) &_) &_).
destruct(YUH e bs tx msg fence first target(ex_intro _ owns(conj(Yhg en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk&Bk).
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaO _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
pose proof(Ygxg input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.
End Qbym.
Module Qbyn.
Import Qcz QdD.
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
Import QCV Qbbp QMK QZc Qby1 Qby2 Qbbw QbbE Q1z QbbY Qyq QbVo Qar QY QT QU Qkd Qb0 Qan Qap QaD QQ Qa6 QSw Qab Qai QJ Qac Qaa QaR QN QG Qa5 Qwc Qqz Qbyl Qbym QdX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhLr(start:S)kb(post last:S)ev rec ca o:Prop:=exists x exit z v final,reached after_sender post deploy_checks x/\Ya x(strlit "addr")ca/\
Live ev rec(ev+n2w 112)%w x/\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Cat x/\(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj x ev i=Yj post ev i) /\
(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
Yl z=Yl exit/\reached after_sender post gc_t2 z/\
Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem YhLs input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhLo s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YhLr start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(w&fin&At&Key&L&Stored&Cw&Rec&Fields& (owns&R&Own) &Run&Exit)PL O BA LowFloor SP Nib OriginHead.
destruct(Ygb6 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YhLq head cell dir floor packet limit input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(QbVo.Yjj start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored)
(ex_intro _ owns(conj(Yhg w en bs tx msg fence first owns eq_refl R)Own))Le Read PL O BA LowFloor SP Nib OriginHead(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit w en eq_refl Cw))as(x&exit&Cx&SiteX&KeyX&Held&Lx&StoredX&Keep&Rest&Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YQP w x x ev rec Fr Gap Keep Self)as(Rx&Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj Cx(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End))))))))))))))).
- exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(Yn _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End Qbyn.
Module Qbyo.
Import Qcz QdD Qb87.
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
Import QCV Qbbp QMK QZc QbZc Qby3 Qbc3 Qbmw QfM QbbE Qxl Q1z QbbY Qbc7 Qblo Qyq QbcA QEP Qar QY QT QU Qkd Qb0 Qan Qap QaD QQ QSw Qab Qai QJ Qac Qah Qaa QaR QN QG Qa5 Qwc Qqz Qbgt Qbyn QbyN QdX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhLt(start:S)kb(post last:S)ev rec ca o:Prop:=exists z v final,reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\
FLOOKUP(locals z)(strlit "deployable")=Some v/\
Live ev rec(ev+n2w 112)%w z/\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Cat z/\(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj z ev i=Yj post ev i) /\
(exists owns,Y7 z bs tx msg fence first owns/\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem YhLu input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->aligned 3 ca ->YhLr s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YhLt start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al(x&exit&z&v&final&At&Key&L&Stored&CatX&Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End)PL O BA LowFloor FB SP Nib OriginHead.
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yla x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q0&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q0(proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>Y7 u bs tx msg fence first owns).
set(Ok:=fun u:S=>Cat u/\C u/\Hold u/\Yre x u ws bs/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(Ca&I&H&Band&Keep).
split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit a b E Ca)|].
refine(conj(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yy HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I)
(conj(Yhg a b _ _ _ _ _ _ E H)(conj _ _))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by(split;[exact CatX|];exact(conj L(conj R(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(Ygbe _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Cm&Lm&Rm&Bm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YUH m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
pose proof(Yh09 ws m y ca r bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
pose proof(YgoQ head m y bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first ca r(path_mapped _ _ _ _ Mx Mark)Cm Kb Km Write)as Cy.
assert(Oy:Ok y)by(split;[exact Cy|];exact(conj Ly(conj(Res owns Rm)(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q)))))).
destruct(Move y a Ea Oy)as(Ca&La&Ra&Ba&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)as(Held&Hb&Lb).
pose proof(Yh08 ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
pose proof(YhLH head cell dir floor packet limit input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read PL O BA LowFloor FB SP Nib OriginHead Ca)as Cb.
exact(Move b exit Eb(conj Cb(conj Lb(conj(Held owns Ra)(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))))). }
destruct(Move exit z Ez Result)as(Cz&Lz&Rz&Bz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YQP x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj Cz(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End)))))))))).
- pose proof Lz as((_& ((R1&C1) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhe x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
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
Import QbeQ Qby4 Qbbp QMK QZc Qby1 QB9 Q1z Qee QbmH Qyq Qar QY QT QU Qap QaD QQ Qab QJ Qac Qaa QaR QN Qwc Qbyo QbxZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhLv(start:S)kb(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yi guestFn_increment_nonce)en/\
Ya en(strlit "addr")addr/\Ycv bs tx msg fence first en addr/\
Live ev rec(ev+n2w 112)%w en/\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Cat en/\(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj en ev i=Yj post ev i) /\
(exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\
evaluate(Yi guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin/\Ya after(strlit "contract_address")ca/\
Ya after(strlit "sender_address")addr/\
reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.
Theorem YhLw start kb(x z last:S)ls rt val addr ev rec ca o:code x=Yh ->QJ.entry_call x(strlit "get_account")sender_args(Yi guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhLt s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->YhLv start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&v&final&At&CA&Val&L&Stored&Cp&Rec&Fields& (owns&R&Own) &Run&End).
pose proof(Ygha x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(Yghd u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(Ygaf s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(YQP p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(Yn _ _ _ _ _ _ At To)as Here.
pose proof(YYB start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhKe p en ev Fr G)Stored)as Storage.
pose proof(YhJv head p en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit Mp Cp(YhKe p en ev Fr G)ltac:(now rewrite(proj1 G)))as Ce.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(Yn _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ylu bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj Storage(conj Ce(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own))
(conj Body(conj Out(conj _(conj _(conj(Yn _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End Qbyp.
Module Qbyq.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QkL QCV Qhe QCd QSa Qbbt QfM QbbE QbeT Qxl QHV Q1z QbbY Qee Qb6 Qbbu Qblt Qbfg Qblo Qyq QEP Qar QT QU Qb0 Qan Qap Qaj QaD QgB QQ Qa6 QSw Qai QJ QaV Qac Qah Qaa QaR QN QkC QG Qae Qa5 QY QZ Qwc Qty Qbqq Qqz QbyM QdX Qab.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Theorem YhLx input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=Yi guestFn_increment_nonce in
reached QG.entry_call start main sys ->reached main sys nonce x ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->mapped x ->Ya x(strlit "addr")addr ->Ycv bs tx msg fence first x addr ->Live ev rec a x ->(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Cat x ->exists u last v,Cat u/\
reached nonce x(Yi guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\
Ycv bs tx msg fence first u addr/\Live ev rec a u/\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\(exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(Yi guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns&R&Own)Run PL O BA LowFloor FB SP Nib OriginHead CatX.
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Read:forall g z val,reached nonce x(Yi guestFn_get_account)g ->Yl g=Yl x ->Ya g(strlit "addr")addr ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->Live ev rec a z/\YeT g z bs tx msg fence first/\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yy _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(Yca x g bs tx msg fence first addr(Ya4 x g _ _ _ _ _ E)Mode)as Key.
destruct(Ygb3 input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_&Lz&High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg&St&_) & (_&aa&ak&Linked) & (Ix&Fields&_) &_) &_).
destruct(Ylf g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk&Bk).
destruct(YeX g ev rec St)as(sp&Sp&Low&Cap).
destruct(Ygkf input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_&_&_&_&Preserve&_).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:Yd6 g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoS g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(YgTf input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaO _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Reads).
destruct(Yf5 g bs tx addr Reads KeyArg)as(Kp&Kb).
exact(Y6T input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(Yghh x t rv addr M Arg _ Run)as Case.
2:destruct Case
as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&Key&Out&Edit&End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid&Preserve&High).
destruct(Ygb2 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(Yhg x g bs tx msg fence first owns E R))as(more&Rz&Ext).
assert(KeyU:Ycv bs tx msg fence first u addr).
{ apply(YgW z u _ _ _ _ _ addr Keep).
apply(Ylu bs tx msg fence first g z addr Preserve).
exact(YgW x g _ _ _ _ _ addr(Ya4 x g _ _ _ _ _ E)Mode). }
assert(Cu:Cat u).
{
pose proof Layout as(_&_&catalogItems&_&_&_&_&_&_&Seed).
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yy _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_& ((Rows&_) &_) & ((Ix&_) &Fields&Links) &_) &_).
pose proof(Rows catalogItems Seed)as Rg.
destruct(Y4d g bs pl rows n bo arr tx log buf address msg fence first lo catalogItems Rg Ix Fields Links)as(Tables&_).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaO _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
pose proof(Yh6t input ctxt s0 k head cell dir floor packet limit sys g z val lower bs pl rows n bo arr tx log buf address msg fence first lo catalogItems addr
D Sys Path U P Get(N.le_trans _ _ _ Time T)Floor Before After Tables Addr(YgW x g _ _ _ _ _ addr(Ya4 x g _ _ _ _ _ E)Mode)Rg
PL O BA LowFloor SP Nib OriginHead(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit x g E CatX))as Gz.
destruct Out as[Ptr EndU Al Growth Keys Dom Byte Old _].
pose proof Mid as((_&_& ((Iy&_) &_) &_) &_).
pose proof(proj1 Iy)as RM.
pose proof RM as(h&_&_&_&H&_&_&BT&TF&FM&MT&FH&_).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
refine(YhLE head z u hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit(YQ _ _ _ _ Get(path_mapped _ _ _ _ M Visit))Ptr EndU Al Growth Dom Byte _ Before ltac:(lia)LowFloor O BA FB _ _ _ RM Gz).
- intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros;apply Old;lia.
- unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yla x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
pose proof Finish as((_& ((R1&C1) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhe x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yo in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia)ltac:(lia)).
rewrite<-(f_equal memory E:memory g=memory x).
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yy _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_&_& (Ix&_) &_) &_).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaO _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
enough(Band:Yre g z ws bs)by exact(Band q0 ltac:(lia)High0).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yd6 g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(YoS g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(Yf5 g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgxZ input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Get(N.le_trans _ _ _ Time T)Work Floor addr Kp Kb Addr Low Top(proj1(proj1 Ix))).
+pose proof(Yca x g bs tx msg fence first addr(Ya4 x g _ _ _ _ _ E)Mode)as Held.
destruct(Ylf g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Ygxg input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
exists u,last,v;split;[exact Cu|].
refine(conj At(conj Key(conj KeyU(conj Finish(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))))).
destruct(YeX s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End Qbyq.
Module Qbyr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QLP Qd2 Qgv QZ Qap Qb0 QkJ QY.
Import Parameters.
Import Qbxa QbXy QCV Q0E Q1z QRi QdE Qlw QbmH QoF Qar Qdv.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbxb QbQE Qbqv Qqz Qk9 Qfa Qce QaF QdC QbTI QmA Qcx Qby Qb8V Qb5.
Lemma YhLy(origin u t:S)bs pl rows n bo arr tx log buf address msg fence first lo ev rec a:let builder:=BuilderKeyBuffer buf in
YH ev ->w2n rec+104<=w2n ev ->Ye9 origin bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u ->Ybv t bs pl rows n bo arr tx log builder msg fence first ->Yaz t ev rec ->
(forall q,scratchStart<=w2n q ->memory t q=memory u q) ->Yby t msg ->YqX u t bs tx msg ->YtP bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros builder Fr Gap Live(Tables&_)St High Order Re.
pose proof(YcE t ev rec St)as Lo.
pose proof(YhJx origin u bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Lo Gap Live)as Joint.
destruct(Re(YQ3 u bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Keep).
refine(Yh71 t ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fr Lo Gap(proj1 St)_).
destruct Live as((_& (_&aa&ak&_&_&A&B) &_) &_).
assert(E:forall i,i=168 \/i=176 ->Yj t ev i=Yj u ev i).
{ intros i I;apply High;destruct Fr as(L&H&_);change scratchEnd with 2965299200 in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ybg;unfold Yaa in*;unfold Yj in E,Keep;split;rewrite E,Keep by auto;assumption.
Qed.
Lemma YhLz(pre t:S)bs pl rows n bo arr tx log builder msg fence first ev rec:Yaz pre ev rec ->YtP bs pl rows n bo arr tx log builder msg fence first pre ->YrS pre t ev ->YtP bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros St(Tables&c&r&aa&ak&Fr&Low&Gap& (E&R&_) &Linked)Tail.
pose proof(proj1 St)as(E0&R0&_);unfold YF in*.
rewrite E0 in E;injection E as<-;rewrite R0 in R;injection R as<-.
pose proof(YhJy pre t ev rec 168 bs tx msg fence first Fr Gap St(or_introl eq_refl)Tail)as(A&New&Path).
pose proof(proj1(YhJy pre t ev rec 176 bs tx msg fence first Fr Gap St(or_intror eq_refl)Tail))as B.
destruct(YhJw pre t Path)as(D&Byte&K).
pose proof(Ygym pre t Path)as Keep.
assert(Keys:forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals pre)k).
{ intros k I;apply K;apply in_or_app;now left. }
split.
- exact(YSu pre t _ _ _ _ _ _ _ _ _ _ _ _ Tables Keys D Byte Keep).
- exists ev,rec,aa,ak;refine(conj Fr(conj Low(conj Gap(conj(proj1 New)_)))).
exact(YyR pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Keys D Byte Keep ltac:(intros i[->| ->];assumption)).
Qed.
End Qbyr.
Module Qbys.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QIx QFa QZc QbyA Qbk5 Qbk6 QCd QB9 QbyC QbyD QOZ Q1z Qbfi Qee Qb6 Qyq QbVo Qar QY QT QU Qb0 Qan QaJ QZ Qap QaD QQ Qa6 Qab Qai QJ Qac Qah Qaa QaR QN QkC QdC QG Qaz Qwc Qqz Qbyp Qbyq Qbqs QdX Qlw Qbyr.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhM0(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Cat after/\ YtP bs pl rows n bo arr tx log builder msg fence first after/\
Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\
(exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\
Ybv after bs pl rows n bo arr tx log builder msg fence first/\
Yaz after ev rec/\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Ynj s after bs pl rows n bo arr tx log buf address msg fence first lo kb/\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
Ym7 u after bs tx msg fence first/\
Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\
Ycv bs tx msg fence first after addr/\
reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.
Theorem YhM1 input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped start ->w2n(YE bs)+64<=w2n log ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YhLv s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->exists hit,YhM0 start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Stored&Ce&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End)L0 PL OutLog BA FL Nib OriginHead SP FB.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yn _ _ _ _ _ _ Body Site)as Path.
destruct(YhLx s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys(Yn _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead Ce)as(u&t&v&Cu&At&A&KeyU&Lu&StoredU& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(YhKu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT&Step).
destruct(Ygki s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)Order Before After Layout
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yy _)E:Yy after=Yy t)as Data.
pose proof(YeO u t after bs tx msg fence first Keep(Ya4 t after _ _ _ _ _ E))as Pres.
assert(Commit:Cat t/\YqX u t bs tx msg).
{ refine(Yh6w input ctxt s0 k head u t bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address addr v
D M0(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At))Cu _ PL Before After OutLog BA FL Order KeyU A Edit).
destruct StoredU as(_&_&items&_&_&_&_&_&_& (prior& (rn&State) &Fl)).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl]. }
destruct Commit as(Ct&Reads).
exists hit,u,after,stop,addr;split.
{ exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit t after E Ct). }
split.
{ exact(Y3X bs pl rows n bo arr tx log builder msg fence first t after E(YhLy s u t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Gap Lu Tables St High(proj1(proj1(proj2 Ct)))Reads)). }
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yel t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yep t after ev rec Data St)|].
split;[exact(Yjj start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(Y7P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QOZ.Yln(Yl t)(Yl after));rewrite E;repeat split;intros;reflexivity. }
split.
*destruct(YeX s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(Ygw t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgW u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End Qbys.
Module Qbyt.
Import QlU.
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
Import QCV QoU QbbS QHs Q0m Qby5 Qby6 Qby7 Qb83 Qby8 Q6P QbbE QgR Q1z QRi QbcD Qbfb Q8Y QIy Qyq QbVo Qbcq QTl Qar QT Qkd Qb0 Qan QaJ QbD Qap QaF Qf1 Qwo QaD QaU QoT QYH Qk3 QaN QQ QaK Qbk Qab Qai Qcr Qce QJ Qac Qah Qaa QN QG Qaz Qa5 Qee Q5T QbO QbV Qbn Qwc Qqz Qbye Qbyf QdX QbT3 QbmE Qlw Qbxa QbxO.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhM2(head:S)cell dir floor packet stop(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
Yi(YaA op)=creation_body second ->reached YA s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YcB bs tx msg fence first s ev ->YoH s ev rec ->
(exists tail root stack,YaM s ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->caller_path Yjk(YCd second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbF ls rt ->reached(creation_body second)h YbF en ->Y1c u en mid y r ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YAI s pre ev rec ->YeA bs tx msg fence first pre ->Q pre ->evaluate(YbF,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgkR en mid ev bs tx msg fence first o ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->YtP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.
Theorem creation_dispatch_reads cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->Ybc start pl ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YhM2 head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YtP bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old
Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0&Marks&_).
destruct(Ygyi start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YhJg s t op bs pl rows n bo arr tx log builder msg fence first
Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yi(YaA op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):YjS s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Yj4 bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
pose proof(YhKn s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->YaX result ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(Ykg s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa5.Yds in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(YhLd s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop
input ctxt s0 k sys s lower h pre false second result ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E)SP Nib(Ykk input ctxt s0 k sys _ head D Root Path)PL FL O BA FB Gs). }
destruct(YPv h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&_).
pose proof(YhJx s y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as Jy.
exact(conj(proj1 Jy)(proj1(proj2 Jy))). }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(Yz0 _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yl pre=Yl en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Ynu bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybh en)by(unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbF,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl y=Yl mid))as(o&Body&Flow&Throw).
{ destruct(YgZn en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
pose proof(YhJx s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as J.
exact(Y3X bs pl rows n bo arr tx log builder msg fence first pre y Y(conj(proj1 J)(proj1(proj2 J)))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(Ykg s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa5.Yds in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhKm s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E)
(YOQ _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _(Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(YgkS en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qbyt.
Module Qbyu.
Import Qcz QdD.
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
Import QbeV Qbms Qby4 QbcF Qbcl Q0m Qby9 Qbcn Qhe Qby0 Qby1 Qbei QbyA Qbmt QbyB Qbcp Qbxz Qby3 Qbk5 Q5T QB9 QbyE Qbfh Qee QbmH Qyq Qar QY QT QU Qav Qh5 Qb0 Qsq Qan QaJ QZ QbD Qap QbV QaF Qf1 QaD QaU QbEM Qcd Qbn QQ Qa6 QbO Qbk Qab Qai Qcr QJ Qac Qaa QN QdC QG Qaz Qi1 Qwc Qbya Qbyg Qbyh Qbyi Qbyk Qbyl Qbyn Qbyo Qbyp Qbys QbxZ Qag QbP QeE QdX Qlw Qbyr Qbxb Qbkt Qbkv Qbyt.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhM3(head:S)cell dir floor packet limit(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,Yi(YaA op)=creation_body second ->reached YA s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->YgiD y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaz after ev rec ->Ybv after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Ycb after bs tx msg fence first ca ->YoH after ev rec ->Yj after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,YaM after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Q after ->Ynj s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->YtP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first after ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->YtP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.
Theorem YhM4 head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->YhM3 head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhM2 head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold YhM2.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit)Gpre.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YhKt s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
pose proof(YhLh s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh0.
destruct(Ygkg s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(YgvQ _ _ ev o Mp Flow Tail)as[Reject|Warm].
- assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
exact(YhJz s _ y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep LivePost(creation_packet_exit u en mid y _ last ev r Me F Out Exit Reject)).
- pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(Ygbs h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Yc3 prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start _ YA M Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h Yc9 Yc8 YG).
{ unfold Yb5;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YgdR h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgdV h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(YhLn s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow(YhLk s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm ltac:(lia)ltac:(lia)Gpost)PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Alive.
destruct(YhLp s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v&Lv&Sv&Gv&ToV&Rec&Handles&Reject&Path&TailR)|Deploy].
{ assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
exact(YhJz s v y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Lv(creation_packet_exit u en mid y v last ev r Me F Out Exit TailR)). }
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ destruct Target as(pm0&addr0&P0&A0&K0&Loc).
destruct Key as(_&pm&Ptr&MsgAt).
pose proof Live as(((_&_&_&Slot) &_&_&Msg&High) &_).
unfold Yj in P0,A0,Slot,Ptr,MsgAt.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
assert(F:Yj pre pm0 32=Yj s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yj in F;rewrite F,A0 in MsgAt;now injection MsgAt as<-. }
pose proof(YhLs s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Checks.
pose proof(YhLu s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead)as Collision.
pose proof(YhLw s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YhM1 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site(Yn _ _ _ _ _ _ LocalHit(Yn _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)as(hit&entry&after&stop&sender&Gaft&ReadA&LiveU&Band&Slots&Held&Tables&St&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
exact(YhLz after y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec St ReadA(creation_packet_exit u en mid y after last ev r Me F Out Exit(YgvO after stop last ev(YgvS after stop ev o Ma Flow RunA)
(YgvN _ _ _ Final)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgVp prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(YgiF _ _ _ _ _ _ _ Out Body(eq_trans Exit Final))
(Yn _ _ _ _ _ _ At0(Yn _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step ReadA Gaft).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YSs _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(YgdX _ _ _(proj1 Me)_ _ Caller).
*unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(YpA s after ev rec _ _(proj2(proj2 Chain)) (proj1(YpS _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End Qbyu.
Module Qbyv.
Import Qcz QdD.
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
Import Qbea QbfC Qbxy Qbn1 QbyF QO1 Qbet QblJ QCd QbVo Qgw Qbg QFy QAn QaV Qah Qm3 QkC Qbf QbyU QbyZ Qwc Qqz QdX QbeV Qbms Qby4 QbcF Qbcl Q0m Qby9 Qbcn Qhe Qby0 Qby1 Qbei QbyA Qbmt QbyB Qbcp Qbxz Qby3 Qbk5 Q5T QB9 QbyE Qbfh Qee QbmH Qyq Qar QY QT QU Qav Qh5 Qb0 Qsq Qan QaJ QZ QbD Qap QbV QaF Qf1 QaD QaU QbEM Qcd Qbn QQ Qa6 QbO Qbk Qab Qai Qcr QJ Qac Qaa QN QdC QG Qaz Qi1 Qlw Qbyu QbwL QbTI Qce.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhM5(head:S)cell dir floor packet stop(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached YA s YfK z/\evaluate(YfK,z)=(Some(panSem.Return v),last) /\
mapped z/\YH ev/\w2n rec+104<=w2n ev/\
w2n m+176<=w2n sp/\w2n sp<=w2n rec/\
Ybh z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\
YiZ z(strlit "csnap"::YfI) /\Ya z(strlit "child_mark")sp/\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca/\
Yj z m 16=panSem.Word sender/\Yj z m 32=panSem.Word ca/\
Ybv z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ycv bs tx msg fence first z sender/\Ycb z bs tx msg fence first ca/\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec/\Yaz a ev rec/\Yaz z ev rec/\
YoH a ev rec/\Yj a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,YaM a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Ynj s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yj z m 152=Yj z ev 168 ->Yj z m 160=Yj z ev 176 ->
(exists e c,Ya5 last e c) ->YtP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->YtP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first last.
Theorem YhM6 head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->
(exists e c,Ya5 t e c) ->YhM5 head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhM3 head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Post Next. unfold YhM3.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step Ra Ga.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
pose proof(Yn _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Entry At))as Ma.
destruct(Yh0P a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YgiO a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(Ygii en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YgwK input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhKY input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
pose proof(YhLW head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz&Replay).
destruct(YeX a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Ygj1 a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
pose proof(YhHj a z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec
Ra(proj1(proj1 Stack)) (proj1 Tz)Ready Fr Lo Gap Hi(proj1(proj1(proj2 Gz)))Replay)as Rz.
destruct(Yghz en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
exact(Y3X bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z y E Rz). }
apply(Y3X bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first last y(eq_trans Back Exit)).
rewrite Done in Eval.
pose proof(Yn _ _ _ _ _ _ Reach(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfI ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
pose proof(proj1(proj2 Fr))as TopEv;change scratchEnd with 2965299200 in TopEv.
refine(Next a z last ev rec ca sender sp m v _ _ _ _ Rz Gz).
2:{ unfold Yj;rewrite(Hi(ev+n2w 168)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact AtA. }
2:{ unfold Yj;rewrite(Hi(ev+n2w 176)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact AtB. }
2:{ destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];[|congruence].
destruct Post as(e&c&S0).
exists e,c;exact(Yqw t last e c(eq_sym(eq_trans(End w Ret)(eq_trans Back Exit)))S0). }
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
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgW a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yi0 a en bs tx msg fence first owns R(YbD _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qbyv.
Module Qbyw.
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
Import QY QT QU QcZ QZ QbD Qap QQ QiZ Qgp Qo1 Qmv QiW Qkl QN Qae Qau Qc7 Qxv QjW QjA Qx9 QJ QC3 Qp7 Qbsv Qby Qcx QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhM7 input ctxt s0 k(s opened entry:S)m ev child cr aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)(Yi guestFn_frame_open)s ->mapped s ->Y8 s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->Ya s(strlit "msg")m ->Ya s(strlit "kind")(n2w 2) ->Yj s m 152=panSem.Word aa ->Yj s m 160=panSem.Word ak ->w2n aa+32<=scratchStart ->w2n ak+32<=scratchStart ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->YH child ->w2n cr+104<=w2n child ->
(forall a,~YI1 cr a ->memory entry a=memory opened a) ->Yj entry child 168=panSem.Word aa/\Yj entry child 176=panSem.Word ak.
Proof.
intros D Site M(hp&fp&sp& (Hp&Fp&Sp) &Ord)Ev Ptr Room Msg Kind AA AK BA BK Open Fr Gap Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&Floor&Low&_).
assert(P:YaK s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
pose proof(YGE s opened ev m fp m _ _ M Ev Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybp s m 120)Open)as CodeRoom.
assert(LA:Yaa(memory s)m 152=aa)by(unfold Yaa;unfold Yj in AA;rewrite AA;reflexivity).
assert(LK:Yaa(memory s)m 160=ak)by(unfold Yaa;unfold Yj in AK;rewrite AK;reflexivity).
destruct(Yd1U input ctxt s0 k s opened m(n2w 2) (ValWord child)hp fp m D Site Kind Msg P Ord(N.le_refl _)Room CodeRoom
ltac:(intros i[-> | ->];[rewrite LA;exact BA|rewrite LK;exact BK])Open)as(c& [= <-] &_& (CA&CK) &_&_).
assert(Above:forall i,i=168 \/i=176 ->Yj entry child i=Yj opened child i).
{ intros i I;apply Keep;intros(j&J&Eq);apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !Above by auto;rewrite !Ybp,CA,CK,LA,LK;auto.
Qed.
End Qbyw.
Module Qbyx.
Import Qcz QdD.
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
Import QFa Qhe QPh Qbk5 Qbk6 QCd Qbmm Qbmj QI1 Qbmi Qee Qb6 Qyq Qbmk Qar QY QT Qc7 Qci QcR QjA Qan QZ Qap QaF Qaj QaD QbG QQ QbS Qab Qai QAZ Qaf QJ Qac Qaa QN QdC QG Qbxe QbyP QbyQ QbyS Qwc Qqz QbxM QdX Q6P Qb8V Qbxg Qbxj Qbxi.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ynj origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhM8 head cell dir floor packet stop parent sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_frame_start)entry ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->Yd8(w2n cr)(globals entry) ->YgX entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->Ycv bs tx msg fence first entry sender ->Ycb entry bs tx msg fence first recipient ->YF origin parent ->YfB origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Y1z start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry ->YJ9 entry bs tx msg ->YhK4 pre bs pl rows n bo arr tx log builder msg fence first final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Parent Packet L0 PL Out BA FL Nib OriginHead Input FP FB Gentry Reads.
pose proof(Yn _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YhKC pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YO0 pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yca entry p _ _ _ _ _ _(Ya4 entry p _ _ _ _ _ E)C)as Key.
pose proof(Ygiw input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgW entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E Gentry)as Gp.
pose proof(YhK2 head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys(Yn _ _ _ _ _ _ Main Pro)Layout Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgW entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A) (or_intror Key)Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as KeepCatalog.
refine(YhK9 pre bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _ Low(YhKA pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Init Reads))Body Flow Cut _).
- change(YgX(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbN _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yi guestFn_move_ether)by(rewrite(Qci.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(Yn _ _ _ _ _ _ At Seen)as Read.
refine(Yfvi input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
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
End Qbyx.
Module Qbyy.
Import Qcz QdD.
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
Import QFa Qbmz Qbn0 QOy QbyG Qbf2 QOz Qbf1 Qbk6 QfM Q6P Qxl QxN Qbfl Qb6 Qblo Qbmh QEP Qag QiZ Qcr Qac Qae Qau Qhe Qbea QbfC Qbxy Qbn1 QbyF QO1 Qbet QblJ Qbk5 QCd Q5T Qee Qyq QbVo Qar QY Qgw QT QU Qb0 Qan QaJ QZ QbD Qap Qbg QbV QFy QaD QQ Qa6 QbO Qab Qai QAn QJ QaV Qah Qaa Qm3 QN QkC QdC QG Qaz Qbf Qaj QRd Qwc QbxM QbyT QdX QoF QbP Qbyv Qbyw QbwL Qbyx Qbxw Qbxg Qbsv QbfS Qqz QbqY Qd6 QaF Qp7 Qcx Qby QbG.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guestAst Yh.
Theorem YhM9 head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycl s ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Ybc boot pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC boot))YaH ->Y1z boot pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhM5 head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_)L0 PL Out BA FL Nib OriginHead Input FP FB.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaO _ _ _ _ Dispatch))as Time.
unfold YhM5.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior)AA AK Post ReadZ Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Ygir YA s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YXH input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YU3 op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YU2 op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Ym7 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya4 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgW z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key YqC ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)QRd.Y5h key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yar _ _ Cl(Yi guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:Ynj s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(YgzX s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al(conj(N.le_refl _)Lim) (eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
assert(Ge0:Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry).
{ refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z entry Mz(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))_ _ _ Gz).
- intros key I0;rewrite G,<-Ge.
refine(Yar key Yd3Y _(Yi guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- rewrite G,<-Ge.
refine(Yar(Yag true)Yd3Y _(Yi guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);vm_compute;reflexivity.
- intros;apply Lower;lia. }
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YhHi z bs pl rows n bo arr tx log builder msg fence first ev ReadZ Ez)as(aa&ak&Linked).
destruct(YhKV z bs pl rows n bo arr tx log builder msg fence first ev aa ak Linked)as(BA0&BK0).
destruct(YhM7 input ctxt s0 k op opened entry m ev child cr(Yaa(memory z)ev 168) (Yaa(memory z)ev 176)D(Yn _ _ _ _ _ _ Site Path)Mop ltac:(change(Y8(Yl op));now rewrite E)ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Ptr)Bound Msg Tag
ltac:(unfold Yj;rewrite Me;exact(eq_trans AA(Ybp z ev 168)))ltac:(unfold Yj;rewrite Me;exact(eq_trans AK(Ybp z ev 176)))BA0 BK0 Open Fc Gap Other)as(AddrA&AddrK).
assert(Mode:Yyw entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D Root(or_introl eq_refl))as Emp.
destruct(YhBD input ctxt s0 k lower entry final child cr out m D Map Root Emp Act C Fc Gap Bottom Link Mode U P TimeE Call)as(Ef&Cf&_&KeepF).
assert(Reads:YqX z entry bs tx msg).
{ destruct(proj1 Tbl)as(p&old0&fresh0&warm0&Lay).
pose proof(proj1 Lay)as Ptr0;unfold Yo in Ptr0,H;rewrite H in Ptr0;injection Ptr0 as<-.
refine(Yh6U z entry bs pl rows n bo arr tx log builder msg fence first hp hp old0 fresh0 warm0 Lay(Hp hp H)
(N.le_refl _) (eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))_).
intros q I;apply Lower;pose proof(Ytc z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q I);lia. }
pose proof(YhM8 z bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop parent sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke E0 Good L0 PL Out BA FL Nib OriginHead Input FP FB Ge0(proj1(Reads(head_reads z bs pl rows n bo arr tx log builder msg fence first ReadZ))))as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(L:forall i,i=168 \/i=176 ->Yj last child i=Yj entry child i).
{ intros i I;destruct(YfTN child cr i Fc Gap I)as(Away&Hi).
unfold Yj;rewrite(f_equal fst End:memory last=memory final).
apply KeepF;first[lia|now right|left;right;exists i;auto|exact Away]. }
refine(YhKW z last bs pl rows n bo arr tx log builder msg fence first ev child cr _(proj1(proj1(proj2 Gz))) (proj2(proj2 Linked))_ _ Fc Bottom Gap(eq_trans(L 168(or_introl eq_refl))AddrA)(eq_trans(L 176(or_intror eq_refl))AddrK)Post).
- refine(YhK6 z bs pl rows n bo arr tx log builder msg fence first final last End _ _ Final).
+rewrite Dl,Df,(YbD _ _ _ _ At);exact(YbD _ _ _ _ Reach).
+rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- unfold YF;now rewrite(f_equal snd End:globals last=globals final).
- now rewrite(f_equal snd End:globals last=globals final).
Qed.
End Qbyy.
Module Qbyz.
Import QlU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QblR Qbuo Qbv8 QfP QbvW QbvE QbvF QbvC QbvB Qoc Qyq Qdb QT Qav QUe Qan FrameIterationWork Qba QcM QaD Qbx Qa1 QQ QaK Qai QaE QJ Qjc Qaa QN QG Qat Qaz QdX Qau.
Import Qar Qlw QbuH QbvZ Qab Qbva QbwK Qa6 QcW QbxL Qp6 QbT3 QgR QoU QbxM QbVo Qbxd Qb83 Q8Y QoT QjN Qbaj QbV Qae Qac QaJ Qcg QbZ Qqz Qbxx QbVs Q6P QbTI Qwc Qbyy Qbyv Qbyu Qbyt Qcr QXS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation lo:=(w2n packet+96).
Lemma YhMA input ctxt s0 k lower sys cut x y kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->mapped head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n(YE bs)+64<=w2n log ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yak bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->lower<=cut ->Y1z start pl ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yra head cut ->Qbx.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YeA bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB x bs pl rows n bo arr tx log buf address msg fence first lo ->Yvp start y bs tx msg fence first ->YbS start y ->evaluate(YU,dec_clock x)=(None,y) ->source_work YI YU(dec_clock x)=Some j ->YhFv YhF4(dec_clock x)y j ->
(YbP(dec_clock x)y j ->YtP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y) ->YtP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.
Proof.
intros D Start main M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt G Ready Layout Logs Sep Bank Run W Case Rest.
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Ma.
destruct(YhGS(dec_clock x)y j Ma Run W Case)as[Finish|(pc&b&u&Pc&Fetch&Price&Kind&Site&Call&End)].
{ exact(Rest Finish). }
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
destruct(YeL x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(proj2(proj2(Earlier x Pr On Lt)))as Joint.
assert(Fund:Yu5 start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,x;exact(conj Le(conj Pr(conj On(conj Lt(conj eq_refl(conj Earlier Past)))))). }
rewrite Start in M,U,P,Sys,Input,Layout,Fund,Nib.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:destruct(classic(w2n b=241 \/w2n b=242))as[Paid|Last].
all:apply(Y3X bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u y End).
3:{ assert(Create:w2n b=240 \/w2n b=245)by lia.
destruct Bank as(ev&rec&tail&root&stack& (St&_) &_).
pose proof(Yn _ _ _ _ _ _ Iter Site)as Hit.
pose proof(Yn _ _ _ _ _ _ Path Hit)as Sub.
pose proof(Ypv _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)as J.
pose proof(Yjj _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)as L.
pose proof(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as H.
assert(Floor:w2n YG<=w2n bs)by lia.
refine(creation_dispatch_reads cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yae guestAst _ s0 D)U P Sys Path Hit Time Fund Floor KeyGap Create Fetch Call After B J(Y76 msg tx x en eq_refl(proj1(proj2 G))) (Ynu bs tx msg fence first x en eq_refl Ready)L H SP PL ltac:(lia)ltac:(lia)BA Bo Nib(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G)_).
refine(YhM4 head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(Ykk input ctxt s0 k sys _ head D Sys Path)SP Bo _).
refine(YhM6 head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(Ykk input ctxt s0 k sys _ head D Sys Path)SP Bo(ex_intro _ ev(ex_intro _ rec(Yqw y u ev rec(eq_sym End)St)))_).
refine(YhM9 head cell dir floor packet stop input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Sys Sub Time Floor SP B After L H _ eq_refl PL O BA Low Nib(Ykk input ctxt s0 k sys _ head D Sys Path)Input Pl Bo).
destruct J as(_& (c&r&a&d&Fr&Lo&Gap&Stack&_) &_).
exists c,r;auto. }
2:{
destruct Bank as(ev&rec&tail&root&stack& (St&_) &_).
exact(YhKX cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yae guestAst _ s0 D)U P Sys Path(Yn _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Paid Fetch Call After B(Ypv _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)
(Y76 msg tx x en eq_refl(proj1(proj2 G))) (Ynu bs tx msg fence first x en eq_refl Ready)
(Yjj _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)
(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)SP eq_refl PL O BA Low Nib Input Pl Bo(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G)
(ex_intro _ ev(ex_intro _ rec(Yqw y u ev rec(eq_sym End)St)))). }
destruct Bank as(ev&rec&tail&root&stack& ((E&R&_) &_) &Nest&Spill&_).
destruct(proj2 Sep ev rec tail(conj E(conj R Spill)))as(owns& (hp&_&_&_&Ptr&Al&Cap&_) &_).
assert(Hp:Yo u hp)by(change(Yo(Yl u)hp);rewrite<-End;exact Ptr).
exact(YhK1(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yae guestAst _ s0 D)U P Sys Path(Yn _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Quiet Fetch Call After B(Ypv _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)
(Y76 msg tx x en eq_refl(proj1(proj2 G))) (Ynu bs tx msg fence first x en eq_refl Ready)
(Yjj _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)SP(ex_intro _ hp(conj Hp(conj Al Cap)))PL Input).
Qed.
End Switch.
End Qbyz.
Module Qbz0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmH QxY QbvB QbRD Q8Y Qgq Qh5 Qn9 QZ QfQ QbV QaF QbO Qbk QwS Qce QeN QN Qa8 Qi1 Qae QoS QbvA.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import QbvD Qbfx Qbwk Qbwj Qqz Qdb QQ QY Qap Qad Qb0 Qcr QXS QjN Qes Qbwl QbS5 Qac Qfa Qhr.
Import Qbwm Qbvd QSf Qbwn Qqn.
Definition YhMB(s t:S):Prop:=forall child rec p r tail,YaM s child rec((p,r)::tail) ->Ya5 t p r/\ Yuw t p r/\Ycu t p r/\YyC t tail/\
exists l,YCH t p r l/\Yj t p 88=panSem.Word l.
Lemma YhMC(start s en z t:S)child top ev rec tail bs tx msg fence first hp:Yvp start s bs tx msg fence first ->YhMB s t ->YaM s child top((ev,rec)::tail) ->Yka s en ->YeA bs tx msg fence first s ->YrF s ->Yo s hp ->w2n msg+176<=scratchStart ->mapped z ->
(Yl t=Yl z \/exists h u,Yl h=Yl z/\
evaluate(YwS,h)=(None,u) /\Yl t=Yl u) ->YIo en z ev rec bs tx msg fence first ->
(return_view z ev rec ->YhIf s z ev hp) ->Yuh t ev rec tail.
Proof.
intros(((c&r&frames&root&stack&Live&Nest&Ch&_) &X) &CR)Next Current(High&_)Read Old Hp Low M End Exit Origin.
destruct(Next child top ev rec tail Current)as(New&Ex&Full&Tail&l&Place&Slot).
pose proof Current as(E&R&Chain).
pose proof(proj1 Live)as(V&C&_);unfold YF in V,E.
rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
pose proof(YlC s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
destruct(X c r _ Current)as((old&_& (_&Tl&_) &_) &_).
pose proof(YhFj s c r _ bs tx msg fence first hp Current Read(CR c r _ Current)Hp)as Below.
inversion Nest as[|root' stack0 p' pr' tl ch rc NP Frc BelowC Gapc];subst.
destruct(YaN _ _ _ NP)as((Fr&Gap&_) &_).
pose proof(proj1 Frc)as Bottom.
assert(St:Ycl t).
{ exists ev,rec;refine(conj Fr(conj _(conj Gap New)));lia. }
destruct(Ygle en z t ev rec bs tx msg fence first Low M St End Exit)as((_&Obs&_) &_).
assert(Post:forall a,YhIb ev rec a ->memory t a=memory z a).
{ intros a Watch.
destruct End as[F|(h&u&H&Run&U)].
- now rewrite(f_equal(@memory 64 _)F:memory t=memory z).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(L:Ya5 u ev rec)by(change(Ya5(Yl u)ev rec);now rewrite<-U).
rewrite(f_equal(@memory 64 _)U:memory t=memory u),<-(f_equal(@memory 64 _)H:memory h=memory z).
exact(proj2(proj2(YhIc h u ev rec Mh Fr Gap L Run))a Watch). }
specialize(Origin(ex_intro _ t(ex_intro _ l(conj Full(conj Slot(conj Place Post)))))).
split;[exact Full|split;[exact Tail|]].
refine(YhGY t ev rec tail _ Full Tail).
refine(YhFk s t ev rec tail hp(proj1(proj1(Old c r _ Current)))_ _ _).
- intros p q I;exact(Below p q(or_intror I)).
- intros p q I.
destruct(YlG _ _ _ _ _ NP p q I)as(Above&Fp).
refine(Y1X s t ev p q _ Fp Above(Tl p q(or_intror I))).
intros a A;rewrite Obs;[apply High;change(w2n Yz)with scratchStart;lia|].
split;[now right|intro Bad;subst a;rewrite Yq in A by(pose proof(w2n_lt ev);lia);lia].
- intros b len Alloc;apply Origin.
exact(proj1(YhIa z t ev rec Fr Full(fun a W=>Post a(or_introl W)))b len Alloc).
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
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qei Q8Z Qgk QY QT QZ Qap QaF QaU QaZ QQ QdH QdZ Qce QJ Qzh Qkz QN Qa8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qqn.
Definition YW6(s t:S)ev:Prop:=
(forall i,i=8 \/i=88 \/i=232 ->Yj t ev i=Yj s ev i) /\
exists sp cap,Yj t ev 16=panSem.Word sp/\Yj t ev 232=panSem.Word cap/\w2n sp<=w2n cap.
Lemma push_slots(s t:S)ev r:mapped s ->YH ev ->YF s ev ->Ygu s ev ->Yiw s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(r,t) ->Yaf r ->
(exists rv,r=Some(panSem.Return rv)) /\globals t=globals s/\YW6 s t ev.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top)Fit Width Run Flow.
unfold Yiw,Ybj in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YPr s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(Full&_);lia. }
destruct(YdhB s t ev base sp cap fp top rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)Low Gap Hi Lo Floor Ordered Top Width Run)as(G&_).
split;[now exists rv|split;[exact G|split]].
- intros i I;unfold Yj;apply(YYG s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
+unfold YlI;rewrite Yq by(pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->|[->| ->]];discriminate Eq.
- destruct(YdAX s t ev base sp cap fp top rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)Low Gap Hi Lo Floor Ordered Top Width Run)as(b&h&c&_&_&_&H&C&L&_).
exists h,c;auto.
Qed.
Lemma YhMD(s t:S)args ev rec r:mapped s ->YH ev ->Ya5 s ev rec ->Yiw s ev ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->r=None/\globals t=globals s/\YW6 s t ev.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YDe s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yi guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
split;[reflexivity|exact(proj2(push_slots en z ev _ M Fr Ev Stack Bank Width Body Logic.I))].
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
destruct(push_slots en z ev _ M Fr Ev Stack Bank Width Body eq_refl)as((rv&Bad) &_);discriminate Bad.
Qed.
End Qbz1.
Module Qbz2.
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
Import Qqn QSf QY Qgq Qh5 QXM QZ QbV QaF QQ QbO Qzt QwS Qai QbDP QH8 Qce QN QG Qa8 QAw.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Lemma YhME {F}(start s y:state 64 F)lower ev rec parent prev rest:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->clock y<=clock s ->YuE start s ->YaM s ev rec((parent,prev)::rest) ->Yd1 s y parent prev ->Ya5 y parent prev ->Yuw y parent prev ->Yuh y parent prev rest ->
(exists l,YCH y parent prev l/\Yj y parent 88=panSem.Word l) ->YuE start y.
Proof.
intros M Base U0 P0 Low Clk((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&L&PB) &X)Chain Obs St Ex Packet(l&Place&Slot).
assert(U:YD QG.entry_call start(lower+1)).
{ intros p s0 f args b ls sh Ok At C Q Time;exact(U0 p s0 f args b ls sh Ok At C Q ltac:(lia)). }
assert(P:YC QG.entry_call start(lower+1)).
{ intros tag a scratch frame At Time;exact(P0 tag a scratch frame At ltac:(lia)). }
pose proof St as(Act&Cur&_).
destruct(X ev rec _ Chain)as((old&_& (_&Tl&_) &_) &_&_&Parked).
destruct Chain as(E&R&Chain).
unfold YF in E,Ec;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
pose proof(YlC _ _ _ _ Sp _ Chain)as Eq;injection Eq as Eq;subst frames.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Sp as[|e r p0 q0 kind msg tl Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0&Ht);injection Ht as<- <- <-.
inversion L as[|r p1 kind1 st1 R8 R16 K1 Launched LP];subst.
assert(Ep:p1=prev).
{ destruct Link as(_&V&_);unfold Yj in*;congruence. }
subst p1.
destruct(YaN _ _ _ NP)as((FrP&GapP&_) &_).
assert(Obs16:forall i,List.In i[16;48;56] ->Yj y prev i=Yj s prev i).
{ intros i I;unfold Yj;apply Obs;apply(Y4Y parent prev prev i GapP(or_introl eq_refl));
[destruct I as[<-|[<-|[<-|[]]]];lia|destruct I as[<-|[<-|[<-|[]]]];discriminate]. }
pose proof(YfG8 start s y lower root stack0 ev rec parent prev rest M Base U P Low N LP Act Cur Obs16)as Rec.
destruct(YVs start s y root stack0 parent prev rest NP SpP LP Clk(fun a A=>Obs a A))as(SpY&LY).
assert(High:forall a,w2n parent+280<=w2n a ->memory y a=memory s a).
{ intros a Hi;apply Obs;split;[right;exact Hi|].
intro Collision;subst a;rewrite Yq in Hi by(pose proof(proj1(proj2 FrP));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(PBy:parked_banks(memory y)rest=true).
{ rewrite(YfFy s y root stack0 parent prev rest NP High).
cbn[parked_banks]in PB;apply andb_true_iff in PB as(_&Ok);exact Ok. }
split.
- exists parent,prev,rest,root,stack0.
exact(conj(conj St(conj Ex Rec))(conj NP(conj SpY(conj LY PBy)))).
- intros q v tail(Q&V&Ch).
unfold YF in Q,Act;rewrite Act in Q;injection Q as<-;rewrite Cur in V;injection V as<-.
pose proof(YlC _ _ _ _ Ch _ SpY)as Eq1;injection Eq1 as ->.
split;[exists l;exact(conj(conj St(conj Ex Rec))(conj Packet(conj Place Slot)))|].
exact(YfSy s y root stack0 parent prev rest NP(fun p b I=>Tl p b(or_intror I))Parked High).
Qed.
End Qbz2.
Module Qbz3.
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
Import Qqn QSf QbrY QbXN Qp6 Qwc Qqz Qbz2 Qbfx QU6 Qdb QY Qhr Qcv QZ QcW FrameIterationWork Qba QbV QaD Qa1 QQ Qzt QwS Qai Qcr Qce Qac QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbz1 Qbfy Q8Z QcZ QRo Qag QJA Qrk QbD QaF Qap Qa8 Qes Qby.
Lemma YhMF(start x en z:S)child rec parent prev kind message rest rv bs pl rows n bo arr tx log buf msg fence first:YuE start x ->YrH x en child rec parent prev kind message rest ->Yka x en ->YCr bs pl rows n bo arr tx log buf msg fence first en ->Ylj en parent prev ->mapped en ->evaluate(Qcv.finish_body,en)=(Some(panSem.Return rv),z) ->YF z parent ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->w2n(Yaa(memory x)rec 48)<=w2n prev ->YW6 en z parent ->Ya5 z parent prev/\Yuw z parent prev/\
exists l,YCH z parent prev l/\Yj z parent 88=panSem.Word l.
Proof.
intros(_&All) (Chain&Link&NZ&Fc&Lo&Gap&Above&Fr&Room&Act&Cur&EnLink)
(High&Keys&_) (_&e&q&p&r&tag&m& (Ev&R& (ew&Empty) &_) &L&_&
(base&old&cap&B&_&C&_&Limit&Bottom&End) &_)
(_&Apart)M Run A Rc Mark(Keep&sp&cap' &H&Cp&Size).
unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-;rewrite Cur in R;injection R as<-.
destruct L as(Eq&_);rewrite(proj1 EnLink)in Eq;injection Eq as<-.
rewrite Keep,C in Cp by auto;injection Cp as<-.
destruct(All child rec _ Chain)as((l0& ((_&_&a&b&E&D&_&_&_&Tag) &_) ) & (l&Place&Slot) &_).
unfold YF in E;rewrite(proj1 Chain)in E;injection E as<-;rewrite(proj1(proj2 Chain))in D;injection D as<-.
destruct Tag as[Bad|Valid];[rewrite(proj1(proj2(proj2 Link)))in Bad;injection Bad as Eq;contradiction|].
destruct(Ye0k _ _ Valid)as(_&_&Low&Ordered&_).
destruct(YgA2 en z rec rv(proj1 M)Cur Run)as(Fp&Top).
assert(Word:forall i,i<=56 ->Yaa(memory en)rec i=Yaa(memory x)rec i).
{ intros i Sm;unfold Yaa;rewrite High;[reflexivity|].
change(w2n Yz)with scratchStart;rewrite Yq by(pose proof(w2n_lt child);lia);lia. }
rewrite Word in Fp,Top by lia.
assert(Bz:Yj z parent 8=panSem.Word base)by(rewrite Keep by auto;exact B).
assert(Cz:Yj z parent 232=panSem.Word cap)by(rewrite Keep by auto;exact C).
split.
- split;[exact A|split;[exact Rc|split]].
+exists ew;rewrite(Yar _ _ empty_key_call_graph(Qcv.finish_body,en)(proj1 M)eq_refl _ _ Run);exact Empty.
+exists base,sp,cap,(Yaa(memory x)rec 56),(Yaa(memory x)rec 48).
refine(conj Bz(conj H(conj Cz(conj Size(conj Limit(conj Bottom(conj End(conj Top(conj Fp(conj Low(conj Ordered _)))))))))));lia.
- split.
+exists base,cap,(Yaa(memory x)rec 48);exact(conj Bz(conj Cz(conj Top(conj Mark(Apart base cap B C))))).
+assert(Q:forall i,i=8 \/i=88 \/i=232 ->Yj z parent i=Yj x parent i).
{ intros i I;rewrite Keep by exact I;unfold Yj;apply High;change(w2n Yz)with scratchStart.
pose proof(proj1 Fr);pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in*.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists l;split;[intros b c;rewrite !Q by auto;apply Place|rewrite Q by auto;exact Slot].
Qed.
End Qbz3.
Module Qbz4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG1 Qbfx QU6 Qcv QZ QfQ QaF QQ QbO Qbk Qzt Qkk QpD QN Qaq Qa8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhMG(s t:S)p:Prop:=forall b len,Yev s p b len ->forall a,YB b len a ->memory t a=memory s a.
Lemma YhMH(start x en z:S)child rec parent prev rest kind message bs tx msg fence first rv:YuE start x ->YrH x en child rec parent prev kind message rest ->mapped en ->evaluate(Qcv.finish_body,en)=(Some(panSem.Return rv),z) ->YIo en z parent prev bs tx msg fence first ->YyC en((parent,prev)::rest) ->
(forall p r,List.In(p,r)rest ->YhMG en z p) ->YyC z rest.
Proof.
intros((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_) &_) ((E&R&Chain) &_)M Run Exit Packets Keep.
unfold YF in Ec,E;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
pose proof(YlC _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
pose proof(Packets parent prev(or_introl eq_refl))as(tab&keys&nodes&ord&cap&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
refine(YfAU en z root stack0 parent prev rest hp NP(fun p r I=>Packets p r(or_intror I))H(proj1(evaluate_invariants _ _ _ _ Run))_ _(fun p r b len I=>Keep p r I b len)).
- intros low A.
refine(YVC Qcv.finish_body en z low _(proj1 M)_ _ _ A Run Logic.I);vm_compute;reflexivity.
- intros a Above;apply(proj1(proj2(proj2 Exit))).
split;[now right|];intro Eq;subst a.
destruct(YaN _ _ _ NP)as((_&Gap&_) &_).
rewrite Yq in Above by(pose proof(w2n_lt parent);lia);lia.
Qed.
End Qbz4.
