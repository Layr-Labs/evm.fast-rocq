From Candidate Require Import ProofBatch0054 ProofBatch0085 ProofBatch0102 ProofBatch0093 ProofBatch0090 ProofBatch0094 ProofBatch0073 ProofBatch0019 ProofBatch0063 ProofBatch0069 ProofBatch0055 ProofBatch0000 ProofBatch0040 ProofBatch0011 ProofBatch0003 ProofBatch0080 ProofBatch0109 ProofBatch0096 ProofBatch0111 ProofBatch0100 ProofBatch0098 ProofBatch0034 ProofBatch0014 ProofBatch0036 ProofBatch0082 ProofBatch0081 ProofBatch0021 ProofBatch0004 ProofBatch0024 ProofBatch0039 ProofBatch0058 ProofBatch0007 ProofBatch0002 ProofBatch0018 ProofBatch0013 ProofBatch0047 ProofBatch0046 ProofBatch0108 ProofBatch0092 ProofBatch0103 ProofBatch0097 ProofBatch0095 ProofBatch0006 ProofBatch0067 ProofBatch0023 ProofBatch0001 ProofBatch0035 ProofBatch0066 ProofBatch0084 ProofBatch0062 ProofBatch0099 ProofBatch0089 ProofBatch0065 ProofBatch0091 ProofBatch0086 ProofBatch0071 ProofBatch0077 ProofBatch0075 ProofBatch0056 ProofBatch0044 ProofBatch0105 ProofBatch0057 ProofBatch0079 ProofBatch0053 ProofBatch0070 ProofBatch0068 ProofBatch0051 ProofBatch0012 ProofBatch0028 ProofBatch0045 ProofBatch0076 ProofBatch0074 ProofBatch0059 ProofBatch0025 ProofBatch0010 ProofBatch0060 ProofBatch0037 ProofBatch0020 ProofBatch0088 ProofBatch0104 ProofBatch0052 ProofBatch0087 ProofBatch0009 ProofBatch0072 ProofBatch0078 ProofBatch0049 ProofBatch0038 ProofBatch0029 ProofBatch0032 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0022 ProofBatch0005 ProofBatch0041 ProofBatch0026 ProofBatch0008 ProofBatch0064 ProofBatch0030 ProofBatch0061 ProofBatch0031 ProofBatch0033.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
Module Qc3n.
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
Import QaC QcC Qbl2 Qyx QC8 QFh Qat QvH QaE Qm4 QlE Qey Qog Qbi QN Qar Qae Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
Lemma YhRT {F}(start x z:state 64 F)hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in Yn x hp ->Yn z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->memaddrs z=memaddrs x ->be z=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall ws item,Yaz x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep(ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows).
pose proof(Keep ws item(proj1 Cache))as Mem.
destruct(Ylq x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&_).
pose proof(Yde x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Low End;apply Mem;lia.
- pose proof Cache as((h&H&_&_&Base&Ready) &Clear&Buf&_).
pose proof(Yde x hp h P H)as E;subst h.
split.
+exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(YiR x z hp stop ws item Ready(proj1 Span) (Keys(strlit "ws")ltac:(cbn;tauto))D B0 _).
intros b len a R C.
destruct(YlB x hp ws item Base Ready b len R)as(_&_&End).
unfold YA in C.
apply Mem;[|lia].
destruct R as[(-> &_)|Seg];[lia|].
destruct Ready as(_&_&_&Fit&Re).
pose proof(YtS x hp item Re b len Seg);lia.
+refine(conj Clear(conj Buf _)).
destruct Cache as(_&_&_&q&o&f&w&L&Sep).
pose proof(Yde x hp q P(proj1 L))as E;subst q.
exists stop,o,f,w;split;[|exact Sep].
refine(YrP x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop o f w L T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(YJf x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A);lia|exact(YtT x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)].
- pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
refine(YgsY x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm items Rows Lay After D B0 _ Bs Ts _(ex_intro _ stop(conj T(conj Al Span)))).
+intros k I;apply Keys;cbn in I|-*;tauto.
+pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[Tx|[M|(r&b&len&I&Seg&Cell)]]]|J];apply Mem;try solve[unfold YA in*;lia].
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep);destruct(YcF x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb&_&End);assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity);pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;unfold YA in Cell;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qc3n.
Module Qc3o.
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
Import QnS Qb8T Qbyo Qc3m QaI Qbd.
Import Qbdo Qbdn QbdZ QbwO QbdA Q4j Qnf Q7r QbYw QbdC QbwP QbnF Qbda Qbdb QbwQ Qbfw Qbg3 QGb QYz QbYn Q8M Qbbk QbwR QTq QC8 QbWV Qbmj Qbm9 QbwS QbdV Qbdk Qat QZ QT QbZ Qan QaF FrameIterationWork Qbj QbR QaG QfE QyX QaE Qn2 QQ QbF Qac Qh3 Qai QJ Qab QY QN QG Qay.
Import Qc3n Qbmw Qbn6 Qbeg QQ7 Qfk QaW Qad Qae.
Import alignment.
Import Parameters.
Import QbTl Qbmu.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhRU op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yr6 msg tx s ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl -> (exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)Layout SP(stop&Hstop&Al&Lim).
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
intros h y r Hit Eq Run Flow End.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YhRS s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h y(Yax op)r ev rec kb D Root(reached_trans _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))_).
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
pose proof(Ygwb en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(w&q&items&_&PW&_&_&Cache&_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yn en top)by(unfold Yn;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yn mid stop).
{ change(Yn(Yl mid)stop);rewrite<-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Ygeb en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
refine(YhRT start pre mid top stop bs pl rows n bo arr tx log buf address msg fence first lo kb Htop Hz Al(conj Growth Lim)_ _ _ Before After _ LayoutPre).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- intros ws item Live a0 Above Below.
destruct(live_cache_unique pre w q ws item(proj1 Cache)Live)as(-> & ->).
destruct Live as(_&_&_&_&_&World&_).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ygwu input ctxt s0 k op h en mid ev rec tail root stack w top D GlobalHit Op Reach Entry World ltac:(lia)He HighTop a0 Above Below).
Qed.
End Qc3o.
Module Qc3p.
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
Import QcC Qbdn QnS Qhb Qb8T QQ7 Qbyo Q4j Qbdx Qyx Qbdv Q7r QbcD QFp Qc28 QQx Qbdu Qbfy Qbg6 Qbfw QbnU QGQ Qbg8 QbgA QbYn QC8 Qbdk Qr2 QFh Qat QT QbZ Qan QaF Qbj QbR QaG QfE QyX QaE Qn2 Qbm Qmf QQ QaI Qbd Qac Qai QJ QaW Qab Qaj QY QN QG Qay Qas Qbkl QbWZ Qfk QbnT QHo QbTl Qbmu.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhRV op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yr6 msg tx s ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)Layout Good SP.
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
pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykx s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkL bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(YhOE s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout Init Seed Target _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre.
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
pose proof(proj1 Prefix)as PreCache.
destruct(Ylq pre ws bs item PreCache Placed)as(Bottom&Ceiling).
pose proof(YpV pre en ws item PreCache Same De Be)as(hp1&_&_&_&BaseWs&Name&_).
assert(BaseLow:sourceBase<=w2n bs)by lia.
destruct(YgxZ pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws sys input ctxt s0 k lower en mid ev rec tail root stack D U P Root AtEn Bottom Ceiling Work(proj1 Work)Name Same De Be Clock BaseLow Tables Journal Keys Entry Dt Bt)as(Ready&Band).
assert(PlacedMid:Ych mid ws bs).
{ apply(Yhn pre mid ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros q Low Top;apply Band;lia. }
assert(Initial:Yn4 s pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros w q list0 P0 G0 F0 C0;exact(conj(proj1(proj2 Ok)list0 F0)(proj2(proj2 Ok)w q kb C0)). }
pose proof(YgxR pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(YgxY pre bs pl rows n bo arr tx log s buf address lo kb msg fence first sys input ctxt s0 k lower en mid rec D U P Root AtEn Before After SP Layout Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt)as Last.
destruct(Y9A s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good E)as(w&q&list0&P0&G0&F0&C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid&CacheMid).
destruct(live_cache_unique pre ws item w q PreCache(proj1(proj2(Initial w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;exact(conj Work(conj PW(conj PlacedMid(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
Qed.
End Qc3p.
Module Qc3q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QnS Qy7 Qzw QbhK Qbfw QbkB QC8 Qat QT QZy Qan Qy9 Qcq QaF QaG QaE Qn2 QQ QaI Qai QJ QY QN QG Qay Qd2.
Import Qb9 QbTl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem YhRW input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->G t/\Ycp t/\Live t/\storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Target Layout.
destruct(YYo start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yh4 s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzc in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybs s ev 32)A). }
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&SlotSafe&Account).
destruct(Ygqp input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path) (or_intror Early)PL KeyGap After O BA Low Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(Gt&StackT&RowsT&Pt&next&Ct&GapT&LocT&Carry).
split;[exact Gt|split;[exists ev,rec;auto|split]].
- destruct RowsT as(prior& (rn&State) &Bound);exists prior;split;[exists rn,items;exact State|exact Bound].
- exists ws,next,items;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT RowsT)))))).
Qed.
End Qc3q.
Module Qc3r.
Import Qm0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QnS QbkL Qbkf Qbbt Qy7 Qzw QbhK Qbfw QbZf QC8 Qat QT QZy Qan Qy9 Qcq QaF Qaa QaG QaE Qn2 QQ QaI Qai QJ QY QN QG Qay Qd2.
Import Qb9 QbTl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem YhRX input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->G t/\Ycp t/\Live t/\storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Target Layout.
pose proof(Yj3 input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(YYo start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yh4 s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzc in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybs s ev 32)A). }
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&SlotSafe&Account).
destruct(YkJ s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_&_&_&Lev&_).
assert(Off112:YL3 ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(proj2(proj2(proj1 Ix)))as Reads.
pose proof(proj1(proj2 Target))as Marks.
destruct(proj1 Target ev E)as(pm&addr&Ep&Ec&K&Place).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
destruct K as[K0|K0].
- destruct(Ygrj input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache items(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead(ex_intro _ driver Path)Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep Rows Before Fetch Call Off112 ltac:(lia)Lev)as(Gt&StackT&new&RowsT&Pt&next&Ct&GapT&LocT&Carry).
split;[exact Gt|split;[exists ev,rec;auto|split]].
+destruct RowsT as(prior& (rn&State) &Bound);exists prior;split;[exists rn,new;exact State|exact Bound].
+exists ws,next,new;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT RowsT)))))).
- destruct(Ygr7 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache items(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path)Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep Rows Before Fetch Call Off112 ltac:(lia)Lev)as(Gt&StackT&new&RowsT&Pt&next&Ct&GapT&LocT&Carry).
split;[exact Gt|split;[exists ev,rec;auto|split]].
+destruct RowsT as(prior& (rn&State) &Bound);exists prior;split;[exists rn,new;exact State|exact Bound].
+exists ws,next,new;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT RowsT)))))).
Qed.
End Qc3r.
Module Qc3s.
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
Import QnS Qbkl QblH Qb8T QbWZ Qbfw QC8 Qat QT Qan QaF QaG QyX QaE Qn2 QQ QaI Qai QJ QY QN QG Qbr3 Qbqx QbTl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhRY input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yr6 msg tx s ->YeW bs tx msg fence first s ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.
refine(Yh3o input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good _ Layout).
destruct Read as(Loc&Marks&_).
destruct(YYo start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
exact(Yh3w s bs pl rows n bo arr tx log buf address msg fence first lo kb input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))) (Loc ev E)Order Fetch Call).
Qed.
End Qc3s.
Module Qc3t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import QjC QXI QbVo QbFW Qlt Q9p QbNF QFe QZY Qjn QgW QbVt Qhb Qyx QGC Qbh5 QdU QbmZ Qbk4 Qbk5 QbgM Q6E QFt QFh QZ QT QkL Qan Qvk Qaa Qah Qql QaE Qgy QaU QsP QdI QdN QQ QwS Qa9 QbF Qe8 Qac Qai QJ QaW Qb0 QY QN QkG QG QKH QdS Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem YhRZ input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ycv bs tx msg fence first h target ->Yb6 h tx ->Ya5 start ws ->let P:=fun s=>Ych s ws bs/\YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first/\ YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\ Yfk h s bs tx msg fence first/\rj_inv h ev rec tail l bs tx msg fence first s/\ YeT s bs pl rows n bo arr tx log builder msg fence first/\ exists a b,Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(_&_&_&_&J0&Ix0&_).
refine(Ygl5 body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&_&_&_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Placed&Cc&Rows&Rec&J&Ix&a&b&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(YoJ x y ws bs F Placed)|].
split;[exact(YcT x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
split;[exact(YcW x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Rows)|].
split;[exact(Yvk h x y _ _ _ _ _ F Rec)|].
exact(conj(YjV x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkF x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (ex_intro _ a(ex_intro _ b(proj2(Yhw x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx(Placed&Cc&Rows&Rec&J&Ix&a&b&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split.
{ apply(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Placed).
destruct(Yt1 stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_&_&Keep).
pose proof Cc as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Keep;change(w2n Yy)with scratchStart in Max;lia. }
split;[exact(Yfur ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
split;[exact(Yfe0 stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr St Call Flow Before After Rows)|].
split;[exact(YgLb stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(Yt5 x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(YrG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (ex_intro _ a(ex_intro _ b(proj2(Ytd stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))))).
- intros en z v Site(mid&Fee&Eq)Key(Placed&Cc&Rows&Rec&J&Ix&a&b&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yfo en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
destruct TK as[Sep|TK].
{ assert(Mode:Yec en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(YpH en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygl en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split;[exact(YgJX input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys Visit U V Get(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Key Cc Placed)|].
split;[exact(Yfup input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys Visit U V Get(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Key Cc)|].
split;[exact(YgJf input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor Before After target Kp Kb Key Rows)|].
destruct(Y84 input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg&High).
split;[exact(YqH h en z _ _ _ _ _ Rec Reg)|].
split;[exact(YPn input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)|].
destruct(YfYj input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get)as(I&Lz).
split;[exact I|now exists a,b]. }
assert(FieldsE:Yb6 en tx).
{ apply(Yh7 h en tx Fields).
intros spec I;pose proof(YC9 spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp&_&_&_&_&_&Max&_&Tf&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max.
unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Yt1 YsX h mid ev rec 2%nat None eq_refl(path_mapped _ _ _ _ M Root)Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YTI h en bs tx msg fence first target Rec TK)as KeyE.
destruct(YlT en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(YgiV input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)as(Iz&Linked&_&Protected&Pass&Marks&Words).
pose proof(Ygl4 en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
split.
{ destruct(Ylq en ws bs item(proj1 Cc)Placed)as(Bottom&Ceiling).
apply(Yhn en z ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Placed).
intros q W BoundQ.
exact(YgvX input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target v D M Sys Visit U V Bottom Ceiling(proj1 L)Work Floor Kp Kb Key Get ltac:(lia)q ltac:(lia)BoundQ). }
split;[exact(Ygqe input ctxt s0 k lower sys en z ws item kb bs pl rows n bo arr tx log builder msg fence first target v D M Sys Visit U V Cc Work Floor Kp Kb Key Get ltac:(lia))|].
split;[exact(Ygqf input ctxt s0 k lower sys en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items target v D M Sys Visit U V Rows Before After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(YqH h en z _ _ _ _ _ Rec _);intros owns O;exists owns;exact(conj(Pass owns O)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End Qc3t.
Module Qc3u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qlt Q9p QFe Qjn Qhb Qyx Qc3t QdU QbNG QbVq QFt QZ QT Qan Qvk QaF Qah QaE QaU QsP QdI QQ Qa9 QbF Qe8 Qac Qai Qcp QJ Qb0 Qab QY QN QG QdS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem YhRa input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->Ycv bs tx msg fence first s target ->Yb6 s tx ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeT s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ya5 start ws ->Ych s ws bs ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) -> (Ych t ws bs/\YbQ t ws item kb bs pl rows n bo arr tx log builder msg fence first) /\ YbK t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Lo J Ix L Work Placed Prefix Rows Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Both:forall h y r,reached main sys(Yh guestFn_op_selfbalance)h ->Yl h=Yl s ->evaluate(Yh guestFn_op_selfbalance,h)=(r,y) ->Yah r ->Ya6 y ev rec/\(Ych y ws bs/\YbQ y ws item kb bs pl rows n bo arr tx log builder msg fence first) /\ YbK y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{
intros h y r Site Eq Run Good.
destruct(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) & (_&Lh) &Ih).
pose proof(YcW s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yj h ev 112=Word cm)by(unfold Yj;rewrite Mem;exact C).
assert(Th:Yj h cm 32=Word target)by(unfold Yj;rewrite Mem;exact Target).
assert(RegH:Yfk s h bs tx msg fence first).
{ refine(Yvk s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:Yb6 h tx).
{ apply(Yh7 s h tx Fields);intros;unfold Yj;now rewrite Mem. }
pose proof(YcT s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Cache.
assert(Id:Yfk h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(YhRZ input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items ws item kb D Sys Site U V Time Floor Order Before After N Lim Ch Th(Ymg bs tx msg fence first s h target RegH TK)FieldsH Work(conj(YoJ s h ws bs Eq Placed)(conj Cache(conj Bh(conj Id(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh))))))))Run Good)as(Py&Cy&By&_&Jy&_).
exact(conj(proj1(proj1(proj1 Jy)))(conj(conj Py Cy)By)). }
split.
- refine(YgJZ main sys s t 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)At Fetch Ms Fr Lo Gap _ Call).
intros h y r S E R G;destruct(Both h y r S E R G)as(A&C0&_);exact(conj A C0).
- refine(Yfuw main sys s t root stack ev rec tail 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items(or_introl eq_refl)At Fetch Ms N Lo Before After _ Call).
intros h y r S E R G;destruct(Both h y r S E R G)as(A&_&B);exact(conj B A).
Qed.
End Qc3u.
Module Qc3v.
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
Import QnS Qb8T Qbfw Qc3u QC8 Qat QT Qan QaF QaG QyX QaE Qn2 QQ QaI Qbd Qai QJ QY QN QG QbTl.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhRb input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yr6 msg tx s ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint(_&Fields) (Ready&_) (ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live).
destruct(YYo start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(Ready ev E)as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
destruct(YhRa input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo L0 ws item kb D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Work Placed Prefix Live Fetch Call)as((Pt&Ct) &Rows).
exists ws,item,L0;exact(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Gap0 Rows)))))).
Qed.
End Qc3v.
Module Qc3w.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qau Qbh QbC Qa0 QcJ Qar Qfq Qae QaL QaT Qa7 QQ QT QJ QZ QaP QbW Qks Qeh Qbi Qiq Qdr Qbk QbA Qde Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qiq QQ QbC Qab QJ QaL Qar Qae.
Open Scope N_scope.
Import Qbi Qbh Qbk QbA Qde Qa0 Qa7 QkZ QHM.
Definition YhRc {F}(s:state 64 F)hp bs tx dir parts records zones members index b len:= (b=bs/\len=80) \/(b=tx/\len=72) \/(exists r,List.In r members/\YV r b len) \/YeE s hp dir parts records zones b len \/YV index b len.
Theorem YhRd {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp packet bytes:mapped s ->Yn s hp ->w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->Yzq s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->exists parts records zones old fresh index,let members:=old++fresh in let reg:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in YcV s hp dir parts records zones/\ List.Forall2(YaU s bs)(block_rows++[YaJ])old/\List.Forall2(YaU s tx)tx_rows fresh/\ Ydc s hp reg members/\FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq index)) /\YaC s hp index/\ forall(t:state 64 F)top,Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->memaddrs t=memaddrs s ->be t=be s -> (forall b len a,YhRc s hp bs tx dir parts records zones members index b len ->YA b len a ->memory t a=memory s a) ->Yzq t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Ptr Before TxEnd(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&DirAway&IndexAway).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
set(reg:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
exists parts,records,zones,old,fresh,index;cbn zeta;refine(conj Dir(conj B(conj T(conj Group(conj Name(conj Ready _)))))).
intros t top Stop Grow Accounts K Dom Byte Write.
assert(BsRead:forall a,YA bs 80 a ->memory t a=memory s a)by(intros;apply(Write bs 80);[left;auto|assumption]).
assert(TxRead:forall a,YA tx 72 a ->memory t a=memory s a)by(intros;apply(Write tx 72);[right;left;auto|assumption]).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a)by(intros r I b len a Seg W;apply(Write b len);[right;right;left;exists r;auto|exact W]).
assert(Parts:forall b len,YeE s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a)by(intros b len Part a W;apply(Write b len);[right;right;right;left;exact Part|exact W]).
assert(Ix:YaC t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Wd;apply(Write b len);[right;right;right;right;exact Seg|exact Wd]. }
pose proof(Yp0 s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact BsRead]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact TxRead]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(Yls s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply TxRead;unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[intros b len Q;apply DirAway;exact(YwD s t hp top dir parts parts records zones Dir Parts b len Q)|exact IndexAway].
Qed.
End Qc3w.
Module Qc3x.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qg0 Qau Qa7 Qar Qae Qaa QcJ QbC Qa0 Qde QbA QaT Qbk QZ QQ QJ Qab QU QT Qo9.
Open Scope N_scope.
Import Qju QlK Q5K Qdr QbW QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaQ QaL QaC QHM QbS QIN QkZ QpU QeJ QeW QI0 QYd Qb4A.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem YhRe {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src key value ret:let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->YZ s bs tx msg fence first owns ->Yzq s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaJ]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->Yiz s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yzq t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet).
Proof.
intros regular owns M(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&DirGap&IndexGap)Bin Tin Sizes D S Row Dst Key Value Run.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhR s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/YV index b len).
assert(WithIndex:Ydc s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L&W&Wide&Live);exact(YhH _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybo s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybo s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh))(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
assert(Iother:List.In other(old++fresh))by(apply in_or_app;right;rewrite FreshEq;apply in_elt).
destruct(YeFx s hp extended peers item other key(proj1(proj1 Group other Iother))Peer ltac:(congruence)ltac:(congruence))as(Fit&Query).
destruct(Yeoj s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YBZ s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YwV parts hp top)in*.
set(new:=YdN item arrays)in*.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YBZ t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl O))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoE s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoE s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaC t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YV8 t bs _ pre item post arrays);rewrite<-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-Slot;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y0P s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**destruct Regions as(B&T&C&K&S0).
assert(Ext:forall b len,YcI parts records zones b len ->YcI more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[intros b len Q;apply DirGap;exact(YwD s t hp top directory parts more records zones Dir(fun p k V x C=>ReadCells p k x V C)b len Q)|exact IndexGap].
Qed.
End Qc3x.
Module Qc3y.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 QbC Qa0 Qde QaT Qbk QZ QQ QJ Qab QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaC QbS Qawe Qawg Qawa QVW QUW QfD QI0 QYd Qc3x.
Theorem YhRf {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src key value rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOd bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped s ->Inv s ->Yj s bs 32=Word dst ->Yj s tx 32=Word src ->Yiz s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->Inv t/\forall a,Ygt pl bo a ->memory t a=memory s a.
Proof.
intros owns Inv M[G Cat]D S Row T K V Run.
set(br:=Build_record_table 32 20 24 32);set(tr:=Build_record_table 32 20 24 8).
assert(B:List.In br(block_rows++[YaJ]))by(apply in_or_app;left;unfold br;cbn[block_rows List.In];tauto).
assert(Tr:List.In tr tx_rows)by(unfold tr;cbn[tx_rows List.In];tauto).
destruct(YemJ s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M G Cat B Tr eq_refl D S Row T K V Run)as(N&Keep).
split;[split;[exact N|exact(YhRe s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M G Cat B Tr eq_refl D S Row T K V Run)]|].
clear B. destruct G as(hp&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(P:Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(B:Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl P))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl B)))).
intros a Fld;apply(YeEn s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Fld].
intros b len x R W;exact(Keep b len x(or_introl(or_introl(or_introl R)))W).
Qed.
End Qc3y.
Module Qc3z.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qar Qaa Qa0 Qde QaT Qbk QZ QQ QJ Qab QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaC QbS Qawe Qawg Qawa QVW QUW QI0 QYd Qc3x Qc3y Qawj QaEe QaQ.
Definition YhRg {F}(s:state 64 F)bs tx dst src:=Yj s bs 32=Word dst/\Yj s tx 32=Word src.
Lemma YhRh {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src key value rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOd bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped s ->Inv s ->YhRg s bs tx dst src ->Yiz s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->YhRg t bs tx dst src.
Proof.
intros owns Inv M[G Cat] (D&S)Row T K V Run.
set(br:=Build_record_table 32 20 24 32);set(tr:=Build_record_table 32 20 24 8).
assert(B:List.In br(block_rows++[YaJ]))by(apply in_or_app;left;unfold br;cbn[block_rows List.In];tauto).
assert(Tr:List.In tr tx_rows)by(unfold tr;cbn[tx_rows List.In];tauto).
destruct(YemJ s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M G Cat B Tr eq_refl D S Row T K V Run)as(_&Keep).
destruct G as(h&os&fs&ws&H&A&Fit&BL&TL&MF&Fst&Limit&_).
assert(BO:owns bs 80)by(left;left;left;left;auto).
assert(TO:owns tx 72)by(left;left;right;auto).
split;unfold Yj;[rewrite(Keep bs 80 _ BO);[exact D|]|rewrite(Keep tx 72 _ TO);[exact S|]];unfold YA;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma YhRi {F}(s t:state 64 F)bs tx msg fence first owns dst src rv:mapped s ->YZ s bs tx msg fence first owns ->YhRg s bs tx dst src ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return rv),t) ->YhRg t bs tx dst src.
Proof.
intros M(h&os&fs&ws&H&A&Fit&BL&TL&MF&Fst&Limit&_) (D&S)Run.
pose proof(YbnB s t h rv M H Fit Run)as Keep.
split;unfold Yj;rewrite Keep;try assumption;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
End Qc3z.
Module Qc40.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qau Qbh QbC Qa0 Qar Qfq Qae QaL QaC QaT Qa7 QQ QT QJ QZ QaP QbW Qeh Qbi Qiq Qdr Qbk Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT Qaa Qiq QQ QbC Qab QJ QaL Qar Qae Qad.
Open Scope N_scope.
Import Qbh Qbk Qa0 Qa7 QkZ Qc3w QVq Qc3z Qawa QpU Qbi QbS QfD.
Definition YhRj {F}(s:state 64 F)hp owns members dir parts records zones ix b len:=YnK owns members b len \/YeE s hp dir parts records zones b len \/YV ix b len.
Theorem YhRk {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src:let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOd bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in mapped s ->Inv s ->YhRg s bs tx dst src ->exists hp old fresh warm parts records zones ix,let members:=(old++fresh)++warm in let reads:=YhRj s hp owns members dir parts records zones ix in Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\YcV s hp dir parts records zones/\ List.Forall2(YaU s bs)(block_rows++[YaJ])old/\List.Forall2(YaU s tx)tx_rows fresh/\ List.Forall2(YaU s msg)message_access_rows warm/\Ydc s hp owns members/\ FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) /\YaC s hp ix/\ (forall b len,reads b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\ forall(t:state 64 F)top,Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall b len a,reads b len ->YA b len a ->memory t a=memory s a) -> (Inv t/\YhRg t bs tx dst src) /\forall a,Ygt pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv Map[G C] (Ds&Ss).
pose proof G as(hp&os&fs&ws&H&A&Fit&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
destruct(YAc s bs tx msg fence first hp owns G H)as(old&fresh&warm&B&T&Warm&RG&Runtime).
destruct(YhRd s bs pl rows n bo arr tx log buf cell dir floor hp packet bytes Map H ltac:(lia)ltac:(lia)C)as(parts&records&zones&os' &fs' &ix&Dir&CB&CT&CG&Name&Ready&Catalog).
assert(O:os'=old).
{ apply(YhR s hp hp bs _ _ _ CB B);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fs'=fresh).
{ apply(YhR s hp hp tx _ _ _ CT T);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os' fs';exists hp,old,fresh,warm,parts,records,zones,ix;cbn zeta.
refine(conj H(conj A(conj Fit(conj Dir(conj B(conj T(conj Warm(conj RG(conj Name(conj Ready(conj _ _))))))))))).
- intros b len[[Owned|(r&I&Seg)]|[Piece|Ix]].
+exact(Bounds b len Owned).
+destruct(proj1(proj1 RG r I))as(Base&Width&Wide&Live);exact(YcF s hp _ _ _ _ Live Base Wide b len Seg).
+exact(YnP s hp dir parts records zones Dir b len Piece).
+destruct Ready as(Base&Width&Wide&Live);exact(YhH _ _ _ _ _ _ Live Base Wide b len Ix).
- intros t top P Al Span Globals Dom Byte Keep.
assert(Out:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)by(intros b len a O Wd;exact(Keep b len a(or_introl(or_introl O))Wd)).
assert(BO:owns bs 80)by(left;left;left;left;auto).
assert(TO:owns tx 72)by(left;left;right;auto).
assert(Next:Inv t).
{ split.
- apply(Runtime t top P Al Span(Globals _ ltac:(cbn;tauto))(Globals(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[B0|[T0|[M0|(r&b&len&I&Seg&Wd)]]].
+exact(Out bs 80 a BO B0).
+exact(Out tx 72 a TO T0).
+apply(Out fence(w2n first-w2n fence)a);[left;right;auto|unfold YA in*;lia].
+exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj I Seg))))Wd).
- apply(Catalog t top P(proj1 Span)(Globals(strlit "bal_accounts")ltac:(cbn;tauto))(Globals(Yaf false)ltac:(cbn;tauto))Dom Byte).
intros b len a[(-> & ->)|[(-> & ->)|[(r&I&Seg)|[Piece|Ix]]]]Wd.
+exact(Out bs 80 a BO Wd).
+exact(Out tx 72 a TO Wd).
+exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj(in_or_app _ _ _(or_introl I))Seg))))Wd).
+exact(Keep b len a(or_intror(or_introl Piece))Wd).
+exact(Keep b len a(or_intror(or_intror Ix))Wd). }
split;[split;[exact Next|split;unfold Yj;[rewrite(Out bs 80 _ BO);[exact Ds|]|rewrite(Out tx 72 _ TO);[exact Ss|]];unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]|].
assert(PO:Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(BB:Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl PO))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl BB)))).
intros a Field;apply(YeEn s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Field].
intros b len x R Wd;exact(Out b len x(or_introl(or_introl(or_introl R)))Wd).
Qed.
End Qc40.
Module Qc41.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qau Qar Qfq Qae QaL QaT Qa7 QU QQ QT Qaf QJ QaP QbW Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QU Qiq QQ Qab QJ QaL Qar Qae Qad.
Open Scope N_scope.
Import Qa7 QkZ QfD Qag Q2q QIN Q7V QFr.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Definition YhRl {F}(s:state 64 F)hp regions:=exists target source,Ya s(strlit "dst")(Yq target) /\Ya s(strlit "src")(Yq source) /\ Yav source=Yav target/\Yq target<>Yq source/\YaC s hp target/\ Ydc s hp regions[target;source].
Lemma YhRm {F}(initial s t:state 64 F)hp regions rv:mapped initial ->reached QG.entry_call initial body s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy -> (forall b len,regions b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YhRl s hp regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ memaddrs t=memaddrs s/\be t=be s/\forall b len a,regions b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M At H A Fit Bounds(dst&src&D&S&Width&Ne&Ready&Group)Run.
destruct(YeFg initial s hp regions dst[src]src M At S D(or_introl eq_refl)Width ltac:(intros r[<-|[]];exact Ne)Bounds t rv H A Fit Ready Group Run)as(top&arrays&P&Al&Span&_&_&_&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists top;refine(conj P(conj Al(conj Span(conj _(conj Dom(conj Byte _)))))).
- intros k InK;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct InK as[<-|[<-|[<-|[<-|[]]]]].
+exact(YeFY s t rv C Run _(or_introl eq_refl)).
+exact(YeFY s t rv C Run _(or_intror(or_introl eq_refl))).
+exact(Yap _ _(proj1 union_preserves_directory_name)(body,s)C(proj2 union_preserves_directory_name)_ _ Run).
+exact(Yap _ _(proj1 union_preserves_builder_index)(body,s)C(proj2 union_preserves_builder_index)_ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_introl Reg)Cell).
Qed.
End Qc41.
Module Qc42.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaL QkZ Qab QQ QG QT QN QJ QU Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qat.
Import SiteTracker Qaq.
Import extra.
Import panLang.
Import QI0 QaL Qeg QeN.
Import Qawq Qawr Qaws Qnl Qawd QaDt QaDs QbJ QrI QI0.
Import list.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Qawt Qaws.
Theorem YhRn {F}(s t:state 64 F)hp r site args:mapped s ->Ybj s hp r ->Ya s(strlit "outer")(Yq r) ->lreach YYt s site t ->YN site(strlit "htab_set")args ->exists en key value,Yl en=Yl s/\FLOOKUP(locals en)(strlit "bouter")=FLOOKUP(locals s)(strlit "bouter") /\ FLOOKUP(locals en)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\ Yiz s(Yq r)key/\lreach YMn en site t.
Proof.
intros M R Outer At Call;unfold YYt in At.
destruct(lreach_first _ _ _ _ At)as[(EQ&_)|(q&u&E&Tail)];[subst site;destruct Call as[Bad _];discriminate Bad|].
inversion E;subst.
match goal with A:QJ.entry_call s _ _ _ _ _|-_=>destruct(YeGG s _ _ _(proj1 M)A)as(-> &tab&i&Bind&T&I)end.
unfold Ya in Outer,Bind;rewrite Outer in Bind;injection Bind as<-.
destruct(YeGH _ _ _ _ Tail Call)as((w&Guard&NZ) &Reach).
match goal with B:evaluate(item_body,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(en:=entry)in B;pose proof(YF5 item_body eq_refl en fin _(proj1 M)B)as Frame;pose proof(YeGB s en hp r eq_refl R)as Ready;pose proof(YeFd en hp r Ready en eq_refl(fun _ _ _ _ _=>eq_refl))as Rows;destruct(Ybko en fin _ i _ rv T I(YeGD en _ _ Rows)B)as[Empty|(key&value&Full&Row)]end.
- subst;cbn[YeGE eval set_var set_locals locals empty_item]in Guard;rewrite FLOOKUP_UPDATE in Guard.
change(Some(ValWord(n2w 0))=Some(ValWord w))in Guard;injection Guard as<-;contradiction.
- lazymatch type of Full with ?v=_=>subst v end.
lazymatch type of Reach with lreach _ ?u _ _=>exists u,key,value end.
split;[exact Frame|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Row Reach)]]].
Qed.
End Qc42.
Module Qc43.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaL Qae QkZ Qab QQ QT QN QJ QU Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qat.
Import SiteTracker Qaq.
Import extra.
Import panLang.
Import QI0 QaL Qad QeN QZ Qc42 Qawt Qawr.
Theorem YhRo {F}(s t:state 64 F)hp r bs tx dst site args:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ybj s hp r ->w2n bs+40<=w2n hp ->w2n tx+40<=w2n hp ->Yj s bs 32=Word dst ->Yj s tx 32=Word(Yq r) ->Ya s(strlit "bouter")dst ->Ya s(strlit "outer")(Yq r) ->lreach YYt s site t ->YN site(strlit "htab_set")args ->exists key value,Ya t(strlit "bouter")dst/\FLOOKUP(locals t)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\ Yj t bs 32=Word dst/\Yj t tx 32=Word(Yq r) /\Yiz t(Yq r)key.
Proof.
intros M H Fit R B T D S Bind Outer At Call.
destruct(YhRn s t hp r site args M R Outer At Call)as(mid&key&val&Frame&Loc&Item&Key&Reach).
exists key,val.
assert(Mm:mapped mid)by(change(mapped(Yl mid));rewrite Frame;exact M).
assert(Hm:Yn mid hp)by(change(Yn(Yl mid)hp);rewrite Frame;exact H).
assert(Dm:Yj mid bs 32=Word dst)by(change(Yj(Yl mid)bs 32=Word dst);rewrite Frame;exact D).
assert(Sm:Yj mid tx 32=Word(Yq r))by(change(Yj(Yl mid)tx 32=Word(Yq r));rewrite Frame;exact S).
assert(Row:Yiz mid(Yq r)key)by(change(Yiz(Yl mid)(Yq r)key);rewrite Frame;exact Key).
exact(YeGC mid t hp r key val bs tx dst site args Mm Hm Fit(YeGB s mid hp r Frame R)B T Dm Sm(eq_trans Loc Bind)Item Row Reach Call).
Qed.
End Qc43.
Module Qc44.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QawZ QaQ Qae QkZ Qab QQ QT QN QJ QU Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qat.
Import SiteTracker Qaq.
Import extra.
Import panLang.
Import QI0 QeN QZ Qawt Qc43 QawZ.
Definition YhRp {F}(s:state 64 F)bs tx dst src:=Yj s bs 32=Word dst/\Yj s tx 32=Word src/\Ya s(strlit "bouter")dst/\Ya s(strlit "outer")src.
Theorem YhRq {F}(s t:state 64 F)bs tx msg fence first owns dst src site args target key:mapped s ->YZ s bs tx msg fence first owns ->YhRp s bs tx dst src ->lreach YYt s site t ->YN site(strlit "htab_set")args ->eval t(Var Local(strlit "bouter"))=Some(ValWord target) ->eval t(RField 1(Var Local(strlit "s")))=Some(ValWord key) ->Yj t bs 32=Word target/\Yj t tx 32=Word src/\Yiz t src key.
Proof.
intros M Groups(D&S&Bind&Outer)At Call Target K.
pose proof Groups as(hp&os&fs&ws&H&A&Fit&BL&TL&MF&Fst&Limit&_).
destruct(YeFS s bs tx msg fence first owns Groups)as(h&a&r&ac&sc&H' &_&_& (_&Slot) &_&Ready&_).
unfold Yn in H,H';rewrite H in H';injection H' as<-;rewrite S in Slot;injection Slot as ->.
destruct(YhRo s t hp r bs tx dst site args M H Fit Ready ltac:(lia)ltac:(lia)D S Bind Outer At Call)as(k&val&B&Item&Record&Source&Q).
change(Ya t(strlit "bouter")target)in Target;unfold Ya in Target,B;rewrite B in Target;injection Target as<-.
cbn[eval]in K;rewrite Item in K;injection K as<-;auto.
Qed.
End Qc44.
Module Qc45.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEc QkZ QfD Qab QQ QT QN QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qawa QL7 QbS Qat QaC.
Import Qawi SiteTracker Qkb.
Import extra.
Import panLang.
Import Qawj Qawk Qex Qac.
Import Qawm Qc3y Qjs Qeg.
Local Abbreviation destination:=(Var Local(strlit "bouter"):exp 64).
Local Abbreviation addr_key:=(RField 1(Var Local(strlit "s")):exp 64).
Local Abbreviation inner:=(Var Local(strlit "binner"):exp 64).
Import Qc44 Qc3z Qawt Qawj.
Theorem YhRr {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src:let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOd bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in let Stable:=fun st=>Inv st/\YhRg st bs tx dst src in mapped s ->w2n msg+176<=w2n packet ->Inv s ->YhRp s bs tx dst src ->YeFu YYt s Stable pl bo[strlit "htab_union_into"] ->YeFu YYt s Stable pl bo YeFp.
Proof.
intros bytes owns Inv Stable Map Gap Begin Binds Union site caller f args body ls rt z v Here Call Allowed Entry Run[Before Cells].
change((bool_decide(f=strlit "htab_new") || (bool_decide(f=strlit "htab_set") ||YuC[strlit "htab_union_into"]f))%bool=true)in Allowed.
apply Bool.orb_true_iff in Allowed as[New|Old].
- apply bool_decide_spec in New;subst f.
pose proof(Yf0 _ _ _ _ _ _ Here Call)as Args.
change(List.In args[[panLang.Const(n2w 32);panLang.Const(n2w 8)]])in Args;destruct Args as[<-|[]].
pose proof(path_mapped _ _ _ _ Map(Yaa _ _ _ _ Here))as Mc.
destruct Entry as(vs&E&Lookup&Tick);cbn[extra.OPT_MMAP eval]in E;injection E as<-.
rewrite(proj1 Mc)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YeFz _ _ _ _ _ _ D Lookup)as(-> &K&C).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
assert(EI:Inv entry)by(exact(Y7z caller entry bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes eq_refl Before)).
destruct(YeFt entry z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v Mc Gap EI K C Run)as(N&Fields).
exact(conj(conj N(YhRi entry z bs tx msg fence first owns dst src v Mc(proj1 EI)Cells Run))Fields).
- apply Bool.orb_true_iff in Old as[Setter|U];[apply bool_decide_spec in Setter;subst f|exact(Union site caller f args body ls rt z v Here Call U Entry Run(conj Before Cells))].
pose proof(Yf0 _ _ _ _ _ _ Here Call)as Args.
change(List.In args[[destination;addr_key;inner]])in Args;destruct Args as[<-|[]].
pose proof(path_mapped _ _ _ _ Map(Yaa _ _ _ _ Here))as Mc.
destruct Entry as(vs&E&Lookup&Tick);rewrite(proj1 Mc)in Lookup.
pose proof(YbfP _ _ _ _ _ _ _ _ setter_decl Lookup)as ->.
destruct(Y2p _ _ _ Lookup)as(target&key&val& -> &T&K&V).
cbn[extra.OPT_MMAP]in E.
destruct(eval caller destination)as[x|]eqn:D;[|discriminate E].
destruct(eval caller addr_key)as[y|]eqn:Read;[|discriminate E].
destruct(eval caller inner)as[u|]eqn:Value;[|discriminate E];injection E as -> -> ->.
destruct(YhRq s caller bs tx msg fence first owns dst src site _ target key Map(proj1 Begin)Binds Here Call D Read)as(B&S&Row).
assert(Id:target=dst)by(destruct Cells as(C0&_);congruence);subst target.
set(en:=set_locals ls(dec_clock caller)).
assert(EI:Inv en)by(exact(Y7z caller en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes eq_refl Before)).
destruct(YhRf en z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src key val v Mc EI B S Row T K V Run)as(N&Fields).
exact(conj(conj N(YhRh en z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src key val v Mc EI Cells Row T K V Run))Fields).
Qed.
End Qc45.
Module Qc46.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QkZ QaK Qab QT QN QJ QU Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QL7 Qat.
Import SiteTracker.
Import extra.
Import panLang.
Import Qex QeN QaK Qawt Qar7.
Lemma YhRs {F}(s t:state 64 F)bs tx dst src:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yao s bs 32 dst ->Yao s tx 32 src ->lreach YUf s YYt t ->Ya t(strlit "bouter")dst/\Ya t(strlit "outer")src.
Proof.
intros Bs Ts D S At;unfold YUf in At.
destruct(lreach_first _ _ _ _ At)as[(Bad&_)|(q&u&E&Tail)];[discriminate Bad|inversion E;subst].
match goal with Eq:eval s(field_load "ts" 32)=Some _|-_=>rewrite(Ye3r s "ts" tx 32 src Ts S)in Eq;injection Eq as<- end.
destruct(lreach_first _ _ _ _ Tail)as[(Bad&_)|(q1&u1&E1&Path)];[discriminate Bad|inversion E1;subst].
match goal with Eq:eval ?en(field_load "bs" 32)=Some _|-_=>rewrite(Ye3r en "bs" bs 32 dst Bs D)in Eq;injection Eq as<- end.
unfold Ya;split;[rewrite(Yjk(strlit "bouter")YdzH _ _ _ eq_refl Path)|rewrite(Yjk(strlit "outer")YdzH _ _ _ eq_refl Path)];cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qc46.
Module Qc47.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEc QkZ QfD Qab QT QN QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QL7 Qat.
Import SiteTracker QdL.
Import extra.
Import panLang.
Import QeN Qawt Qar7 QeP.
Definition YhRt(p:prog 64):=bool_decide(p=YYt).
Example outer_iteration_check:checked_frame_control YhRt(fun _=>false)YUf=true.
Proof.
set(test:=checked_frame_control YhRt(fun _=>false)).
assert(D:forall k sh e b,test b=true ->test(Dec k sh e b)=true)by(intros;unfold test;cbn[checked_frame_control];destruct(YhRt _);auto).
assert(W:forall g b,test b=true ->test(While g b)=true)by(intros;unfold test;cbn[checked_frame_control];destruct(YhRt _);auto).
assert(S:forall a b,test a=true ->test b=true ->test(Seq a b)=true)by(intros a b A B;unfold test in*;cbn[checked_frame_control];destruct(YhRt _);[reflexivity|now rewrite A,B]).
assert(R:forall e,test(panLang.Return e)=true)by(intros;unfold test;cbn[checked_frame_control];destruct(YhRt _);reflexivity).
do 4 apply D;apply S;[apply W|apply R].
change(test YYt=true).
assert(Y:YhRt YYt=true)by(apply bool_decide_spec;reflexivity).
unfold test;change((if YhRt YYt then true else false)=true);now rewrite Y.
Qed.
Lemma YhRu {F}(s t:state 64 F)P rv:code s=Yi ->YdrA YUf s P YYt ->evaluate(YUf,s)=(Some(panSem.Return rv),t) ->P(Yl s) ->P(Yl t).
Proof.
intros C Step Run Seed.
refine(Y0Q YUf s P C YhRt(fun _=>false)_ _ _ outer_iteration_check s t _(lr0 _ _)Run Logic.I Seed).
- intros site caller f args body ls rt Here Call Bad;discriminate Bad.
- intros p E;apply bool_decide_spec in E;subst;exact Step.
Qed.
End Qc47.
Module Qc48.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QkZ QaK QfD Qab QQ QT QN QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qawa QL7 QbS Qat QaC.
Import Qawi SiteTracker QdL.
Import extra.
Import panLang.
Import Qawk Qac.
Import Qeg.
Local Abbreviation destination:=(Var Local(strlit "bouter"):exp 64).
Local Abbreviation addr_key:=(RField 1(Var Local(strlit "s")):exp 64).
Local Abbreviation inner:=(Var Local(strlit "binner"):exp 64).
Import Qc44 Qc3z Qawt Qc45 Qc46 Qc47 QeP Q76 QaT Qbk Qa0.
Definition YhRv {F}(s:state 64 F) (Inv:state 64 F->Prop)bs tx pl bo:=forall dst src,Yao s bs 32 dst ->Yao s tx 32 src ->forall e,lreach YUf s YYt e ->YeFu YYt e(fun st=>Inv st/\YhRg st bs tx dst src)pl bo[strlit "htab_union_into"].
Example merge_iteration_effects:checked_frame_control(fun _=>false)(YeFq YeFp)YYt=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhRw {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv:let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOd bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in mapped s ->w2n msg+176<=w2n packet ->Inv s ->YhRv s Inv bs tx pl bo ->evaluate(YUf,s)=(Some(panSem.Return rv),t) ->Inv t/\forall a,Ygt pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv Map Gap Init Union Run.
pose proof(proj1 Init)as(hp&os&fs&ws&H&A&Fit&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&_).
set(br:=Build_record_table 32 20 24 32);set(tr:=Build_record_table 32 20 24 8).
assert(B:List.In br(block_rows++[YaJ]))by(apply in_or_app;left;unfold br;cbn[block_rows List.In];tauto).
assert(Tr:List.In tr tx_rows)by(unfold tr;cbn[tx_rows List.In];tauto).
destruct(YeFP s bs _ _ br Block B)as(dst&_&D&_).
destruct(YeFP s tx _ _ tr Tx Tr)as(src&_&S&_).
set(Stable:=fun st=>Inv st/\YhRg st bs tx(Yq dst)(Yq src)).
set(P:=fun st=>Stable st/\forall a,Ygt pl bo a ->memory st a=memory s a).
assert(Fr:forall x y,Yl y=Yl x ->Stable x ->Stable y).
{ intros x y Frame(I&R);split;[exact(Y7z x y bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes Frame I)|].
change(YhRg(Yl y)bs tx(Yq dst)(Yq src));rewrite Frame;exact R. }
assert(Seed:P(Yl s))by(split;[apply(Fr s(Yl s)eq_refl);exact(conj Init(conj(proj2 D)(proj2 S)))|intros;reflexivity]).
assert(Step:YdrA YUf s P YYt).
{ intros x y res At Ev Good[Layout Old].
destruct(Fr(Yl x)x eq_refl Layout)as(Ix&Rec).
destruct(YhRs s x bs tx _ _ Bs Ts D S At)as(Bd&Sr).
pose proof(path_mapped _ _ _ _ Map(Yaa _ _ _ _ At))as Mx.
assert(Binds:YhRp x bs tx(Yq dst)(Yq src))by(exact(conj(proj1 Rec)(conj(proj2 Rec)(conj Bd Sr)))).
pose proof(YhRr x bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ _ Mx Gap Ix Binds(Union _ _ D S x At))as Writes.
pose proof(YeFv YYt x s Stable pl bo YeFp Fr Writes)as Leaf.
pose proof(YeFr YYt x P YeFp(proj1 Mx)Leaf)as Env.
exact(Y0Q YYt x P(proj1 Mx)(fun _=>false)(YeFq YeFp)Env ltac:(intros q X;discriminate X)YYt merge_iteration_effects x y res(lr0 _ _)Ev Good(conj Layout Old)). }
destruct(YhRu s t P rv(proj1 Map)Step Run Seed)as(L&Keep).
exact(conj(proj1(Fr(Yl t)t eq_refl L))Keep).
Qed.
End Qc48.
Module Qc49.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qay.
Open Scope N_scope.
Import alignment.
Import QeW Qju Qau Qbh Qog Qa0 QeV Qfq Qae QaL QaC QaT QTZ Qa7 QY QQ QT Qaf QJ QaP Qca QbW Qiq Qdr Qbk Qde Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qiq QQ Qac Qab QJ QaL Qae.
Open Scope N_scope.
Import Qbh Qbk Qde Qa0 Qa7 QkZ Qc3z Qawa QbS QfD.
Import Qc40 Qc41 Qc48 QL7 Qnk Qeg Qih SiteTracker.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Definition YhRx {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop:=let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOd bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in(forall u,reached YUf s union_body u ->Inv u ->forall hp old fresh warm parts records zones ix,Yn u hp ->YcV u hp dir parts records zones ->List.Forall2(YaU u bs)(block_rows++[YaJ])old ->List.Forall2(YaU u tx)tx_rows fresh ->List.Forall2(YaU u msg)message_access_rows warm ->Ydc u hp owns((old++fresh)++warm) ->FLOOKUP(globals u)(Yaf false)=Some(ValWord(Yq ix)) ->YaC u hp ix ->YhRl u hp(YhRj u hp owns((old++fresh)++warm)dir parts records zones ix)).
Theorem YhRy {F}(initial s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop:let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOd bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in mapped initial ->reached QG.entry_call initial YUf s ->YhRx s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ->YhRv s Inv bs tx pl bo.
Proof.
intros bytes owns Inv Map Root Pairs dst src D S e At site caller f args body ls rt z v Here Call One Entry Run[I Rec].
change((bool_decide(f=strlit "htab_union_into") ||false)%bool=true)in One.
rewrite Bool.orb_false_r in One;apply bool_decide_spec in One;subst f.
pose proof(Yaa _ _ _ _ At)as A.
pose proof(reached_trans _ _ _ _ _ _ A(Yaa _ _ _ _ Here))as C.
pose proof(YeS _ _ _ _ _ _ _ _ _ C Call Entry)as U.
pose proof(YJ _ _(proj1 Map)_ _(reached_trans _ _ _ _ _ _ Root C))as Code.
destruct Entry as(vs&E&Lookup&Tick);rewrite Code in Lookup.
pose proof(YbfP _ _ _ _ _ _ _ _ union_decl Lookup)as ->.
set(en:=set_locals ls(dec_clock caller))in*.
pose proof(reached_trans _ _ _ _ _ _ Root U)as Site.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(EI:Inv en)by(exact(Y7z caller en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I)).
destruct(YhRk en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src M EI Rec)as(hp&old&fresh&warm&parts&records&zones&ix&H&Al&Fit&Dir&B&T&W&Group&Name&Ready&Bounds&Restore).
destruct(YhRm initial en z hp _ v Map Site H Al Fit Bounds(Pairs en U EI hp old fresh warm parts records zones ix H Dir B T W Group Name Ready)Run)as(top&Last&Align&Span&Names&Dom&Byte&Read).
exact(Restore z top Last Align Span Names Dom Byte Read).
Qed.
End Qc49.
Module Qc4A.
Import Qac Qby QbS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QkZ QfD QY Qab QQ QG QT QN QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import panLang.
Import Qawa QWR QL7.
Import Qo9 QaX QwS Qawh Qc49 Qc48 QaC Qat.
  Theorem YhRz {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOd bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route Yew6(Yh guestFn_merge_tx_into_block)x Ywx y ->evaluate(Ywx,y)=(Some(panSem.Return ret),z) ->w2n msg+176<=w2n packet ->Inv x -> (Yqh y \/YhRx y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop) ->Inv z/\forall a,Ygt pl bo a ->memory z a=memory x a.
Proof.
intros owns Inv M At Route Run Room G0 Inner.
pose proof(reached_trans _ _ _ _ _ _ At(YdG _ _ _ _ _ Route))as Site.
rewrite installed_union_order in At,Route;cbn[fold_right Y03]in At,Route.
destruct Route as(q1&u1&D1&E1&q2&u2&D2&E2&q3&u3&D3&E3&q4&u4&D4&E4&q5&u5&D5&E5&Q& <-).
cbn[descend]in D1;injection D1 as<-.
destruct(YMZ initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1&R1).
destruct(YeFo initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24 M A1 ltac:(cbn[List.In];tauto)G0 R1)as(G1&K1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as<-.
destruct(YMZ initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2&R2).
destruct(YeFo initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8 M A2 ltac:(cbn[List.In];tauto)G1 R2)as(G2&K2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as<-.
destruct(YMZ initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3&R3).
destruct(YeFo initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40 M A3 ltac:(cbn[List.In];tauto)G2 R3)as(G3&K3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as<-.
destruct(YMZ initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4&R4).
destruct(YeFo initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16 M A4 ltac:(cbn[List.In];tauto)G3 R4)as(G4&K4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as<-.
destruct(YMZ initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5&R5).
destruct(YeFo initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48 M A5 ltac:(cbn[List.In];tauto)G4 R5)as(G5&K5).
assert(Tail:Inv z/\forall a,Ygt pl bo a ->memory z a=memory u5 a).
{ destruct Inner as[Empty|Pairs].
- pose proof(Ye3v u5 z ret Empty Run)as Eq.
split;[exact(Y7z u5 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq G5)|].
intros a _;exact(f_equal(fun st=>memory st a)Eq).
- exact(YhRw u5 z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret(path_mapped _ _ _ _ M Site)Room G5(YhRy initial u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop M Site Pairs)Run). }
destruct Tail as(Final&K);split;[exact Final|].
intros a W;now rewrite(K a W),(K5 a W),(K4 a W),(K3 a W),(K2 a W),(K1 a W).
Qed.
End Qc4A.
Module Qc4B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb3R Qfi Q4N Q6l QQ Qab Qac QT QJ Qp8 Qay Qeg Qa9.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC Qdo Qhl Qar Qau Qa0 QZ Qa7 QaT QbS QbA QaP.
Import lemmas.
Import Qb7Q QauW Qez Q9f QhH.
Lemma scan_words_same_memory {F}(s t:state 64 F)tx:memory t=memory s ->YnW s t tx.
Proof. unfold YnW,Yj;intros E;rewrite E;auto. Qed.
Lemma scan_words_trans {F}(s u t:state 64 F)tx:YnW s u tx ->YnW u t tx ->YnW s t tx.
Proof.
intros(A&Fields)(B&Next);split;[exact(eq_trans B A)|intros aw H off I;exact(eq_trans(Next aw(eq_trans A H)off I)(Fields aw H off I))].
Qed.
Theorem YhS0 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in let key:=YD bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yal bs tx ->w2n key+52<=w2n arr+128 ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YnW s t tx/\forall b len a,owns b len ->YA b len a -> (w2n a+8<=w2n key \/w2n key+52<=w2n a) ->memory t a=memory s a.
Proof.
intros base owns key M Sk(Before&After)Early Inv Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
destruct(YeB1 s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Same&_)|(u&mid&At&K&G&D&B&Write&Mark&Final&_)].
- pose proof(f_equal fst Same:memory t=memory s)as E;split;[now apply scan_words_same_memory|intros;now rewrite E].
- pose proof(YeYl s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write)as Iu.
pose proof(YemD s u bs tx msg fence first owns key 52(proj1 Inv)Own ltac:(lia)ltac:(lia)Write)as Prefix.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(YlX u mid 40 "k" tx(Yq q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(YrX u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Fields:YEK en transaction_code tx(Yq q)key).
{ split;[change(FLOOKUP(globals(Yl en))(strlit "ts")=Some(ValWord tx));now rewrite Entry|].
split;[change(memaddrs(Yl en)(tx+n2w 40)%w);rewrite Entry;exact(proj1 Slot)|].
split;[change(Yj(Yl en)tx 40=Word(Yq q));rewrite Entry;exact(proj2 Slot)|auto]. }
destruct(YexS en fin bs pl rows n bo arr tx log buf msg fence first packet stop r(ex_intro _ tx(ex_intro _(Yq q)(ex_intro _ key Fields)))Me(proj1 Ie)Ev)as(Head&Keep).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory u)as A.
pose proof(f_equal(@memory 64 F)Exit:memory mid=memory fin)as Z.
pose proof(f_equal fst Final:memory t=memory mid)as E.
split.
+eapply scan_words_trans;[exact Prefix|];eapply scan_words_trans;[exact(scan_words_same_memory u en tx A)|].
eapply scan_words_trans;[exact Head|apply scan_words_same_memory;exact(eq_trans E Z)].
+intros b len a O Cell Away;rewrite E,Z,(Keep b len a O Cell),A;exact(Write a Away).
Qed.
End Qc4B.
Module Qc4C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfi Q6l QQ QG QY Qab Qac QT QJ Qp8 Qb7 Qay Qeg Qa9 Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC Qhl Qar Qau Qa7 QaT QbS QaP.
Import lemmas.
Import Qb7Q Qc4B QfD Qaw7 QbC.
Theorem YhS1 input ctxt s0 k out s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body s ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YnW s t tx/\forall a, ((88<=w2n a/\w2n a+8<=w2n bs) \/Ygt pl bo a) ->memory t a=memory s a.
Proof.
intros owns D start Root Site Ord Low PL BO BOend Init Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
destruct(YoU input ctxt s0 k out _ s D Root Site)as(owner&B&Key).
destruct(proj1 Init)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
destruct(YhS0 s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Ms Key Ord Low Init Run)as(Header&Keep).
split;[exact Header|intros a[Older|Field]];destruct Ord as(Before&After).
- apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;unfold Ybz;right;right;right;right;right;auto.
+unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
+left;lia.
- destruct(YyO bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(pose proof(w2n_lt bs);lia)BOend Field)as(b&len&R&W).
exact(Keep b len a(or_introl(or_introl(or_introl R)))W(proj2(YeEo pl bs(YD bs)bo PL ltac:(lia)BO BOend a Field))).
Qed.
End Qc4C.
Module Qc4D.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qa0 Qde QaT Qbk QZ QQ QG QJ QY Qab Qac QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaL QaC QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfi Qb4D Q4N QI0 Qab QaT QU Qb7p QjH QcQ.
Import SourceSemantics Parameters.
Import Qb7q QUN Qb7 QcR Qan Qah Qai QaW QbL9 QKI QboQ Qb7k Qav7 Q8E Qew QfA.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import QgI Qb6Y Qb7l QboR QAg QboS.
Theorem YhS2 input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->reached YcB x index_body en ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Tables en ->aligned 3 buf ->YbG en msg ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->(Tables t/\YbG t msg) /\YmW en t tx(Yfd owns lo bs arr buf).
Proof.
intros owns Tables D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Init Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx.
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrX u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
set(wanted:=Yfd owns lo bs arr buf).
set(Inv:=fun u=>(Tables u/\YbG u msg) /\YmW en u tx wanted).
assert(Transfer:forall u v,Yl v=Yl u ->Inv u ->Inv v)by(intros u v E((Tu&Su) &O);exact(conj(conj(Frame u v E Tu)(YnJ u v msg E Su))(Yu2 en u v tx wanted O(YE0 u v tx wanted E)))).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
apply(Transfer(Yl t)t(eq_sym(Id t))).
refine(YeCV en buf Inv Me _ _ t ret KB(Transfer en _(Id en) (conj(conj Init Stable)(YE0 en en tx wanted eq_refl)))Run).
- intros p a b Piece Reach Key Ev Ta.
pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YMe a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Transfer b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as((Ta' &Sa) &O).
destruct(Yexy a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Ev)as(Tb&Fd&Words).
split;[exact(conj Tb(Yexz a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Sa Ev))|].
apply(Yu2 en a b tx wanted O);split;[exact Fd|intros w(_&_&_&Away&_);exact(Words w Away)].
- intros a b v Reach Key Ta Ev.
destruct(YgzG start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1 Init)KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib)).
{ rewrite(Yks input ctxt s0 k out a _ D Root OA), <-(Yks input ctxt s0 k out en _ D Root Out);exact Nib. }
change(reached index_body en(Yrd false)a)in Reach.
pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Transfer b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as((Ta' &Sa) &O).
split;[exact(YgzH input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Sa Ev ltac:(lia))|].
exact(Yu2 en a b tx wanted O(YgzI input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Ev ltac:(lia))).
Qed.
End Qc4D.
Module Qc4E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qab QN QT Qaf QJ Qp8 Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4C Qb7R Qat QfA QfD Qaf SiteTracker QJ.
Import alignment.
Import Qc4D QboP QUh QauN QauL.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Lemma YhS3 {F}(initial x en:state 64 F):code initial=Yi ->reached QG.entry_call initial YcB x ->reached YcB x index_body en ->Yl en=Yl x.
Proof.
intros C Start At.
destruct(YeAU YcB initial x en eq_refl eq_refl C Start At)as(caller&addr&Call&In&Arg&Entry).
destruct(YeAj YcB initial x caller addr iteration_index_scope C Start Call In)as(b&item&finish&aw&i&value&Iter&Aw&T&I&Item&Origin&Exit).
pose proof(YeAp x b(YJ _ _ C _ _ Start)Iter)as ->;congruence.
Qed.
End Qc4E.
Module Qc4F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfi Q4N QQ Qab Qac QT QJ Qp8 Qay Qeg Qa9.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC Qhl Qar Qau Qa0 QZ Qa7 QaT QbS QbA QaP.
Import lemmas.
Import Qb7Q QauW Q9f Q2C QhH QbC QcJ Qct Qat Qez.
Import alignment.
Import QgI Qb6Y QbKX Qb3m.
Theorem YhS4 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in let key:=YD bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yal bs tx ->w2n key+52<=w2n arr+128 ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbG s msg ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YbG t msg.
Proof.
intros base owns key M Sk(Before&After)Early Inv Stable Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbG u msg ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->YbG v msg).
{ intros u v Tu Su Mem G D B;apply(Yenl u v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Tu Su(conj Before After)Early G D B);intros;now rewrite Mem. }
destruct(YeB1 s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Same&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- exact(Frame s t Inv Stable(f_equal fst Same)(f_equal snd Same)Dom Byte).
- pose proof(YeYl s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write)as Iu.
pose proof(Yenl s u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Inv Stable(conj Before After)Early G D B Write)as Su.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(YlX u mid 40 "k" tx(Yq q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(YrX u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yq q)).
{ change(Yj(Yl en)tx 40=Word(Yq q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,YcJ key(record_key_size spec)a ->exists b len,YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx b len/\YA b len a).
{ intros a(j&J& ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold YA;rewrite(Yov key 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
pose proof(Yeop en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec(Yq q)key(n2w 1)r Me Ie Member ltac:(cbn;tauto)Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia)Query Tab Key Val Ev)as Done.
pose proof(YrX fin mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)as End.
pose proof(YfnI en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec(Yq q)key(n2w 1)r Ie(YnJ u en msg Entry Su)Member Bound Me Tab Key Val Ev)as Sf.
exact(Frame mid t End(YnJ fin mid msg Exit Sf) (f_equal fst Final)(f_equal snd Final)Dom Byte).
Qed.
End Qc4F.
Module Qc4G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qab QT QJ Qp8 Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4C Qb7R Qat QfA QcA QfD SiteTracker QJ.
Import alignment.
Import Qc4D QboP QUh QauL Qew.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4E Qc4F QcE QfC Qag.
Example account_scan_normal_fallthrough:falls_through YcB=true.
Proof. reflexivity. Qed.
Example account_scan_key_scope:keeps_key Ybt YhK Ybp=true.
Proof. reflexivity. Qed.
End Qc4G.
Module Qc4H.
Import Qde.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ Qab QT QJ Qp8 Qay Qeg Qa9.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC Qbi Qhl Qar Qau Qa0 QZ Qa7 Qaa QaT QbS QbA QaP.
Import lemmas.
Import Qb7Q QhH Qat Qaa.
Import alignment.
Import SourceSemantics Parameters.
Import Qb7R Qb7S.
Import Qb7Z Qb7h Qzv QaP Qat Qaa Qdr QAj.
Local Abbreviation allocation:=(YhT false).
Import Qb7k Qb7l ProtectedGlobal QaC Qbi Qbk QbA QaT.
Import QW2 QTP QZA QMw Qb7d.
Theorem YhS5 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf packet stop msg fence first rv(X Y:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let key:=YD bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yal bs tx ->YZ s bs tx msg fence first owns ->YjX s bs tx msg owns X -> (forall b len,X b len ->Y b len) ->Yexo t bs tx Y ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YjX t bs tx msg owns Y.
Proof.
intros owns key M Sk(Before&After) (hp&old&fresh&warm&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&B&T&W&Gr&ND&Bounds)Cov Ext Mark Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo s tx _ _ spec T Member)as(xs&r&ys&Eq&Slot&Wd&Str).
assert(InR:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr r InR)as(R&Apart).
assert(KeyReg:owns key 64)by(left;left;apply QhH.active_key_region).
assert(Safe:forall p size,YV r p size ->YU key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size KeyReg S);unfold YU in*;lia. }
destruct(YexU s t hp tx key r rv M H A Max Sk ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Ts Slot R Safe Run)as(_&_&Keep).
assert(KeptWord:forall p size off,owns p size ->YU p size key 52 ->off+8<=size ->Yj t p off=Yj s p off).
{ intros p size off Own Gap Off;destruct(Bounds p size Own)as(L&Size&End).
unfold Yj;apply(Keep p size);try assumption;[intros c k S;exact(Apart p size c k Own S)|unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
assert(TxReg:owns tx 72)by(left;left;right;auto).
assert(TxWord:forall off,off+8<=72 ->Yj t tx off=Yj s tx off)by(intros;apply(KeptWord tx 72);[exact TxReg|unfold YU;lia|assumption]).
refine(Yey5 s t bs tx msg owns hp old fresh warm X Y H B T W Gr Cov Ext _ _ _ _).
- intros sp J;apply(KeptWord bs 80);[left;left;left;left;auto|unfold YU;lia|].
apply in_app_or in J as[J|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ J)|reflexivity].
- intros sp J;apply TxWord;unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate||reflexivity.
- intros sp J;assert(Off:record_offset sp+8<=176)by(destruct J as[<-|[<-|[]]];vm_compute;discriminate).
assert(Own:owns fence(w2n first-w2n fence))by(left;right;auto).
destruct(Bounds _ _ Own)as(L&Size&End).
unfold Yj;apply(Keep fence(w2n first-w2n fence));try assumption;[unfold YU;lia|intros c k S;exact(Apart _ _ c k Own S)|unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- intros p q top Ip Pt Q Addr;destruct(classical_dec(Yq p=Yq r))as[Same|Different].
+right;apply(proj2 Mark top q Pt Q);rewrite TxWord by lia;pose proof(proj2 Slot)as S;change(Yj s tx 40=Word(Yq r))in S;congruence.
+left;apply(YGU s t hp top p q(proj1(proj1 Gr p Ip))Q Addr).
intros a Cell;assert(Header:YV p(Yq p)88)by(left;auto).
destruct(proj1(proj1 Gr p Ip))as(Base&Width&Stride&Live).
destruct(YcF s hp _ _ _ _ Live Base Stride _ _ Header)as(L&Size&End).
apply(Keep(Yq p)88);try assumption.
*pose proof(proj2(proj1 Gr p Ip)key 64 _ _ KeyReg Header);unfold YU in*;lia.
*intros c k S;apply(proj2 Gr r p InR Ip ltac:(congruence)_ _ c k Header S).
Qed.
End Qc4H.
Module Qc4I.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfi QQ Qab QT QJ Qp8 Qay Qeg Qa9.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC Qhl Qar Qau Qa0 QbM Qcv Qae QZ Qa7 Qaa QaT QbS QbA QaP.
Import lemmas.
Import Qb7Q QhH QbC QcJ Qat Qaa.
Import alignment.
Import SourceSemantics Parameters.
Import Qag Qb7R Qb7S.
Import Qb7Z Qb7h Qzv QaP Qat Qaa Qcy Qdr QAj QbW.
Local Abbreviation allocation:=(YhT false).
Import Qb7k Qb7l ProtectedGlobal QaC Qbk QbC QbA QaT.
Import QW2 Qcv Qcy QTP Qk5.
Local Definition YhS6:=Eval vm_compute in grow_preparation 12[strlit "get_code"].
Local Definition YhS7 f:=existsb(fun g=>bool_decide(f=g))YhS6.
Local Example code_preserves_index:forallb(Qag.entry_ok(Yaf false)YhS7)(functions guestAst)=true/\ keeps_key(Yaf false)YhS7 body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhS8 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let key:=YD bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yal bs tx ->w2n key+52<=w2n arr+128 ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YB7 s bs X ->YB7 t bs X.
Proof.
intros owns key M Sk(Before&After)Early Initial Run Cover.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Rest).
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo s tx _ _ spec T Member)as(xs&r&ys&Eq&Slot&W&Str).
assert(InR:List.In r(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(R:YaC s hp r)by(apply Strong;[exact InR|right;exists 40;split;[cbn;tauto|exact(proj2 Slot)]]).
assert(MemberB:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ _ YaJ B MemberB)as(xs0&q&ys0&EQ&QB&QW&QS).
assert(Old:List.In q old)by(rewrite EQ;apply in_elt).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;auto).
pose proof(Strong q InQ(or_introl Old))as Q.
destruct Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj2(proj1 G r InR))as Apart.
assert(Safe:forall p size,YV r p size ->YU key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply QhH.active_key_region)S)as Ap.
unfold YU in*;lia. }
destruct(YexU s t hp tx key r rv M H A Max Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot(YaQ s hp r R)Safe Run)as(_&_&Keep).
assert(Ne:Yq r<>Yq q).
{ intros E;pose proof(Ya8 s hp hp r q(proj1(proj1 G r InR))(proj1(proj1 G q InQ))E)as Id.
change(Yav r=52)in W;change(Yav q=20)in QW;congruence. }
assert(QH:YV q(Yq q)88)by(left;auto).
assert(IH:YV ix(Yq ix)88)by(left;auto).
eapply(Yey2 s t hp bs q ix X);[exact H|exact Q|exact Ready|exact(proj2 QB)|exact Name| |exact(Yap _ _(proj1 code_preserves_index)(_,s)(proj1 M)(proj2 code_preserves_index)_ _ Run)| | |exact Cover].
- assert(Reg:YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx bs 80)by(left;left;auto).
pose proof(Bounds bs 80(or_introl(or_introl Reg)))as Low.
unfold Yj;apply(Keep bs 80);try lia;[unfold YU;lia|intros c k S;exact(Apart bs 80 c k Reg S)|unfold YA;rewrite Yo by(pose proof(w2n_lt tx);lia);lia].
- intros a InA;pose proof(Ydn s hp q _ _ Q QH)as Span;pose proof(proj1 Q)as Low.
pose proof(proj2(proj1 G q InQ)key 64 _ _ ltac:(apply QhH.active_key_region)QH)as Gap.
apply(Keep(Yq q)88);[change sourceBase with 2701131776 in Low;lia|lia|lia|unfold YU in*;lia|intros c k S;exact(proj2 G r q InR InQ Ne _ _ c k QH S)|exact InA].
- intros a InA;pose proof(Ydn s hp ix _ _ Ready IH)as Span;pose proof(proj1 Ready)as Low.
apply(Keep(Yq ix)88);[change sourceBase with 2701131776 in Low;lia|lia|lia|unfold YU;lia| |exact InA].
intros c k S;pose proof(IXapart c k _ _(or_intror(or_intror(ex_intro _ r(conj InR S))))IH);unfold YU in*;lia.
Qed.
End Qc4I.
Module Qc4J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qau QaP QT QJ Qab Qdr Qav5 Qeg.
Open Scope N_scope.
Import Qa0 Qat Qcv QZ QfA QaT QbA QaQ Qb7d QazS.
Lemma YhS9 {F}(s t:state 64 F)bs tx msg fence first owns X:YZ s bs tx msg fence first owns ->YeYm s t tx(Build_record_table 40 52 56 8) ->Yexo s bs tx X ->Yexo t bs tx X.
Proof.
intros(hp&os&fs&ws&H&_&_&_&_&_&_&_&_&_&_&Tr&_&G&_)(Slot&Fields)(Key&Cover).
split;[exact Key|];intros top q Qt Rq Fq b len Piece.
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo s tx _ _ spec Tr Member)as(xs&r&ys&Eq&Bind&_).
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 G r InR))as R;pose proof(proj2 Bind)as Fr.
change(Yj s tx 40=Word(Yq r))in Fr;change(Yj t tx 40=Yj s tx 40)in Slot.
assert(Addr:Yq q=Yq r)by congruence.
assert(D:YC0 t(Yq r)=YC0 s(Yq r)).
{ unfold YC0,YPF;repeat rewrite(Fields _ Fr)by(cbn;tauto);reflexivity. }
assert(Q:q=r)by(rewrite<-(Yrl t top q Rq),Addr,D;exact(Yrl s hp r R)).
subst q;exact(Cover hp r H R Fr b len Piece).
Qed.
End Qc4J.
Module Qc4K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ Qab QT QJ Qp8 Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC Qbi Qhl QrW Qar Qau Qa0 QZ Qa7 Qaa QaT QU QbS QbA QaP.
Import lemmas.
Import Qbk QazS QaT Qa0.
Theorem YhSA {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop spec dst key val rv peer:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in List.In peer tx_rows ->List.In spec(block_rows++[YaJ]) ->Yj s bs(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->mapped s ->YZ s bs tx msg fence first owns ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->YeYm s t tx peer/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros base owns InP;pose proof(YMY peer InP)as Fit;intros InSpec Field T K V M Tables Run.
pose proof(Yqa s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables)as R.
destruct Tables as(hp&os&fs&ws&H&Al&Max&Bl&Tr&Fence&After&Top&Bs&Ts&Old&Fresh&Warm&Group&Unique&Bounds).
destruct(Ybo s bs _ _ spec Old InSpec)as(pre&q&post&Eq& (_&Slot) &Size&Str).
rewrite Slot in Field;injection Field as<-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 Group q InQ)as(Ready&Sep).
assert(Keep:forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
{ intros b len a O Cell;destruct(Bounds b len O)as(L&W&Hi).
exact(Yk7 s t hp q key val rv Ready H Max M T K V Run b len a L W Hi(proj1(YfH _ _)Sep b len O)Cell). }
split;[split|exact Keep].
- unfold Yj;apply(Keep tx 72);[left;left;right;auto|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros aw Aw off InOff.
destruct(Ybo s tx _ _ peer Fresh InP)as(xs&r&ys&Er& (_&Other) &Width&Stride).
change(Yj s tx(record_offset peer)=Word(Yq r))in Other;rewrite Other in Aw;injection Aw as<-.
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Er;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Good.
assert(Ne:Yq q<>Yq r).
{ intro E;rewrite Eq in Unique;repeat rewrite<-app_assoc in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fs++ws))(Yq q)Unique).
rewrite<-map_app,E;apply in_map;apply in_or_app;right;cbn;apply in_or_app;right;apply in_or_app;left;rewrite Er;apply in_elt. }
pose proof(proj2 Group q r InQ InR Ne)as Apart.
destruct Good as(L&W&Wide&Live);assert(Seg:YV r(Yq r)88)by(left;auto).
destruct(YcF s hp _ _ _ _ Live L Wide _ _ Seg)as(Low&Len&Hi).
unfold Yj;eapply(Yk7 s t hp q key val rv Ready H Max M T K V Run(Yq r)88 _ Low Len Hi(proj1(YfH _ _)Apart _ _ Seg)).
unfold YA;assert(off+8<=88)by(cbn in InOff;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc4K.
Module Qc4L.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qar Qa0 Qde QbA QaT Qbk QZ QQ QJ Qab QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaC QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfi Qb4D Q4N Qqa QI0 Qab QU QazS QaT Qa0 Qc4K.
Theorem YhSB {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret peer:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in List.In peer tx_rows ->mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YeYm s t tx peer/\forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros owns InPeer M Inv Addr Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ _ YaJ Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YpK s t bs(Yq q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YrX s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaJ)=Word(Yq q))by(change(Yj(Yl en)bs 72=Word(Yq q));rewrite Entry;exact(proj2 Slot)).
destruct(YhSA en fin bs pl rows n bo arr tx log buf msg fence first packet stop YaJ _ addr(n2w 1)rv peer InPeer Member D T K V Me(proj1 Ie)Body)as((Aw&Fields) &Kept).
split.
- split.
+change(Yj(Yl t)tx(record_offset peer)=Yj(Yl s)tx(record_offset peer));rewrite Exit,<-Entry;exact Aw.
+intros aw AwSlot off I;change(Yj(Yl t)aw off=Yj(Yl s)aw off);rewrite Exit,<-Entry;refine(Fields aw _ off I).
change(Yj(Yl en)tx(record_offset peer)=Word aw);rewrite Entry;exact AwSlot.
- intros b len a O Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Kept b len a O Cell).
Qed.
End Qc4L.
Module Qc4M.
Import Qat Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa QgU Qan QbX Qab Qau Qfq Qa0 Qa7 Qar.
Import alignment.
Import QbC QbA Qg5 Qhu QcR QcQ.
Import alignment.
Import Qfi QaC Qat QbS Qbi QZ Qaa QbA QazS QaT Qa0.
Theorem YhSC input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv peer:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in List.In peer tx_rows ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YeYm en last tx peer/\forall b len a,owns b len ->YA b len a ->lo<=w2n a ->memory last a=memory en a.
Proof.
intros owns InP;pose proof(YMY peer InP)as Fit;intros D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&Bg&Tg&Br&Tr&Warm&Gr&ND&Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YkD en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
split.
- split.
+unfold Yj;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+intros aw Slot off InOff.
destruct(Ybo en tx _ _ peer Tr InP)as(xs&q&ys&Eq& (_&Field) &W&Stride).
change(Yj en tx(record_offset peer)=Word(Yq q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Q)as((V&Wd&Wide&Live) &Apart).
assert(Seg:YV q(Yq q)88)by(left;auto).
destruct(YcF en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb&Min&End).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybz;right;right;right;right;right;auto. }
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold YU in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
assert(Off:off+8<=88)by(cbn in InOff;lia). unfold Yj;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros b len a B[L0 E]Lo;destruct(Bounds b len B)as(_&_&End);apply Old;lia.
Qed.
End Qc4M.
Module Qc4N.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qar Qa0 Qde QaT Qbk QZ QQ QG QJ QY Qab Qac QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaC QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfi Qb4D Q4N QI0 Qab QaT QU Qb7p QjH QcQ.
Import SourceSemantics Parameters.
Import Qb7q QUN Qb7 QcR Qan Qah Qai QaW Qb7s Qb7p Q4N QjH Qb7u QazS QaT Qa0 Qc4L Qc4M.
Theorem YhSD input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret peer:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in List.In peer tx_rows ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yiz s aw addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YeYm s t tx peer/\forall b len a,owns b len ->YA b len a ->lo<=w2n a ->memory t a=memory s a.
Proof.
intros owns InPeer D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(Yqj block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- split;[split|].
+exact(f_equal(fun z=>Yj z tx(record_offset peer))Eq).
+intros q Sq off O;exact(f_equal(fun z=>Yj z q off)Eq).
+intros b len a Own Cell Lo;exact(f_equal(fun z=>memory z a)Eq).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(YrX s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
destruct(YhSB en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv peer InPeer Me Te In Exec)as((Aw&Fields) &MarkW).
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:Yiz en aw addr)by(change(Yiz(Yl en)aw addr);rewrite Entry;exact Row).
destruct(Yey9 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf&_).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(Yks input ctxt s0 k out before _ D Root To),<-(Yks input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
destruct(YhSC input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret peer InPeer D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(YrX fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)RunW ltac:(lia))as((Bw&Later) &WitW).
assert(Bf:Yj before tx(record_offset peer)=Yj fin tx(record_offset peer))by(exact(f_equal(fun z=>Yj z tx(record_offset peer))Next)).
split;[split|].
+change(Yj(Yl t)tx(record_offset peer)=Yj(Yl s)tx(record_offset peer));rewrite Exit,<-Entry;exact(eq_trans Bw(eq_trans Bf Aw)).
+intros q Sq off O;change(Yj(Yl t)q off=Yj(Yl s)q off);rewrite Exit,<-Entry.
assert(Se:Yj en tx(record_offset peer)=Word q)by(change(Yj(Yl en)tx(record_offset peer)=Word q);rewrite Entry;exact Sq).
exact(eq_trans(Later q(eq_trans Bf(eq_trans Aw Se))off O)(eq_trans(f_equal(fun z=>Yj z q off)Next)(Fields q Se off O))).
+intros b len a Own Cell Lo;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(eq_trans(WitW b len a Own Cell Lo)(eq_trans(f_equal(fun z=>memory z a)Next)(MarkW b len a Own Cell))).
Qed.
End Qc4N.
Module Qc4O.
Import Qat Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa QgU QbX Qab Qau Qfq QeV QbM Qa0 Qa7 Qar.
Import alignment.
Import QcJ QbC QbA.
Import alignment.
Import Qmv Qfi Qat Qbi QbA Qauc Qzv QG Qaa Qab QazS QaT Qa0.
Theorem YhSE {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv spec:List.In spec tx_rows ->mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhT false)s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->evaluate(YhT false,s)=(Some(panSem.Return rv),t) ->YeYm s t tx spec/\forall a,88<=w2n a ->(w2n a+8<=w2n bs \/ (w2n a+8<=w2n arr+128/\(w2n a+8<=w2n buf \/w2n buf+64<=w2n a))) ->memory t a=memory s a.
Proof.
intros Member;pose proof(YMY spec Member)as Fit;intros M Base Root Low Before Hi Align KB(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Run.
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&_).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
set(prefix:=w2n arr+128-88).
set(pinned:=fun b k=>YNZ bs tx(old++fresh)b k \/(b=n2w 88/\k=prefix)).
assert(IdxEnd:w2n(Yq index)+88<=w2n hp)by(exact(proj2(Ydn s hp index _ _ Ready(or_introl(conj eq_refl eq_refl))))).
assert(Range:forall b k,Yu5 pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(q&In&Seg)]]|(-> & ->)]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G q In))as(L&W&Wide&Live);exact(YcF s hp _ _ _ _ Live L Wide b k Seg).
- unfold prefix;change(w2n(n2w 88:word 64))with 88;lia.
- unfold sourceBase in Low;lia. }
assert(Away:Yau(Yu5 pinned buf)index)by(intros b k q m[[A|(-> & ->)]|A]Seg;[exact(Apart _ _ _ _ A Seg)|left;unfold prefix;change(w2n(n2w 88:word 64))with 88;pose proof(Ydn s hp index q m Ready Seg);lia|exact(Scratch _ _ _ _ A Seg)]).
destruct(YeBC initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&_&_&_&_&_&_&Words).
split.
- split.
+unfold Yj;apply(Words tx 72);[left;right;left;auto|unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia|right;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
+intros aw Slot off In.
destruct(Ybo s tx _ _ spec Tr Member)as(xs&q&ys&Eq& (_&Field) &W&Str).
change(Yj s tx(record_offset spec)=Word(Yq q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Seg:YV q(Yq q)88)by(left;auto).
assert(Pin:pinned(Yq q)88)by(left;right;right;exists q;auto).
destruct(Range _ _(or_introl Pin))as(_&_&End).
assert(Own:YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
unfold Yj;apply(Words _ _ _ Pin);assert(off+8<=88)by(cbn in In;lia).
*unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
*rewrite Yo by(pose proof(w2n_lt hp);lia);destruct(proj2(proj1 G q Q)_ _ _ _ Own Seg);[right|left];lia.
- intros a Lo[End|(End&Outside)].
+apply(Words(n2w 88)(w2n bs+80-88));[left;left;auto|unfold YA;change(w2n(n2w 88:word 64))with 88;lia|left;lia].
+apply(Words(n2w 88)prefix);[right;auto|unfold YA,prefix;change(w2n(n2w 88:word 64))with 88;lia|exact Outside].
Qed.
End Qc4O.
Module Qc4P.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qa0 Qde QaT Qbk QZ QQ QG QJ Qaf QY Qab QU QT QN Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaC QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfi Qb4D Q4N QI0 Qab QaT QU Qb7p QjH QcQ.
Import SourceSemantics Parameters.
Import Qb7q Qb7 QcR Qan Qah Qai QbL9 QKI.
Import alignment.
Import QbLB Qaw QAg QbLC QazS QaT Qa0 Qc4N Qc4O.
Theorem YhSF input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret peer:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in List.In peer tx_rows ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yrd false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yiz s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->evaluate(Yrd false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YeYm s t tx peer.
Proof.
intros owns Tables InPeer D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YJ _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrX u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye4p false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:Yiz g aw addr)by(change(Yiz(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaF=Some(ValWord nib));now rewrite En).
pose proof(Yfoj input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as Ready.
destruct(YhSD input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v peer InPeer D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as(Rd&Rw).
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
destruct(YhSE start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret peer InPeer M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Frame m a After Ready)Alloc)as(Ad&Aw).
exact(YeYo s g t tx peer(YeYn s g tx peer En)(YeYo g m t tx peer Rd(YeYo m a t tx peer(YeYn m a tx peer After)(YeYo a z t tx peer Ad(YeYn z t tx peer Exit))))).
Qed.
End Qc4P.
Module Qc4Q.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qaa QbC Qa0 Qde QaT Qbk QZ QQ QG QJ QY Qab Qac QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaL QaC QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfi Qb4D Q4N QI0 Qab QaT QU Qb7p QjH QcQ.
Import SourceSemantics Parameters.
Import Qb7q QUN Qb7 QcR Qan Qah Qai QaW QbL9 QKI QboQ Qb7k Qav7 Q8E Qew QfA.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import QgI Qb6Y Qb7l QboR QAg QboS QaT Qa0 QazS Qc4P QbC Qat Qaa.
Theorem YhSG input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret peer:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in List.In peer tx_rows ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->reached YcB x index_body en ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Tables en ->aligned 3 buf ->YbG en msg ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->(Tables t/\YbG t msg) /\YeYm en t tx peer.
Proof.
intros owns Tables InPeer D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Init Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx.
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrX u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
set(Inv:=fun u=>(Tables u/\YbG u msg) /\YeYm en u tx peer).
assert(Transfer:forall u v,Yl v=Yl u ->Inv u ->Inv v)by(intros u v E((Tu&Su) &O);exact(conj(conj(Frame u v E Tu)(YnJ u v msg E Su))(YeYo en u v tx peer O(YeYn u v tx peer E)))).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
apply(Transfer(Yl t)t(eq_sym(Id t))).
refine(YeCV en buf Inv Me _ _ t ret KB(Transfer en _(Id en) (conj(conj Init Stable)(YeYn en en tx peer eq_refl)))Run).
- intros p a b Piece Reach Key Ev Ta.
pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YMe a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Transfer b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as((Ta' &Sa) &O).
destruct(Yexy a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Ev)as(Tb&Fd&Words).
split;[exact(conj Tb(Yexz a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Sa Ev))|].
apply(YeYo en a b tx peer O).
assert(Own:owns buf 64)by(left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]).
exact(YeYp a b bs tx msg fence first owns buf 64 peer InPeer(proj1 Ta')Own ltac:(lia)Hi Words).
- intros a b v Reach Key Ta Ev.
destruct(YgzG start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1 Init)KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib)).
{ rewrite(Yks input ctxt s0 k out a _ D Root OA), <-(Yks input ctxt s0 k out en _ D Root Out);exact Nib. }
change(reached index_body en(Yrd false)a)in Reach.
pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Transfer b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as((Ta' &Sa) &O).
split;[exact(YgzH input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Sa Ev ltac:(lia))|].
exact(YeYo en a b tx peer O(YhSF input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v peer InPeer D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Ev ltac:(lia))).
Qed.
End Qc4Q.
Module Qc4R.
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
Import QN QT QU Qa1 QaD Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcE QfC Qab QaP QQ Qbc Qfn QJ Qaf Q8E Qew Qeg QasP QasQ QKI QwM QaN.
Section BuilderIndex.
Context {F:Type}(storage:bool)(start:state 64 F)(buf:word 64)(P Q:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body storage).
Definition YhSH p:=forall s t rv,reached index_body start p s ->Ya s(strlit "kb")buf ->P(Yl s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->Q(Yl t).
Hypothesis Hit:forall u,P u ->Q u.
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,YBw p ->reached index_body start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yl s) ->locals t=locals s/\P(Yl t).
Hypothesis Miss:YhSH(Yrd storage).
Lemma YhSI p q:YBw p ->falls_through p=true ->YhSH q ->YhSH(Seq p q).
Proof.
intros Piece Fall Next s t rv At K Live Run;destruct(YaE _ _ _ _ _ Fall Run)as(mid&Put&Tail).
destruct(Key p s mid Piece(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K Put Live)as(L&G).
apply(Next mid t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put)));[unfold Ya;rewrite L;exact K|exact G|exact Tail].
Qed.
Lemma YhSJ retshape args g e:YhSH(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yrd storage))).
Proof.
intros s t rv At K Live Run;destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(YJ _ _(proj1 M)_ _ At)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(YwX _ mid val(YJ _ _(proj1 M)_ _ Enter)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yl pre=Yl s)by(exact Frame);rewrite Exit.
destruct(Ye4r _ _ _ _ _ _ _ _ Post Tail)as[H|(Visit&Body)].
- rewrite H,Fr;now apply Hit.
- apply(Miss pre last rv Visit);[unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K|now rewrite Fr|exact Body].
Qed.
End BuilderIndex.
Theorem YhSK {F}storage(start:state 64 F)(buf:word 64)(P Q:state 64 F->Prop): (forall u,P u ->Q u) ->mapped start -> (forall p s t,YBw p ->reached(builder_index_body storage)start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yl s) ->locals t=locals s/\P(Yl t)) ->YhSH storage start buf P Q(Yrd storage) ->forall t rv,FLOOKUP(globals start)Ybt=Some(ValWord buf) ->P(Yl start) ->evaluate(builder_index_body storage,start)=(Some(panSem.Return rv),t) ->Q(Yl t).
Proof.
intros Hit M Key Miss t rv B Live Run.
assert(At:reached(builder_index_body storage)start(builder_index_body storage)start)by(apply reached_root).
destruct storage;cbn[builder_index_body]in At,Run.
all:destruct(YC4 _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
all:destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
all:rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
all:change(FLOOKUP(globals start)Ybt=Some x)in Read;rewrite B in Read;injection Read as<-.
all:rewrite Final;change(Q(Yl last)).
all:lazymatch type of Tail with evaluate(?q,?en)=_=>lazymatch type of Miss with YhSH ?mode _ _ _ _ _=>assert(Prefix:YhSH mode start buf P Q q); [|exact(Prefix en last rv Visit(YaT _ _ _)Live Tail)]end end.
all:repeat first[solve[eapply YhSJ;[exact Hit|exact M|exact Miss]]|eapply YhSI;[exact Key|unfold YBw;auto 6|reflexivity|]].
Qed.
End Qc4R.
Module Qc4S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfi QQ Qab QT QJ Qp8 Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC Qhl Qar Qau QbM Qcv QZ Qa7 Qaa QaT QU QbS QbA QaP.
Import lemmas.
Import Qb7Q QbC QcJ Qat Qaa.
Import alignment.
Import SourceSemantics Parameters.
Import Qb7R Qb7S.
Import Qb7Z Qb7h Qzv QaP Qat Qaa Qcy Qdr QAj QbW.
Local Abbreviation allocation:=(YhT false).
Import Qb7k Q8E Qb7l ProtectedGlobal QaC Qcv Qbk QbC QbA QaT.
Import QW2.
Theorem YhSL {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YBw p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(p,s)=(None,t) ->forall X,YB7 s bs X ->YB7 t bs X.
Proof.
intros owns Piece M K Low Hi Plain Run X Cov.
destruct(Yexy s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final&Fd&Words).
destruct Plain as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Rest).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YvL k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
assert(Own:YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(Same:forall r,YaC s hp r ->(forall b len,YV r b len ->YU buf 64 b len) ->YC0 t(Yq r)=YC0 s(Yq r)).
{ intros r Rdy A;assert(S:YV r(Yq r)88)by(left;auto).
pose proof(Ydn s hp r _ _ Rdy S)as(_&End);specialize(A _ _ S).
assert(W:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yq r)off=Yj s(Yq r)off).
{ intros off O;unfold Yj;apply Words;assert(off+8<=88)by(cbn in O;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);unfold YU in A;lia. }
unfold YC0,YPF;repeat rewrite W by(cbn;tauto);reflexivity. }
intros h r P0 Rt Slot;assert(Select:exists q,YaC s hp q/\Yq q=Yq r/\(Yj s bs 72=Word(Yq q) \/FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq q))) /\(forall b len,YV q b len ->YU buf 64 b len)).
{ destruct Slot as[Bd|Ix].
- assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ _ YaJ B Member)as(xs&q&ys&Eq&Bind&_).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(proj2 Bind)as S;change(Yj s bs 72=Word(Yq q))in S.
assert(Kept:Yj t bs 72=Yj s bs 72)by(unfold Yj;apply Words;rewrite Yo by(pose proof(w2n_lt tx);lia);left;lia).
exists q;split;[exact(Strong q InQ(or_introl Q))|split;[congruence|split;[now left|intros b len S0;exact(proj2(proj1 G q InQ)buf 64 b len Own S0)]]].
- rewrite Gl,Name in Ix;injection Ix as E;exists ix;split;[exact Ready|split;[exact E|split;[now right|intros b len S;exact(Scratch buf 64 b len(conj eq_refl eq_refl)S)]]]. }
destruct Select as(q&Q&Id&Old&Away).
assert(E:r=q)by(rewrite<-(Yrl t h r(YaQ t h r Rt)),<-Id,(Same q Q Away);exact(Yrl s hp q(YaQ s hp q Q))).
subst r;exact(Cov hp q H Q Old).
Qed.
End Qc4S.
Module Qc4T.
Import QBz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab QT QJ Qp8 Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC Qhl Qar Qau Qae Qa7 Qaa QaT QU QbS QaP.
Import lemmas.
Import Qb7Q Qat Qaa.
Import alignment.
Import SourceSemantics Parameters.
Import Qb7R Qb7S QrE.
Import Qb7Z Qb7h Qzv QaP Qat Qaa Qdr Qb7V QAj Qk3.
Local Abbreviation allocation:=(YhT false).
Import Qb7k Q8E Qb7l ProtectedGlobal QaC QaT.
Import QW2 QCB QPb Qb89 Qbv Qks.
Theorem YhSM {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YBw p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->X buf 64 ->YB7 s bs X ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X s dir packet) ->YOl s dir buf ->evaluate(p,s)=(None,t) ->YdW t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X t dir packet) /\YrB s t/\ YOl t dir buf/\Y8(memory t)tx 40=Y8(memory s)tx 40.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Span Run.
pose proof(Y9L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yey1 s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X packet Piece M K Low Hi Xb Cov PlainStorage Run))as Next.
pose proof(Yd6 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
destruct(Yexy s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final&Fd&Words).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YKo s hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YvL k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Stop:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
assert(Ret:YaC t hp item).
{ destruct Ready60 as(Base&WidthI&Wide&Live);split;[exact Base|split;[exact WidthI|split;[exact Wide|]]].
apply(Yf3 s t hp hp _ _ _(table_lanes item)_ Live(N.le_refl _)WidthI eq_refl Dom Byte).
intros b len a Seg C;apply Words;specialize(Span hp item H Named(conj Base(conj WidthI(conj Wide Live)))b len Seg);unfold YA in C;lia. }
split;[|split;[exact(Yeyd s t hp hp item H Named Ready60 ltac:(now rewrite Gl)Ret)|split]].
- refine(Yeyg t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X hp parts records zones item Next _ _ Width60(conj Ret Guard));[|now rewrite Gl].
refine(Yp0 s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _)(or_introl eq_refl)(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)_).
intros b len Part a C;apply Words.
pose proof(Y6w X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb(proj1(proj2(proj2(proj2 Regions))))b len(or_intror Part))as Away.
unfold YA,YU in*;lia.
- apply(YeyU t dir buf hp item);[now rewrite Gl|exact Ret|exact(Span hp item H Named Ready60)].
- unfold Y8;rewrite(Words(tx+n2w 40)%w);[reflexivity|].
destruct Runtime as(h&os&fs&ws&_&_&_&_&Tx&_).
rewrite Yo by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qc4T.
Module Qc4U.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qa0 Qde QaT Qbk QZ QQ QG QJ QY Qab Qac QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaL QaC QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4D QI0 Qab QaT QU Qb7p QjH QcQ.
Import SourceSemantics Parameters.
Import Qb7q QUN Qb7 QcR Qan Qah Qai QaW QbL9 QKI QboQ Qav7 Q8E Qew QfA.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import QgI Qb6Y Qb7l QboR QAg QboS QaT Qa0 Qc4P Qat QW2 Qc4R Qk3 Qb7n Qb82 QMw Qb8H QPb QCB Qb87 Qb8C QQf QBz Qbv QbLH Qc4S Qc4T.
Theorem YhSN input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u Y=>YdW u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms Y u dir packet) /\ YOl u dir buf/\YsU u bs/\Y8(memory u)tx 40=Y8(memory en)tx 40/\YrB en u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->reached YcB x index_body en ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YB7 en bs X ->Reg en X ->aligned 3 buf ->YbG en msg ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(YjX en bs tx msg owns X ->YjX t bs tx msg owns Y) /\YB7 t bs Y/\Reg t Y.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X/\(YjX en bs tx msg owns X ->YjX a bs tx msg owns X) /\YB7 a bs X/\YbG a msg).
set(Post:=fun a=>exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(YjX en bs tx msg owns X ->YjX a bs tx msg owns Y) /\YB7 a bs Y/\Reg a Y).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YJM u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Yeyl u v dir buf E Span)(conj(YMP u v bs E S)(conj(eq_trans(f_equal(fun z=>Y8(memory z)tx 40)E)W)(YFG en u v OrU(YDA u v E))))). }
assert(Fr:forall a b,Yl b=Yl a ->Pre a ->Pre b).
{ intros a b E(T&Cx&Mk&A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YT9 a b bs tx msg owns X E(Cx Ce))(conj(Yey0 a b bs X E Mk)(YnJ a b msg E A)))). }
assert(After:forall a b,Yl b=Yl a ->Post a ->Post b).
{ intros a b E(Y&Ext&Cx&C&T);exists Y;exact(conj Ext(conj(fun Ce=>YT9 a b bs tx msg owns Y E(Cx Ce))(conj(Yey0 a b bs Y E C)(RegFrame a b Y E T)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
apply(After(Yl t)t(eq_sym(Id t))).
refine(YhSK false en buf Pre Post _ Me _ _ t ret KB(Fr en _(Id en)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))))Run).
- intros a(T&Trk&I0&_);exists X;exact(conj(fun b len O=>O)(conj Trk(conj I0 T))).
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YMe a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Fr b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YhSM a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhSL a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:YsU b bs).
{ apply(Yeyy a b bs Origin);[|exact(Yeyz b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFG en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yexz a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YeyP a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(YgzG start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib))by(rewrite(Yks input ctxt s0 k out a _ D Root OA),<-(Yks input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached index_body en(Yrd false)a)in Reach;pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(After b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(Yfor input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa Arg Slot Row Key Low Hi Align SpanA SepA Ev ltac:(lia))as(Origin&SpanB&SepB&WB&Y&Ext&Step&Covered&Done).
exists Y;exact(conj Ext(conj(fun Ce=>Step(Trk Ce))(conj Covered(conj Done(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFG en a b OrA Origin)))))))).
Qed.
End Qc4U.
Module Qc4V.
Import QBz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab QT QJ Qp8 Qay Qeg Qa9.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC QaL Qhl Qar Qau Qa0 Qae QZ Qa7 Qaa QaT QbS QbA QaP.
Import lemmas.
Import Qb7Q QhH Qat Qaa.
Import alignment.
Import SourceSemantics Parameters.
Import Qb7R Qb7S Qb7U Qb7V Qb7T Qk3 QrE Qb7W QPb Qb7Y QQm Qb89 QCB Qks Qbv.
Theorem YhSO {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X Y:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let key:=YD bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yal bs tx ->w2n key+52<=w2n arr+128 ->X key 52 ->(forall hp r,Yn s hp ->Ybj s hp r ->Yj s tx 40=Word(Yq r) ->forall b len,YV r b len ->X b len) ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X s dir packet) ->YOl s dir buf ->w2n key+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->w2n buf<=w2n(Y8(memory s)tx 40) ->evaluate(body,s)=(Some(panSem.Return rv),t) -> (forall hp top,Yn s hp ->Yn t top ->YexY hp top X Y) ->YdW t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms Y t dir packet) /\ YrB s t/\ YOl t dir buf/\ Y8(memory t)tx 40=Y8(memory s)tx 40.
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Span KeyFloor DirBuf BufTx RowFloor Run Ext.
pose proof(Y9L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Storage.
pose proof(Yd6 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Storage)as Plain.
pose proof(Yexb s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y packet M Sk Order Early Xkey Cover Storage Run Ext)as Next.
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct(Yftz s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp item rv M Sk Plain H Named Ready60(Span hp item H Named Ready60)KeyFloor DirBuf BufTx RowFloor Run)as(top&Pt&Al&Grow&NamedT&Live&Words).
destruct Runtime as(h&os&fs&ws&Ptr&A&L&BT&TF&FM&MF&FP&_&Ts&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before&After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo s tx _ _ spec T Member)as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row&Apart).
assert(Safe:forall p size,YV q p size ->YU key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply QhH.active_key_region)S)as Ap.
unfold YU in*;lia. }
destruct(YexU s t hp tx key q rv M H A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as(Top&KeptName&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Accounts as(_&Base&AC);destruct(YKo s hp dir _ _ AC)as(ks&ns&ord&half&AT).
split;cycle 1.
{ split;[exact(Yeyd s t hp top item H Named Ready60 NamedT Live)|].
split;[exact(YeyU t dir buf top item NamedT Live(Span hp item H Named Ready60))|].
unfold Y8;rewrite(Keep tx 72(tx+n2w 40)%w);[reflexivity| |lia| |right;lia| |].
- destruct(proj1 G q InQ)as((Lq&_)&_);destruct Dir as(_&_&LD&_);lia.
- lia.
- intros c k S;exact(Apart tx 72 c k(or_intror(conj eq_refl eq_refl))S).
- unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia. }
refine(Yeyg t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Live Guard)).
refine(Yp0 s t hp top dir parts parts records zones Dir M Dom Byte Pt(proj1 Grow)(or_introl eq_refl)KeptName _).
intros p len Piece a Cell;assert(Phys:YexV s hp dir registry R ks ns ord half parts records zones p len)by(now right).
destruct(YexW X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir p len Phys)as(Low&Width' &End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_&_&_&_&KeyPart);exact(Y6w X origin s hp dir registry R ks ns ord half parts records zones packet key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(Y6w X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cover hp q H Row(proj2 Slot)c k S)(Sep q InQ c k S)p len Phys).
Qed.
End Qc4V.
Module Qc4W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QasT Qae Qau QaP QbT QcA QG QQ QT QN QJ Qaf QY Qab QU Qdr QF9 Qav5 Qkb Qeg.
Open Scope N_scope.
Import QaT Qat QaL QZ Q6l QPY QfA QbW.
Import Qfi Qb6V Qawi Qih QdL SiteTracker.
Import Qb6W Qb6X QgI Qb6Y Qk3 Qb7d QW2 Qb7m Qb7n Qb7o QwL Qb8H Qb8C QQf Qbv Qb8J Qb8I.
Definition named_storage_index_covered {F}(s:state 64 F)(X:word 64->N->Prop):=forall hp st,Yn s hp ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq st)) ->YaC s hp st ->forall b len,YV st b len ->X b len.
Import QDm.
  Theorem YhSP {F}(start en b x z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 F->Prop):let Reg:=fun u X=>YPq u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in let Inv2:=fun u=>Inv u/\Carry u in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->reached Yba en Ybp b ->reached Ybp b YcB x -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->sourceBase<=w2n msg ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->YbG x msg -> (forall u v,Yl v=Yl u ->Carry u ->Carry v) -> (forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->Carry x ->YlG YcB x Inv2(YuC YewG) ->evaluate(YcB,x)=(None,z) ->Inv2 z.
Proof.
intros Reg Tables Inv Inv2 M Base Root Build Scan Range Low Rx Capture Init Stable CF CV Cx Rest Run.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)))as C.
assert(Frame:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X&Inc&T) &Su) & (Slot&Fields) &Early);split;[split;[exists X;split;[exact Inc|];destruct T as[T Mk];split;[exact(Yez5 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E T)|exact(YxT u v bs tx buf arr msg owns X E Mk)]|exact(YnJ u v msg E Su)]|].
split;[split|];[change(Yj(Yl v)tx 16=Yj x tx 16);now rewrite E|intros aw H off I;change(Yj(Yl v)aw off=Yj x aw off);rewrite E;exact(Fields aw H off I)|].
intros a W;change(memory(Yl v)a=memory x a);rewrite E;exact(Early a W). }
assert(Frame2:forall u v,Yl v=Yl u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Fns:YlG YcB x Inv2 account_scan_writer).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Other|Vec];[exact(Rest _ _ _ _ _ _ _ Here Call Other Entry _ _ Exec Pre)|].
destruct Pre as[Pre CPre].
pose proof(YeS YcB x site caller f args body ls rt(Yaa _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Yda _ _ _ _ C Here)in Look.
unfold YuC in Vec;apply existsb_exists in Vec as(name&Ns&Eq);apply bool_decide_spec in Eq;subst name.
assert(Target:List.In(f,body)Ysk).
{ change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))in Ns;destruct Ns as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];cbn[Ysk List.In];auto. }
set(u:=set_locals ls(dec_clock caller))in*.
destruct(Frame(Yl caller)u eq_refl Pre)as((Avail&Su) &Ret&Early).
destruct Avail as(X&Inc&Facts).
destruct(proj1 Facts)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as T.
destruct(Y0b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)as(Group&Cat).
pose proof(Yez1 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret)as Next.
destruct(Yez2 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret Span)as(Origin&SpanT&Word).
pose proof(Yey3 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret)as Adv.
assert(SepT:YsU last bs).
{ apply(Yeyy u last bs Origin);[|exact(Yeyz last bs tx msg fence first owns(proj1 Next))|exact Apart].
intros h r P R S W CW;exact(Adv W CW h r P R S). }
assert(FloorT:w2n buf<=w2n(Y8(memory last)tx 40))by(now rewrite Word).
assert(Good:Reg last X)by(exact(conj Next(conj SpanT(conj SepT(conj FloorT(Yez3 u last X X Origin(fun _ _ O=>O)CovIx)))))).
destruct(YewF start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Group Cat Rx Capture Ret)as(Keep&Slot&Fields).
enough(Old:Inv last).
{ split;[exact(Frame last(Yl last)eq_refl Old)|exact(CF last(Yl last)eq_refl(CV u last f vs body ls rt rv Target Look At Exec(Frame(Yl caller)u eq_refl Pre)Old(CF(Yl caller)u eq_refl CPre)))]. }
split;[split;[exists X;split;[exact Inc|];split;[exact Good|destruct(proj2 Facts)as(Mk&Buf&Prefix&Index&LC);split;[exact(Yexq start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret Mk)|exact(conj Buf(conj Prefix(conj(Yey3 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X Index)(Yey8 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X LC))))]]|exact(YewH start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec T Su Rx Capture Ret)]|split;[split|]].
- exact(eq_trans Slot(proj1 Ret)).
- intros aw H off I;rewrite(Fields aw ltac:(now rewrite(proj1 Ret))off I);exact(proj2 Ret aw H off I).
- intros a W;destruct(Range a W)as(L&U);exact(eq_trans(Keep a L U)(Early a W)). }
assert(Calls:YlG YcB x Inv2(fun f=>YuC scan_readers f||account_scan_writer f)).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(Fns _ _ _ _ _ _ _ Here Call Writer Entry _ _ Exec Pre)].
eapply(YeFr YcB x Inv2[]C);[intros site0 caller0 f0 args0 body0 ls0 rt0 R0 C0 Bad;discriminate Bad|exact Here|exact Call|apply Bool.orb_true_iff;now left|exact Entry|exact Exec|exact Pre]. }
apply(Frame2(Yl z)z eq_refl).
apply(Y0Q YcB x Inv2 C(fun _=>false)_ Calls ltac:(intros p Bad;discriminate Bad)_ checked_account_scan_writers _ _ _(lr0 _ _)Run Logic.I).
apply(Frame2 x(Yl x)eq_refl);split;[split;[exact(conj Init Stable)|split;[split;intros;reflexivity|intros;reflexivity]]|exact Cx].
Qed.
End Qc4W.
Module Qc4X.
Import Qbv QBz Qc4H Qc4I QW2 QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q4N Q6l QaQ QQ QG QY Qab Qac QN QT Qaf QJ Qp8 Qb7 Qay Qeg Qkb Qa9 Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4C Qb7R QaC QZ Qat QbS QU QbT QfA Qih QcA QfD Qaf SiteTracker Q4N QJ.
Import alignment.
Import Qc4D QAg QgI Qb6Y QboP QUh QauL Qew QcR Qan Qai QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4E Qc4F QwL Qb7Y Qk3 QPY Qau Qb7d Qb7Z Qc4J Qc4Q QDm Qc4U Qc4V QCB QQf Qb8H Qc4W.
  Theorem YhSQ input ctxt s0 k out en b x z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in let Inv2:=fun u=>Inv u/\Carry u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->reached Ybp b YcB x ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Ygt pl bo a) ->sourceBase<=w2n msg ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG x msg -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z -> (forall u v,Yl v=Yl u ->Carry u ->Carry v) -> (forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) -> (forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(Yl caller) ->Inv(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) -> (forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(Yl caller) ->Inv(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->Carry x ->evaluate(YcB,x)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 D start Base Root Sys Build Scan KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Init Key Nib lo L F I Before Hi Align Stable Words U P Cut CF CV CIdx CCode Cx Run.
destruct Init as(X0&Inc0&Initial&Mark0);pose proof(Yd6 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Initial))as Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Scan))as ToScan.
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YJ _ _(proj1 M)_ _ Sx)as C.
refine(YhSP start en b x z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns wanted seed Carry M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Scan Range Msg(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Capture(ex_intro _ X0(conj Inc0(conj Initial Mark0)))Stable CF CV Cx _ Run).
intros site caller f args cmd ls rt Here Call Allowed Entry fin rv Ev[Pre CPre].
change(bool_decide(f=strlit "idx_start_account") ||YuC[strlit "get_code"]f=true)in Allowed.
apply Bool.orb_true_iff in Allowed as[Idx|Code].
- apply bool_decide_spec in Idx;subst f.
pose proof(YeS YcB x site caller _ args cmd ls rt(Yaa _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Yda _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_idx_start_account).
set(u:=set_locals ls(dec_clock caller))in*.
pose proof(YhS3 start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybt=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))Ybt=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaF=Some(ValWord nib));now rewrite Fr).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(YhS2 input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init)) (YrX x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YnJ x u msg Fr Stable)Ev ltac:(lia))as((Tf&Sf) &Obs).
destruct(Yez5 x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X0 Fr Initial)as(Input&Span&Apart&ReadFloor&CovIx).
destruct(YxT x u bs tx buf arr msg owns X0 Fr Mark0)as(MkX&Xb&Xp&IndexCov&LookupCov).
set(prefix:=w2n arr+128-88);assert(Wide:lo<=88+prefix)by(unfold prefix;lia).
destruct(YhSN input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X0 prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Xb Xp Wide IndexCov(conj Input(conj Span(conj Apart(conj eq_refl(YDA u u eq_refl)))))Align(YnJ x u msg Fr Stable)Ev ltac:(lia))as(Y&Ext&LookupAfter&NewIndexes&Got&NewSpan&NewSep&Eq40&EndOrigin).
assert(FloorT:w2n buf<=w2n(Y8(memory fin)tx 40))by(now rewrite Eq40).
assert(PrevMk:Yexo u bs tx Y)by(destruct MkX as(Key0&Cover);split;[exact(Ext _ _ Key0)|intros h r H R S b0 len Piece;exact(Ext _ _(Cover h r H R S b0 len Piece))]).
destruct(YhSG input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(Build_record_table 40 52 56 8)ltac:(cbn;tauto)D Root ToScan At Ku Nu L F I Before Hi U P Capture(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init)) (YrX x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YnJ x u msg Fr Stable)Ev ltac:(lia))as(_&Peer).
pose proof(YhS9 u fin bs tx msg fence first owns Y(proj1(YrX x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init))Peer PrevMk)as Mk.
enough(Old:Inv(Yl fin))by(exact(conj Old(CIdx caller ls fin rv At Ev ltac:(lia)Pre Old CPre))).
split;[split;[exists Y;split;[intros p k0 A0;exact(Ext p k0(Inc0 p k0 A0))|];split;[|exact(YxT fin(Yl fin)bs tx buf arr msg owns Y eq_refl(conj Mk(conj(Ext _ _ Xb)(conj(Ext _ _ Xp)(conj NewIndexes(LookupAfter LookupCov))))))];exact(Yez5 fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y eq_refl(conj Got(conj NewSpan(conj NewSep(conj FloorT(Yez3 u fin X0 Y EndOrigin Ext CovIx))))))|exact(YnJ fin(Yl fin)msg eq_refl Sf)]|].
pose proof(Yu2 x u fin tx(Yfd owns lo bs arr buf) (YE0 x u tx _ Fr)Obs)as(Dsc&W).
split;[exact Dsc|intros a Own;exact(W a(Words a Own))].
- unfold YuC in Code;apply existsb_exists in Code as(nm& [<-|[]] &E);apply bool_decide_spec in E;subst f.
pose proof(YeS YcB x site caller _ args cmd ls rt(Yaa _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Yda _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_get_code).
set(u:=set_locals ls(dec_clock caller))in*.
pose proof(reached_trans _ _ _ _ _ _ ToScan At)as To.
pose proof Pre as PreKeep;destruct Pre as(((X&Inc&T&Mk) &Sc) & (Slot&Fields) &Early).
destruct(Yez5(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Y9L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Plain.
destruct(YxT(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as(Cover&Xb&Xp&Cov&LC).
pose proof(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(YoU input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct(Yexr u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet Mu Sk Ord Low Cover Plain Ev)as(_&Mf).
destruct(YhSO u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Yg0 u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yexc u fin hp top X H T))as(Done&Origin&NewSpan&Eq40).
assert(FloorT:w2n buf<=w2n(Y8(memory fin)tx 40))by(now rewrite Eq40).
assert(NewSep:YsU fin bs).
{ apply(Yeyy u fin bs Origin);[|exact(Yeyz fin bs tx msg fence first owns(proj1 Done))|exact Apart].
intros heap1 row1 Hp1 Ready1 Slot1 Zone CZ;exact(YhS8 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Zone Mu Sk Ord Low Tu Ev CZ heap1 row1 Hp1 Ready1 Slot1). }
pose proof(YhS8 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Mu Sk Ord Low Tu Ev Cov)as CI.
assert(CY:YB7 fin bs(Yg0 u fin X))by(intros hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece;left;exact(CI hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece)).
pose proof(YhS5 u fin bs pl rows n bo arr tx log buf packet stop msg fence first rv X(Yg0 u fin X)Mu Sk Ord(proj1 Tu)LC(fun p len O=>or_introl O)Mf Ev)as FinalCov.
pose proof(YhS4 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(YnJ(Yl caller)u msg eq_refl Sc)Ev)as Sf.
destruct(YhS1 input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv D Root To Ord Low PL BO BOend Tu Ev)as((Slot' &Fields') &W).
enough(Old:Inv(Yl fin))by(exact(conj Old(CCode caller ls fin rv At Ev PreKeep Old CPre))).
split;[split;[exists(Yg0 u fin X);split;[intros p k0 A0;exact(or_introl(Inc p k0 A0))|];split;[exact(Yez5 fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Done(conj NewSpan(conj NewSep(conj FloorT(Yez3 u fin X(Yg0 u fin X)Origin(fun _ _ A=>or_introl A)CovIx))))))|exact(YxT fin(Yl fin)bs tx buf arr msg owns _ eq_refl(conj Mf(conj(or_introl Xb)(conj(or_introl Xp)(conj CY FinalCov)))))]|exact(YnJ fin(Yl fin)msg eq_refl Sf)]|].
split;[split|];[exact(eq_trans Slot' Slot)|intros aw H off J;exact(eq_trans(Fields' aw(eq_trans Slot H)off J)(Fields aw H off J))|].
intros a A;exact(eq_trans(W a(Selected a A))(Early a A)).
Qed.
End Qc4X.
Module Qc4Y.
Import QwL QW2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6l QQ QG QY Qab QN QT Qaf QJ Qp8 Qb7 Qay QeP Qeg Qa9 Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4C Qb7R QaC QZ Qat QbS QU QbT QfA QcA QfD Qaf SiteTracker QeP QJ.
Import alignment.
Import Qc4D QAg QgI Qb6Y QboP QUh QauL Qew QcR Qan Qai QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4E Qc4F.
Import panLang.
Import Qc4G QUH QcE QfC Qag QUN QAg Qau QaT QbA Qa0.
Local Abbreviation YHu:=(While outer_guard YcB).
Import Qk3 QPY Qau QDm Qc4X.
  Theorem YhSR input ctxt s0 k out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW b u tx/\forall a,wanted a ->memory u a=memory b a in let Inv2:=fun u=>Inv u/\Carry u in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->reached Ybp b YHu first_head ->Yl first_head=Yl b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Ygt pl bo a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z -> (forall u v,Yl v=Yl u ->Carry u ->Carry v) -> (forall x,reached Ybp b YcB x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) -> (forall x,reached Ybp b YcB x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) -> (forall x,reached Ybp b YcB x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->Carry b ->evaluate(YHu,first_head)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 InvX D start Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys Build)as OutB.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root OutB))as Cb.
destruct Init as(X0&Inc0&Strong&Mark0);pose proof(Yd6 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Strong))as Init.
destruct(proj1 Init)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Row&_).
destruct(Ybo b tx tx_rows fs(Build_record_table 16 20 24 32)Row(or_intror(or_introl eq_refl)))as(pre&item&post&_& (Cell&_)).
assert(Frame:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X&Inc&Tu&Mk) &Su) &Dsc&W).
split;[split;[exists X;split;[exact Inc|];split;[|exact(YxT u v bs tx buf arr msg owns X E Mk)];exact(Yez5 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Tu)|exact(YnJ u v msg E Su)]|].
exact(Yu2 b u v tx wanted(conj Dsc W)(YE0 u v tx wanted E)). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(Frame2:forall u v,Yl v=Yl u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Start:Inv(Yl first_head)).
{ apply(Frame b _(eq_trans(Id first_head)Entry));exact(conj(conj(ex_intro _ X0(conj Inc0(conj Strong Mark0)))Stable)(YE0 b b tx wanted eq_refl)). }
assert(Start2:Inv2(Yl first_head))by(exact(conj Start(CF b _(eq_trans(Id first_head)Entry)Cb0))).
assert(Step:YGB YHu first_head Inv2 YcB).
{ intros x u r It Ev Normal[Prior CPrior].
pose proof(CF _ x(eq_sym(Id x))CPrior)as CPx.
pose proof(YiI YcB account_scan_normal_fallthrough x u r Ev)as Ordinary.
assert(Er:r=None)by(destruct r as[[]|];cbn in Ordinary,Normal;tauto);subst r.
destruct(Frame _ x(eq_sym(Id x))Prior)as((Tx&Sx) &Dsc&W).
pose proof(reached_trans _ _ _ _ _ _ Visit It)as At.
pose proof(YeAn b x tx(Yq item)Cb Ts Cell At)as Saved.
assert(Capture:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ intros aw Arg;unfold Ya in Saved,Arg;rewrite Saved in Arg;injection Arg as<-;exact(eq_trans(proj1 Dsc)(proj2 Cell)). }
assert(Kx:FLOOKUP(globals x)Ybt=Some(ValWord buf)).
{ rewrite(proj2(Yaj _ _(proj1 builder_key_checks)_ _ _ _ Cb account_scan_key_scope At));exact KB. }
assert(Nx:FLOOKUP(globals x)YaF=Some(ValWord nib)).
{ rewrite(Yks input ctxt s0 k out x _ D Root(reached_trans _ _ _ _ _ _ OutB At)),<-(Yks input ctxt s0 k out b _ D Root OutB);exact Nib. }
pose proof(YaP _ _ _ _ It)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(YhSQ input ctxt s0 k out en b x u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry D Base Root Sys Build At KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Tx Kx Nx L F I Before Hi Align Sx Words U P ltac:(lia)CF(LV x At Capture Tx Kx Nx) (LI x At Capture Tx Kx Nx) (LC x At Capture Tx Kx Nx)CPx Ev)as((End&Du&Wu) &Cu).
apply(Frame2 u _(Id u));exact(conj(conj End(Yu2 b x u tx wanted(conj Dsc W)(conj Du Wu)))Cu). }
apply(Frame2 _ z(eq_sym(Id z))).
exact(YbkH YHu first_head Inv2 outer_guard YcB Step first_head z None(reached_root _ _)Run Logic.I Start2).
Qed.
End Qc4Y.
Module Qc4Z.
Import QwL QW2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6l QQ QG QY Qab QN QT Qaf QJ Qp8 Qb7 Qay Qeg Qa9 Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4C Qb7R QaC QZ Qat QbS QU QbT QfA QcA QfD Qaf SiteTracker QJ.
Import alignment.
Import Qc4D QAg QgI QboP QUh QauL Qew QcR Qan Qai QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4E Qc4F.
Import panLang.
Import Qc4G QfC QAg QaT.
Local Abbreviation YHu:=(While outer_guard YcB).
Import QCx QL7 QPY Qau QDm Qc4Y.
  Theorem YhSS input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Ygt pl bo a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final -> (forall u v,Yl v=Yl u ->Carry u ->Carry v) -> (forall x,reached Ybp b YcB x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) -> (forall x,reached Ybp b YcB x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) -> (forall x,reached Ybp b YcB x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->Carry b ->evaluate(Ybp,b)=(None,final) ->exists mid,reached Ybp b YbH mid/\(Inv mid/\Carry mid) /\ (Yqh mid ->Yl final=Yl mid) /\exists last ret,evaluate(YbH,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as C.
destruct(YeAA b final C Run)as(first_head&mid&Visit&Entry&Loop&Tail&Empty&Last).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Loop in Time;cbn[snd]in Time.
exists mid;split;[exact Tail|split;[|exact(conj Empty Last)]].
exact(YhSR input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry D Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P ltac:(lia)CF LV LI LC Cb0 Loop).
Qed.
End Qc4Z.
Module Qc4a.
Import ProtectedGlobal.
Import QeV Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qar Qae Qaa QbC Qa0 Qde QbA QaT Qbk QZ QQ QG QJ QY Qab Qac QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QbW Qcy QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaL QaC Qcv Qcy QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4D QI0 Qab QaT QU Qb7p QjH QcQ.
Import SourceSemantics Parameters.
Import Qb7q QUN Qb7 QcR Qan Qah Qai QaW QbL9 QKI QboQ Qav7 Q8E Qew QfA.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import QgI Qb6Y Qb7l QboR QAg QboS QaT Qa0 Qc4P QbC Qat Qaa QW2 Qc4R Qk3 Qb7n Qb82 QMw Qb8H QPb QCB Qb87 Qb8C QQf QBz Qbv QbLH Qc4S Qc4T QWX Qlr Qoq Qa7.
  Theorem YhST input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u Y=>YdW u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms Y u dir packet) /\ YOl u dir buf/\YsU u bs/\Y8(memory u)tx 40=Y8(memory en)tx 40/\YrB en u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->reached YcB x index_body en ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YB7 en bs X ->Reg en X ->aligned 3 buf ->YbG en msg ->(forall h b len,Yn en h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) -> (forall b len,K b len ->YU b len buf 64) -> (forall h r,Yn en h ->Ybj en h r ->Yj en bs 72=Word(Yq r) ->Yau K r) -> (forall h r,Yn en h ->YaC en h r ->FLOOKUP(globals en)(Yaf false)=Some(ValWord(Yq r)) ->Yau(Yu5 K buf)r) ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycd K en t.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable KBd KBf K72 KAI Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X/\(YjX en bs tx msg owns X ->YjX a bs tx msg owns X) /\YB7 a bs X/\YbG a msg).
set(Same:=fun a:state 64 HostMemory.HostMemory=>(forall key,FLOOKUP(globals a)key=FLOOKUP(globals en)key) /\memaddrs a=memaddrs en/\be a=be en/\forall c,(w2n c+8<=w2n buf \/w2n buf+64<=w2n c) ->memory a c=memory en c).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YJM u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Yeyl u v dir buf E Span)(conj(YMP u v bs E S)(conj(eq_trans(f_equal(fun z=>Y8(memory z)tx 40)E)W)(YFG en u v OrU(YDA u v E))))). }
assert(Fr:forall a b,Yl b=Yl a ->Pre a ->Pre b).
{ intros a b E(T&Cx&Mk&A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YT9 a b bs tx msg owns X E(Cx Ce))(conj(Yey0 a b bs X E Mk)(YnJ a b msg E A)))). }
assert(SameFr:forall a b,Yl b=Yl a ->Same a ->Same b).
{ intros a b E(G&Dm&Bm&Mm);split;[intro gk;change(FLOOKUP(globals(Yl b))gk=FLOOKUP(globals en)gk);rewrite E;exact(G gk)|split;[change(memaddrs(Yl b)=memaddrs en);rewrite E;exact Dm|split;[change(be(Yl b)=be en);rewrite E;exact Bm|intros c Cc;change(memory(Yl b)c=memory en c);rewrite E;exact(Mm c Cc)]]]. }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
  pose proof Initial as(Ren&SpanEn&SepEn&_&_).
pose proof(proj1 Ren)as(hen&os&fs&ws&Hen&_&Mx&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&_).
destruct(Ybo en bs _ _ YaJ Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(BufOwn:owns buf 64)by(left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]).
assert(QBuf:forall c w,YV q c w ->YU c w buf 64).
{ intros c w S;pose proof(proj2(proj1 Gr q Iq)buf 64 c w BufOwn S)as A;unfold YU in*;lia. }
destruct(proj2 Ren)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&_&ReadyAI&_&BufAI&_).
assert(hc=hen)by(unfold Yn in Pc,Hen;rewrite Hen in Pc;now injection Pc);subst hc.
assert(Moved:forall a,Same a -> (forall h b len,Yn a h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) /\ (forall h r,Yn a h ->Ybj a h r ->Yj a bs 72=Word(Yq r) ->Yau K r) /\ (forall h r,Yn a h ->YaC a h r ->FLOOKUP(globals a)(Yaf false)=Some(ValWord(Yq r)) ->Yau(Yu5 K buf)r)).
{ intros a(Ga&Da&Ba&Ma).
assert(HA:forall h,Yn a h ->h=hen)by(intros h H;unfold Yn in H,Hen;rewrite Ga,Hen in H;now injection H).
split;[intros h b len H Kb;rewrite(HA h H);exact(KBd hen b len Hen Kb)|split].
- intros h r H R Gr72;rewrite(HA h H)in R.
destruct(proj1(proj1 Gr q Iq))as(Lq&Wq&Wideq&Cq).
assert(Rqa:Ybj a hen q).
{ split;[exact Lq|split;[exact Wq|split;[exact Wideq|]]].
refine(Yl6 en a hen hen _ _ _(table_lanes q)_ Cq(N.le_refl _)Wq eq_refl Da Ba _).
intros b bn c S C;apply Ma;destruct(QBuf b bn S);destruct C;lia. }
assert(Cell:Yj a bs 72=Yj en bs 72).
{ unfold Yj;apply Ma;rewrite Yo by(pose proof(w2n_lt buf);lia);left;lia. }
assert(r=q).
{ apply(Ya8 a hen hen r q R Rqa);pose proof(proj2 Slot72)as G72;change(Yj en bs 72=Word(Yq q))in G72;rewrite Cell,G72 in Gr72;now injection Gr72. }
subst r;exact(K72 hen q Hen(proj1(proj1 Gr q Iq))(proj2 Slot72)).
- intros h r H R N;rewrite(HA h H)in R.
destruct ReadyAI as(La&Wa&Widea&Ca).
assert(Raa:YaC a hen ai).
{ split;[exact La|split;[exact Wa|split;[exact Widea|]]].
refine(Yf3 en a hen hen _ _ _(table_lanes ai)_ Ca(N.le_refl _)Wa eq_refl Da Ba _).
intros b bn c S C;apply Ma;pose proof(BufAI buf 64 b bn(conj eq_refl eq_refl)S)as A;unfold YU in A;destruct C;lia. }
assert(r=ai).
{ apply(Ya8 a hen hen r ai(YaQ a hen r R)(YaQ a hen ai Raa)).
rewrite Ga,NameAI in N;now injection N. }
subst r;exact(KAI hen ai Hen(conj La(conj Wa(conj Widea Ca)))NameAI). }
cut(Ycd K en(Yl t));[intros Kt b0 len c Kb C;exact(Kt b0 len c Kb C)|].
refine(YhSK false en buf(fun a=>Pre a/\Same a)(fun a=>Ycd K en a)_ Me _ _ t ret KB(conj(Fr en _(Id en)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))))(SameFr en _(Id en)(conj(fun _=>eq_refl)(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))))Run).
- intros a(_& (_&_&_&Ma))b0 len c Kb C;apply Ma;pose proof(KBf b0 len Kb)as A;unfold YU in A;destruct C;lia.
- intros p a b Piece Reach Key Ev(Ta&Sa0);pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(YMe a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Around).
split;[exact Loc|split;cycle 1].
{ apply(SameFr b _(Id b));destruct(SameFr(Yl a)a(eq_sym(Id a))Sa0)as(Ga&Da&Ba&Mm).
destruct(evaluate_invariants _ _ _ _ Ev)as(Db&_&Bb&_).
split;[intro gk;rewrite<-(Ga gk);refine(ProtectedGlobal.globals_check_sound gk _(YvL gk 5)p _ a b _(proj1 Ma)Ev);destruct Piece as[->|[->| ->]];reflexivity|].
split;[rewrite Db;exact Da|split;[rewrite Bb;exact Ba|intros c Cc;rewrite(Around c Cc);exact(Mm c Cc)]]. }
clear Loc Around.
apply(Fr b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YhSM a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhSL a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:YsU b bs).
{ apply(Yeyy a b bs Origin);[|exact(Yeyz b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFG en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yexz a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YeyP a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key(Ta&Sa0)Ev.
pose proof(SameFr(Yl a)a(eq_sym(Id a))Sa0)as Sa.
destruct(YgzG start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib))by(rewrite(Yks input ctxt s0 k out a _ D Root OA),<-(Yks input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached index_body en(Yrd false)a)in Reach;pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa1).
pose proof(Moved a Sa)as(MB&M72&MAI).
pose proof(Yfos input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix K D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa1 Arg Slot Row Key Low Hi Align SpanA SepA MB KBf M72 MAI Ev ltac:(lia))as KeepAB.
intros b0 len c Kb C;change(memory b c=memory en c);rewrite(KeepAB b0 len c Kb C).
apply(proj2(proj2(proj2 Sa)));pose proof(KBf b0 len Kb)as A;unfold YU in A;destruct C;lia.
Qed.
End Qc4a.
Module Qc4b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qp8 Qbv Qae Qau QaP QT QJ Qab Qdr Qav5 Qeg.
Open Scope N_scope.
Import QaT QbA Qat Qbk QaL Qcv QZ Qcy Qauv QfA QbW Qag Qk3 Qa7.
Example vector_storage_index_closed:forallb(Qag.entry_ok(Yaf true)YeC6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qk3 QbA.
  Lemma YhSU {F}(v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra:YdW v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->forall h r,Yn v h ->Ybj v h r ->Yq r=Y8(memory v)bs 72 ->YaC v h r.
Proof.
intros(_&hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&_)h r H R E.
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ybo v bs _ old YaJ B ltac:(apply List.in_or_app;right;now left))as(pre&q&post&Eq& ((_&Gq) &_)).
assert(Iq:List.In q old)by(rewrite Eq;apply List.in_elt).
assert(O:record_offset YaJ=72)by(vm_compute;reflexivity).
rewrite O in Gq.
pose proof(Strong q(List.in_or_app _ _ _(or_introl Iq))(or_introl Iq))as Rq.
assert(r=q).
{ apply(Ya8 v hp hp r q R(YaQ v hp q Rq)).
rewrite E;change(theWord(Yj v bs 72)=Yq q);rewrite Gq;reflexivity. }
subst r;exact Rq.
Qed.
  Import SourceSemantics.
    End Qc4b.
Module Qc4c.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qas3 QaP QCr QZA Qae QbW Qcy QZ Qau Qar.
Open Scope N_scope.
Lemma YhSV {F}(s t:state 64 F)bs bo buf X hp r ix:YlS s bs bo buf X ->Yn s hp ->Ypj s hp bo bo bs r ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq ix)) ->Yav ix=60 ->YaC s hp ix ->Yj t bs 72=Yj s bs 72 ->FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true) -> (forall a,YA(Yq r)88 a ->memory t a=memory s a) -> (forall a,YA(Yq ix)88 a ->memory t a=memory s a) -> (forall h,Yn t h ->forall b len,X b len ->w2n b+len<=w2n h) ->YlS t bs bo buf X.
Proof.
intros Geometry H Ret Name W R Field Index Hr Hi Bound.
destruct(Geometry hp r ix H Ret Name W R)as(Old&Buf&AR&AI).
pose proof Ret as(_&Slot&_&_&_&Rr&_).
intros top q ni Pt Read N _ Rt.
destruct Read as(_&TSlot&_&_&_&Rq&_).
assert(A:Yq q=Yq r).
{ pose proof(proj2 TSlot)as T;rewrite Field,(proj2 Slot)in T;now injection T. }
assert(B:Yq ni=Yq ix)by(rewrite Index,Name in N;now injection N).
pose proof(YGU s t hp top r q Rr Rq A Hr)as ->.
pose proof(YGU s t hp top ix ni(YaQ s hp ix R)(YaQ t top ni Rt)B Hi)as ->.
split;[|exact(conj Buf(conj AR AI))].
intros b len Part;specialize(Old b len Part);specialize(Bound top Pt b len Part);lia.
Qed.
Import Qab QasK QayG QT QJ.
Lemma YXO {F}(s t:state 64 F)bs bo buf X:Yl t=Yl s ->YlS s bs bo buf X ->YlS t bs bo buf X.
Proof.
intros Frame Facts hp r ix Heap Read Name Width Ready.
apply(Facts hp r ix).
- change(Yn(Yl s)hp);rewrite<-Frame;exact Heap.
- exact(Y8w t s hp bo bo bs r(eq_sym Frame)Read).
- change(FLOOKUP(globals(Yl s))(Yaf true)=Some(ValWord(Yq ix)));rewrite<-Frame;exact Name.
- exact Width.
- exact(ready_frame t s hp ix(eq_sym Frame)Ready).
Qed.
End Qc4c.
Module Qc4d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qar Qae Qaa Qau QaP QT QJ Qab Qdr Qav5 Qeg.
Open Scope N_scope.
Import QaT Qat QZ QfA QbW.
Import SiteTracker.
Import Qk3 Qb7n QwL QZA QDm Qb8P Qlr Qbou Qc4c QCr QCB.
Theorem YhSW {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X(Extra:word 64->N->Prop):let Reg:=fun u=>YdW u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yms X u dir packet)in Reg s ->Reg t ->Ydf s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->named_storage_index_covered s X ->(forall b len,Extra b len ->X b len) ->YlS s bs bo buf Extra ->Ycd X s t ->FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true) ->YlS t bs bo buf Extra.
Proof.
intros Reg Rs Rt Work Order Floor L Before Fit Named Cover Peers Kept Name.
destruct(YWP s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X Rs Work Order Floor L Before Fit)as(origin&registry&R&ks&ns&ord&half&parts&records&zones&hp&r&ix&Ni&Size& (Ri&_) &H&_&_&_&_&_&Bind&Ready&_&_&_&_&_&Ret&_).
pose proof Work as(_&_&_&Index&Lookup).
pose proof(proj1 Rs)as(h&os&fs&ws&Hh&_&_&_&Tx&_&_&_&_&_&B&T&W&Group&_).
specialize(Lookup h os fs ws Hh B T W Group).
apply(YhSV s t bs bo buf Extra hp r ix Peers H Ret Ni Size Ri);[|exact Name| | |].
- unfold Yj;destruct(Lookup(bs+n2w 72)%w ltac:(left;unfold YA;rewrite Yo by(pose proof(w2n_lt tx);lia);lia))as(b&len&O&C);exact(Kept b len _ O C).
- intros a C;apply(Kept(Yq r)88 a);[exact(Index hp r H Ready(or_introl(proj2 Bind))_ _(or_introl(conj eq_refl eq_refl)))|exact C].
- intros a C;apply(Kept(Yq ix)88 a);[exact(Named hp ix H Ni Ri _ _(or_introl(conj eq_refl eq_refl)))|exact C].
- intros ht Pt b len Part.
destruct Rt as(_&h0&pts&recs&zs&old&fresh&idx&P&Dir0&B0&T0&G0&Strong0&Sep0&Name0&Width0&Start0&Ready0&IXapart&Scratch&SI&Floor0&Limit&Regions& (Heat& (origin0&registry0&reg0& ((St&XS&Frozen) &_) &_) &index0&_) &IX).
unfold Yn in Pt,P;rewrite P in Pt;injection Pt as<-.
exact(proj1(proj2(proj2(XS b len(Cover b len Part))))).
Qed.
End Qc4d.
Module Qc4e.
Import QVq Qey.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qar Qaa Qau QaP QT QJ Qab Qdr Qav5 Qeg.
Open Scope N_scope.
Import Qa0 Qbh QaT QbA Qat Qbk QaL QZ QfA QbW QaC.
Import Qfi SiteTracker.
Import Qb7d Qb7n QwL Qb5d QZA QTP.
Theorem YhSX {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Ydf s bs tx buf arr msg owns X ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) -> (forall b len a,X b len ->YA b len a ->memory t a=memory s a) ->Ydf t bs tx buf arr msg owns X.
Proof.
intros(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Rest) ((Key&Mark) &Buf&Prefix&Index&Cover)Dom Byte NameEq Keep.
assert(Frame:forall os fs ws,List.Forall2(YaU s bs)(block_rows++[YaJ])os ->List.Forall2(YaU s tx)tx_rows fs ->List.Forall2(YaU s msg)message_access_rows ws ->Ydc s hp owns((os++fs)++ws) ->forall a,YiD bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros os fs ws Bl Tr Warm Gr a C;destruct(Cover hp os fs ws H Bl Tr Warm Gr a C)as(p&k&A&S);exact(Keep p k a A S). }
pose proof(YetO s t bs tx msg fence first hp hp owns X Runtime H(N.le_refl _)Dom Byte Cover Frame)as Cf.
destruct(YAc s bs tx msg fence first hp owns Runtime H)as(os&fs&ws&Bl&Tr&Warm&Gr&Recover).
pose proof(Frame os fs ws Bl Tr Warm Gr)as Words.
pose proof Runtime as(h&oo&ff&ww&Ptr&A&Max&BL&TL&MF&Fst&Limit&_).
set(spec:=Build_record_table 40 52 56 8);assert(Mem:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo s tx _ _ spec T Mem)as(xs&r&ys&Eq&Slot&W&Str).
assert(InR:List.In r(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 G r InR))as R.
pose proof(proj2 Slot)as Field;change(Yj s tx 40=Word(Yq r))in Field.
assert(F40:Yj t tx 40=Yj s tx 40).
{ unfold Yj;apply Words;right;left;unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia. }
assert(Mk:Yexo t bs tx X).
{ split;[exact Key|];intros top q Pt Q SlotT;assert(E:Yq q=Yq r)by congruence.
assert(Same:q=r)by(apply(YGU s t hp top r q R Q E);intros a C;exact(Keep _ _ a(Mark hp r H R Field _ _(or_introl(conj eq_refl eq_refl)))C)).
subst q;exact(Mark hp r H R Field). }
refine(conj Mk(conj Buf(conj Prefix(conj _ Cf)))).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ _ YaJ B Member)as(xs0&row&ys0&Er&Bound&_).
assert(Old:List.In row old)by(rewrite Er;apply in_elt).
assert(Rdy:YaC s hp row)by(apply Strong;[apply in_or_app;auto|auto]).
eapply(Yey2 s t hp bs row ix X);[exact H|exact Rdy|exact Ready|exact(proj2 Bound)|exact Name| |exact NameEq| | |exact Index].
- unfold Yj;apply Words;left;unfold YA;rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
- intros a C;exact(Keep _ _ a(Index hp row H Rdy(or_introl(proj2 Bound))_ _(or_introl(conj eq_refl eq_refl)))C).
- intros a C;exact(Keep _ _ a(Index hp ix H Ready(or_intror Name)_ _(or_introl(conj eq_refl eq_refl)))C).
Qed.
End Qc4e.
Module Qc4f.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qfq QaT Qa7 QU QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QU Qaa Qiq Qab QJ.
Open Scope N_scope.
Import Qa7 Qa8 Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qaa Qb6b.
Import panLang.
Import QaP Q9C Qb6c Q0H QBq.
Lemma YhSY {F}(s:state 64 F)hp R out l(frame:heap_assertion):Y8K s hp R out ->R l 24 ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) -> (forall a,cells frame a ->forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->Ye36 s frame.
Proof.
intros(Below&Data&Disj&Formed&Ro&H&Al&Limit)Rl L W Apart.
destruct(Formed l Rl)as(data&used&slots&Sl).
pose proof Sl as((L0&L8&L16) &UsedLe&Slots&_&Before&SepL& (_&DLim)).
pose proof(Data l data used slots Rl Sl)as Rd.
destruct(Below l 24 Rl)as(L1&L2&L3);destruct(Below data(slots*40)Rd)as(D1&D2&D3).
pose proof(w2n_lt hp)as Top.
exists l,data,used,40;split;[exact L|split;[exact W|split;[exact L0|split;[exact L8|]]]].
split;[lia|split;[change(72<18446744073709551616);lia|split;[nia|]]].
intros a Cell;pose proof(Apart a Cell l 24 Rl)as Header;pose proof(Apart a Cell data(slots*40)Rd)as Array.
split;[intros ->;rewrite Yo in Header by lia;lia|nia].
Qed.
End Qc4f.
Module Qc4g.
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
Import Parameters.
Import QN QT QU QaD Qt7 Qbb QfC Q5i QaP QZh.
Import alignment.
Import Qau Qmk Qa7.
Import QjI.
Import QN QT QU QQ Qab Qax QaD Qf1 QiQ QJ QaP QwM Q0j QHP Qt7 QZh Q26.
Import SourceSemantics.
Import extra.
Import QjI QHP QiQ QaD Qt7 Q0j QwM.
Import QaxA.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT.
Import Qeg Qms Qhi Qgq Qj0 Qh8.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqH Qc4f Qmk QaP.
Theorem YhSZ {F} X(s0 s z:state 64 F)rows rec0 r heap R out key idx ret a:let tab:=Yq r in Yfi X s0 s heap rows R out ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) -> (forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->~YER r a ->evaluate(YeHb,s)=(Some(panSem.Return ret),z) ->memory z a=memory s a.
Proof.
intros tab Inv H0 M T K I Avoid Apart Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
assert(Ien:Yfi X s0 en heap rows R out)by(apply(Ypp X s0 s);[reflexivity|exact Inv]).
pose proof(YwX en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "sl")val(set_locals(locals s)z1))in*.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(I1:Yfi X s0 s1 heap rows R out)by(apply(Ypp X s0 s);[exact F1|exact Inv]).
assert(Ss:FLOOKUP(locals s1)(strlit "sl")=Some val)by(unfold s1;apply YsC).
assert(Os1:forall k,k<>strlit "sl" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite YmM by exact Nk;reflexivity).
clearbody s1.
change(memory u a=memory s a).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(remove_guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _<-.
assert(Fu:Yl u1=Yl s1).
{ unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _<-;reflexivity).
destruct(negb _);[exact(YeHd _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _<-;reflexivity]. }
exact(f_equal(fun x=>memory x a)(eq_trans Fu F1)). }
unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YMw en z1 val Get)as[Missing|(st&v&_&_&Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ss,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YeHc _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ss,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as<-.
destruct(YaE YeHa _ _ _ _ eq_refl Tail)as(u2&Cl&Rest).
destruct(call_none _ _ _ _ Cl)as(b2&ls2&rt2&v2&z2&Entry&Body& ->).
pose proof Entry as(vs2&Args2&Look2&_).
change(extra.OPT_MMAP(eval s1)[RField 1(Var Local(strlit "sl"));Const(n2w 40);Var Local(strlit "idx")]=Some vs2)in Args2.
assert(Is1:FLOOKUP(locals s1)(strlit "idx")=Some(ValWord idx))by(rewrite Os1 by discriminate;exact I).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ss,Hit,Is1 in Args2;cbn in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 M1),remove_decl in Look2.
destruct v as[[x]|vs'|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2; [injection Look2 as<- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? H _];cbn in H;discriminate H..].
assert(Outer:Yp6 en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows&_) &_) &_);destruct(Rows rec0 r H0)as(_&_& (B32&Row&_&Owned) &_).
exact(Y7Q en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row Owned). }
rewrite Hit in Get.
pose proof(YOr en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
lazymatch type of Body with evaluate(_,?x)=_=>set(en2:=x)in*end.
assert(Ie2:Yfi X s0 en2 heap rows R out)by(apply(Ypp X s0 s1);[reflexivity|exact I1]).
pose proof(YeKv X s0 en2 z2 heap rows R out x v2 Ie2 Rx(proj1 M1)eq_refl eq_refl Body)as I2.
assert(Kept:memory z2 a=memory s a).
{ pose proof(YhSY en2 heap R out x(Yi6 a(memory s a))(proj2 Ie2)Rx eq_refl eq_refl(fun p Eq=>ltac:(change(p=a)in Eq;subst p;exact Avoid)))as(l0&data&n&width&Ll&Ww&L0&L8&Pos&Small&Fit&Ex).
destruct(Ex a eq_refl)as(Hd&Ar).
pose proof(YdzT en2 z2 l0 data n width v2(proj1 M1)Ll Ww L0 L8 Pos Small Fit Body a Hd Ar)as E.
exact(eq_trans E(f_equal(fun z=>memory z a)F1)). }
destruct(evaluate_invariants _ _ _ _ Body)as(_&_&_&_&_&_&C2&_).
set(w2:=set_locals(locals s1)z2)in*.
assert(Iw:Yfi X s0 w2 heap rows R out)by(apply(Ypp X s0 z2);[reflexivity|exact I2]).
assert(Cw:code w2=Yi)by(change(code z2=Yi);rewrite C2;exact(proj1 M1)).
assert(Tw:FLOOKUP(locals w2)(strlit "t")=Some(ValWord tab))by(change(FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab));rewrite Os1 by discriminate;exact T).
assert(Kw:FLOOKUP(locals w2)(strlit "slot")=Some(ValWord key))by(change(FLOOKUP(locals s1)(strlit "slot")=Some(ValWord key));rewrite Os1 by discriminate;exact K).
assert(W2Kept:memory w2 a=memory s a)by exact Kept. clearbody w2.
destruct(YaE YeHZ _ _ _ _ eq_refl Rest)as(u3&Dr&Rt).
rewrite(return_state _ _ _ _ Rt);change(memory u3 a=memory s a).
unfold YeHZ in Dr;rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr.
destruct(eval w2 _)as[[[w]| | ]|];try discriminate Dr.
destruct(negb _).
- destruct(call_none _ _ _ _ Dr)as(b3&ls3&rt3&v3&z3&Entry3&Body3& ->).
pose proof Entry3 as(vs3&Args3&Look3&_).
change(extra.OPT_MMAP(eval w2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs3)in Args3.
cbn[extra.OPT_MMAP eval]in Args3;rewrite Tw,Kw in Args3;injection Args3 as<-.
destruct del_decl as(ps&Dd& ->).
unfold lookup_code in Look3;rewrite Cw,Dd in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- _|discriminate Look3].
lazymatch type of Body3 with evaluate(_,?x)=_=>set(en3:=x)in*end.
assert(Ie3:Yfi X s0 en3 heap rows R out)by(apply(Ypp X s0 w2);[reflexivity|exact Iw]).
pose proof Ie3 as(((Gr&_) &_) &_);destruct(Gr rec0 r H0)as(_&_& (_&Ready&_) &_).
exact(eq_trans(Ywu en3 z3 r heap v3(proj1 Ready)Cw eq_refl Body3 a Apart)W2Kept).
- rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr;injection Dr as<-;exact W2Kept.
Qed.
End Qc4g.
Module Qc4h.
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
Import Parameters.
Import QN QT QU Qa1 Qbb QfC QaP QZh.
Import alignment.
Import Qau Qmk Qa7.
Import QN QT QU QQ Qab Qa1 Qax Qf1 QiQ QJ QaP QwM Q0j QHP QZh Q26.
Import SourceSemantics.
Import extra.
Import QHP QiQ Q0j QwM.
Import QaxA.
Import QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT.
Import Qeg Qms Qhi Qgq Qj0 Qh8 QTz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqH Qc4g Qmk.
Theorem YhSa {F} X(s0 s z:state 64 F)rows heap R out acc addr key idx ret a:Yfi X s0 s heap rows R out ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->Yp6 s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) -> (forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->(forall rec r,rows rec r ->~YER r a) ->evaluate(Yh guestFn_remove_storage_write,s)=(Some(panSem.Return ret),z) ->memory z a=memory s a.
Proof.
intros Inv M Acc Outer A K I Avoid Apart Run.
rewrite remove_body_exact in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,A in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")acc)by reflexivity.
assert(Ke:Ya en(strlit "key")addr)by reflexivity.
pose proof(YwX en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(I1:Yfi X s0 s1 heap rows R out)by(apply(Ypp X s0 s);[exact F1|exact Inv]).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YsC).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite YmM by exact Nk;reflexivity).
assert(Mem1:memory s1=memory s)by exact(f_equal(@memory 64 F)F1).
assert(Dom1:memaddrs s1=memaddrs s)by exact(f_equal(@memaddrs 64 F)F1).
clearbody s1.
change(memory u a=memory s a).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _<-.
assert(Fu:Yl u1=Yl s1).
{ unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _<-;reflexivity).
destruct(negb _);[exact(YeHd _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _<-;reflexivity]. }
exact(f_equal(fun x=>memory x a)(eq_trans Fu F1)). }
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YMw en z1 val Get)as[Missing|(st&v&_&_&Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YeHc _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as<-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(tv&last&Read&Rest& ->).
change(memory last a=memory s a).
cbn[eval extra.OPT_MMAP]in Read;rewrite Ms,Hit in Read.
destruct v as[[rec]|vs'|nm fs];cbn in Read;try discriminate Read.
rewrite !(proj1 WORD_ADD_0)in Read.
rewrite Hit in Get.
destruct(YOr en z1 acc addr rec _ Cen Te Ke Outer Get)as(r&Hr).
pose proof I1 as(((Rows&_) &_) &_);destruct(Rows rec r Hr)as(Gr&Mr&_).
destruct(classical_dec _)in Read;[|discriminate Read].
rewrite Gr in Read;injection Read as<-.
set(s2:=set_var(strlit "t")(ValWord(Yq r))s1)in*.
assert(I2:Yfi X s0 s2 heap rows R out)by(apply(Ypp X s0 s1);[reflexivity|exact I1]).
assert(T2:Ya s2(strlit "t")(Yq r))by(unfold Ya,s2;apply YsC).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite YmM,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite YmM,Os1 by discriminate;exact I).
exact(eq_trans(YhSZ X s0 s2 _ rows rec r heap R out key idx ret a I2 Hr M1 T2 K2 I2' Avoid(Apart rec r Hr)Rest)(f_equal(fun st=>memory st a)F1)).
Qed.
End Qc4h.
Module Qc4i.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QEE QAj Qeh QBq Qdr QtO QqH QrE Qc4h QQ QT QU Qau Qar Qks QJ.
Open Scope N_scope.
Theorem YhSb {F} X(origin s t:state 64 F)hp rows R out dir parts records zones key slot idx ret:Yfi X origin s hp rows R out ->YjD s hp dir rows R X ->Ylr rows R records zones ->YcV s hp dir parts records zones ->mapped s ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->evaluate(Yh guestFn_remove_storage_write,s)=(Some(panSem.Return ret),t) ->YcV t hp dir parts records zones/\Yfi X origin t hp rows R out/\YjD t hp dir rows R X.
Proof.
intros Group Accounts Apart Dir M A K I Name Run.
destruct(YeLP X origin s t hp rows R out dir key slot idx ret Group Accounts M A K I Run)as(Final&Out).
split;[|exact(conj Final Out)].
pose proof(proj2 Final)as(_&_&_&_&_&H&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
apply(Yp0 s t hp hp dir parts parts records zones Dir M D Be H(N.le_refl _) (or_introl eq_refl)Name).
intros b n Piece a W.
destruct Accounts as(Acc&_&Owner).
assert(Away:forall c k,(R c k \/exists p q,rows p q/\YV q c k) ->YU b n c k).
{ intros c k Src;destruct Piece as[Tab|[(Known& ->)|(ad&kind&Known&Off& ->)]].
- apply(YKn s hp dir(Yvi rows R X)(YFN rows)parts b n c k Owner Tab).
destruct Src as[L|(p&q&O&Sg)];[left;exact L|right;right;exists p,q;auto].
- exact(proj1(Apart c k Src)b Known).
- destruct(Ye9E s hp parts records zones ad kind b(proj2(proj2(proj2(proj2(proj2 Dir)))))Known Off)as(v&len&Z&Start&End).
destruct(proj2(Apart c k Src)v len(ex_intro _ ad(ex_intro _ kind(conj Known Z))));unfold YU;lia. }
refine(YhSa X origin s t rows hp R out dir key slot idx ret a Group M Acc(YeLH s hp dir rows R X Owner)A K I _ _ Run).
- intros c k S;pose proof(Away c k(or_introl S));unfold YU,YA in*;lia.
- intros p q Member(c&k&Seg&Cell);pose proof(Away c k(or_intror(ex_intro _ p(ex_intro _ q(conj Member Seg)))));unfold YU,YA in*;lia.
Qed.
End Qc4i.
Module Qc4j.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qfq QaT Qa7 QT QJ QaP QbW Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ.
Open Scope N_scope.
Import Qa7 Qa8 QayV Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QaP Qk5 Qb6c.
Local Abbreviation YW5:= (Yh guestFn_remove_storage_write).
Local Definition removal_names:=Eval vm_compute in grow_preparation 12[strlit "remove_storage_write"].
Local Definition removal_member f:=existsb(fun k=>bool_decide(f=k))removal_names.
Local Example removal_keys:forallb(fun k=>forallb(Qag.entry_ok k removal_member)(functions guestAst) &&keeps_key k removal_member YW5) [strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false;strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qa7.
End Qc4j.
Module Qc4k.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qfq QaT Qa7 QT QJ QaP QbW Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ.
Open Scope N_scope.
Import Qa7 Qa8 QayV Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QaP Qk5 Qb6c.
Local Abbreviation YW5:= (Yh guestFn_remove_storage_write).
Local Definition removal_names:=Eval vm_compute in grow_preparation 12[strlit "remove_storage_write"].
Local Definition removal_member f:=existsb(fun k=>bool_decide(f=k))removal_names.
Local Example removal_keys:forallb(fun k=>forallb(Qag.entry_ok k removal_member)(functions guestAst) &&keeps_key k removal_member YW5) [strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false;strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Import QEo Qc4j QAj QfA.
End Qc4k.
Module Qc4l.
Import QfA.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qar Qfq QaT Qa7 QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ Qar.
Open Scope N_scope.
Import Qa7 Qa8 Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal QAg Qb6b.
Import panLang.
Import QaP Qb6c QwL QEo Qc4k.
Lemma YhSc {F}(s:state 64 F)bs tx buf arr msg owns X lo a:Ydf s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->Yfd owns lo bs arr buf a ->exists b n,X b n/\YA b n a.
Proof.
intros(_&_&Prefix&_)Order(Low&Start&End&_).
exists(n2w 88),(w2n arr+128-88);split;[exact Prefix|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qc4l.
Module Qc4m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qau QaP QT QJ Qab QeJ Qdr Qav5 Qeg.
Open Scope N_scope.
Import QaT Qat QeJ Qie Qau QbM Qa7 QFs Qlr.
Lemma YhSd {F}(s t:state 64 F)hp top parts records zones more rs zs ix(X:word 64->N->Prop):Yrt s hp parts records zones ix ->(forall b n,YV ix b n ->X b n) ->YpS hp parts records zones more rs zs ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->Ycd X s t ->Yrt t top more rs zs ix.
Proof.
intros(R&Prot)Cov Growth Hi Dom Byte Keep;split.
- destruct R as(Base&Width&Wide&Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes ix)_ Live Hi Width eq_refl Dom Byte).
intros b n a P C;exact(Keep b n a(Cov b n P)C).
- intros b n P;exact(YZd hp parts records zones more rs zs b n(Prot b n P)(proj2(Ydn s hp ix b n R P))Growth).
Qed.
End Qc4m.
Module Qc4n.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qar Qfq Qae QaC QaT Qa7 QU QQ QT QJ QZ QaP QbW Qiq Qdr QbA Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT QU Qiq QQ Qac Qab QJ Qar Qae Qad.
Open Scope N_scope.
Import QbA Qa7 Qa8 QayV Qyj Qag QMw Qzv QG.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import QbS QaC QMw ProtectedGlobal Qac Qb6Z QAg QgI Qb6b.
Import panLang.
Import QaP Qk5 Qb6c QI0 Qb6d Qb6i Qb6h Q26 QayD QdZ Qct Qb6Z QG.
Local Abbreviation YxU:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q26.loc "ad";Const(n2w 0)]))YWe).
Local Definition add_names:=Eval vm_compute in grow_preparation 18[strlit "add_storage_write"].
Local Definition add_member f:=existsb(fun k=>bool_decide(k=f))add_names.
Local Example add_keys:forallb(fun k=>forallb(Qag.entry_ok k add_member)(functions guestAst) &&keeps_key k add_member YxU) [strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb6o Qb6d Qb6v QAj Qk3 Qb6w Qb79 Qc4m QCB QDm.
Local Example storage_add_keeps_true_index:forallb(Qag.entry_ok(Yaf true)add_member)(functions guestAst)=true/\keeps_key(Yaf true)add_member YxU=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhSe {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>YdW u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X u dir packet)in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YxU s ->Tables s ->named_storage_index_covered s X ->YbG s msg ->YjX s bs tx msg owns X -> (forall h ix,Yn s h ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s h ix ->forall b n,YV ix b n ->X b n) -> (forall a,wanted a ->exists b n,X b n/\YA b n a) ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->Yca 20 X key ->Yca 32 X slot -> (exists outer,Yj s tx 32=Word outer/\Yiz s outer key) ->evaluate(YxU,s)=(Some(panSem.Return ret),t) -> (Tables t/\YbG t msg) /\YmW s t tx wanted.
Proof.
intros owns Tables M Base At EntryTables Coverage Stable Cover Ic Wc Ad Sl Id V Shape(Fit&Q) (_&Qs)KeyOwned Run.
pose proof(Yd6 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_&hp&parts0&records0&zones0&old0&fresh0&index0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (origin&src&R&Before&AI&_) &_) &_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeLY X origin s t hp src R packet dir key slot idx nv ret Before AI Ms Ad Sl Id V Shape Q Fit Qs Run)as(top&rows' &R' &Grow&_&_&After&_).
assert(Words:forall b n a,X b n ->YA b n a ->memory t a=memory s a)by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_&_&_&_&_&H&_);pose proof(proj2 After)as(_&_&_&_&_&P&Al&Lim).
assert(Span:w2n hp<=w2n top<=w2n Yy)by lia.
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof add_keys as All;apply List.forallb_forall with(x:=k)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(YxU,s)(proj1 Ms)AtKey _ _ Run). }
destruct storage_add_keeps_true_index as(Checked&AtTrue).
assert(TrueName:=Yap _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
split;[split|split].
- refine(Yewg s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X _ _ Ms EntryTables H P Al Span Cover _(fun ix=>Ic hp ix H)Names D Byte Words).
intros parts records zones old fresh((other&registry&regions&Before2&AI2&Sites) &st&Named&Width60&CI)Dir B T Group Sep.
destruct KeyOwned as(outer&SlotField&Indexed).
set(spec:=Build_record_table 32 20 24 8).
destruct(Ybo s tx _ _ spec T ltac:(right;right;right;left;reflexivity))as(xs&peer&ys&Eq& (_&Field) &Width&Stride).
change(Yj s tx 32=Word(Yq peer))in Field;rewrite SlotField in Field;injection Field as ->.
assert(Member:List.In peer fresh)by(rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group peer(in_or_app _ _ _(or_intror Member))))as Ready.
destruct(YeFw s hp peer key Ready Indexed)as(_&Read).
change(Yav peer=20)in Width;rewrite Width in Read.
assert(Qc:forall a,YcJ key 20 a ->exists b n,parts b n/\YA b n a).
{ intros a A;destruct(Read a A)as(b&k&Seg&Cell);destruct(Sep peer(in_or_app _ _ _(or_intror Member))b k Seg)as((p&len&Known&Low&High) &_).
exists p,len;split;[exact Known|unfold YA in*;lia]. }
destruct(Yex0 X initial other s t hp registry regions packet dir key slot idx nv ret parts records zones M Base At Before2 AI2 Dir Ad Sl Id V Shape Fit Q Qc Qs Sites Run)as(h&more&rs&zs&reg' &owners' &Le&Step&End&Sep' &Live&Owner).
pose proof(proj1 End)as Ph;unfold Yn in Ph,P;rewrite P in Ph;injection Ph as<-.
exists more,rs,zs;split;[exact Step|split;[exact End|split;[exists other,owners',reg';auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(YhSd s t hp top parts records zones more rs zs st X CI(Coverage hp st H Named(proj1 CI))Step(proj1 Span)D Byte Words)]]]]].
- exact(YewM s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names(Yaf false)ltac:(cbn;tauto))D Byte Cover(fun ix=>Ic hp ix H)Words).
- exact(YewL s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
Qed.
End Qc4n.
Module Qc4o.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qar Qfq Qae QaC QaT Qa7 QY QQ QT QJ QaP QbW Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qiq QQ Qac Qab QJ Qar Qae Qad.
Open Scope N_scope.
Import Qa7 Qa8 QayV Qyj Qag QMw Qzv QG.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import QbS QaC QMw ProtectedGlobal Qac Qb6Z QAg QgI Qb6b.
Import panLang.
Import QaP Qk5 Qb6c QrE Qb6Z QG Qie.
Local Abbreviation YW5:= (Yh guestFn_remove_storage_write).
Local Definition removal_names:=Eval vm_compute in grow_preparation 12[strlit "remove_storage_write"].
Local Definition removal_member f:=existsb(fun k=>bool_decide(f=k))removal_names.
Local Example removal_keys:forallb(fun k=>forallb(Qag.entry_ok k removal_member)(functions guestAst) &&keeps_key k removal_member YW5) [strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false;strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Import QEo Qk3 Qb6w Qc4i Qc4j QrE QAj QfA Qie Qc4m QCB QDm.
Local Example storage_remove_keeps_true_index:forallb(Qag.entry_ok(Yaf true)removal_member)(functions guestAst)=true/\keeps_key(Yaf true)removal_member YW5=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhSf {F}(initial scan s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>YdW u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X u dir packet)in mapped initial ->reached QG.entry_call initial YbH scan ->reached YbH scan YW5 s ->Tables s ->named_storage_index_covered s X ->YbG s msg ->YjX s bs tx msg owns X -> (forall h ix,Yn s h ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s h ix ->forall b n,YV ix b n ->X b n) -> (forall a,wanted a ->exists b n,X b n/\YA b n a) ->evaluate(YW5,s)=(Some(panSem.Return ret),t) -> (Tables t/\YbG t msg) /\YmW s t tx wanted.
Proof.
intros owns Tables M Root At EntryTables Coverage Stable Cover Ic Wc Run.
destruct(YeMk initial scan s(proj1 M)Root At)as(caller&key&slot&idx&_&_&_&Ad&Sl&Id&_).
pose proof(Yd6 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_&hp&parts0&records0&zones0&old0&fresh0&index0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (origin&src&R&Before&AI&_) &_) &_).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Ms.
destruct(YeLP X origin s t hp src R packet dir key slot idx ret Before AI Ms Ad Sl Id Run)as(After&_).
assert(Words:forall b n a,X b n ->YA b n a ->memory t a=memory s a)by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_&_&_&_&_&H&_);pose proof(proj2 After)as(_&_&_&_&_&P&Al&Lim).
assert(Span:w2n hp<=w2n hp<=w2n Yy)by lia.
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof removal_keys as All;apply List.forallb_forall with(x:=k)in All;[|cbn[List.In]in In|- *;clear -In;tauto].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(YW5,s)(proj1 Ms)AtKey _ _ Run). }
destruct storage_remove_keeps_true_index as(Checked&AtTrue).
assert(TrueName:=Yap _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
split;[split|split].
- refine(Yewg s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X _ _ Ms EntryTables H P Al Span Cover _(fun ix=>Ic hp ix H)Names D Byte Words).
intros parts records zones old fresh((other&registry&regions&Before2&AI2&Sites) &st&Named&Width60&CI)Dir B T Group Sep.
destruct(YhSb X other s t hp registry regions packet dir parts records zones key slot idx ret Before2 AI2 Sites Dir Ms Ad Sl Id(Names(strlit "bal_accounts")ltac:(cbn;tauto))Run)as(End&Live&Owner).
exists parts,records,zones;split;[apply Y5a|split;[exact End|split;[exists other,registry,regions;auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(YhSd s t hp hp parts records zones parts records zones st X CI(Coverage hp st H Named(proj1 CI)) (Y5a _ _ _ _) (N.le_refl _)D Byte Words)]]]]].
- exact(YewM s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X Ts Stable H(proj1 Span)(Names(Yaf false)ltac:(cbn;tauto))D Byte Cover(fun ix=>Ic hp ix H)Words).
- exact(YewL s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
Qed.
End Qc4o.
Module Qc4p.
Import QboM QfA.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qar Qfq QaC QaT Qa7 QU QY QQ QT QJ QZ QaP QbW Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT QU Qiq QQ Qac Qab QJ Qar.
Open Scope N_scope.
Import Qa7 Qa8 Qyj Qag Qlr Qzv QG.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import QbS QaC ProtectedGlobal Qac QAg QgI Qb6b.
Import panLang.
Import QaP Qb6c QI0 QdZ QG QwL Qc4e QEo Qc4k Qk3 Qc4l QzB Qc4n Qc4o.
Theorem YhSg {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X lo:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yh guestFn_add_storage_write)s ->Tables s ->YbG s msg ->Ydf s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->Yca 20 X key ->Yca 32 X slot -> (exists outer,Yj s tx 32=Word outer/\Yiz s outer key) ->evaluate((Yh guestFn_add_storage_write),s)=(Some(panSem.Return ret),t) -> (Tables t/\YbG t msg) /\Ydf t bs tx buf arr msg owns X/\(YmW s t tx(Yfd owns lo bs arr buf) /\YQW s t tx/\Ycd X s t).
Proof.
intros owns Tables M Base At Ts Sep Work Order Ad Sl Id Value Shape Q S Key Run.
pose proof Work as(_&_&_&Index&Cover).
set(all_words:=fun a=>exists b n,X b n/\YA b n a).
destruct(YhSe initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X all_words M Base At(proj1 Ts) (proj1(proj2 Ts))Sep Cover(fun h ix H Name R=>Index h ix H R(or_intror Name)) (fun a W=>W)Ad Sl Id Value Shape Q S Key Run)as(End&Desc&Words).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof ProofBatch0079.QEo.add_keys as All.
apply List.forallb_forall with(x:=Yaf false)in All;[|cbn;tauto].
apply Bool.andb_true_iff in All as(Closed&AtKey).
pose proof(Yap _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run)as Name.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct End as(Post&Stable).
destruct Qc4n.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yap _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run)as TrueName.
assert(Keep:Ycd X s t)by(intros b len a W C;apply Words;exists b,len;auto).
split;[exact(conj(YezI s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Ts Post Work TrueName Name Keep)Stable)|split].
- eapply(YhSX s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X);[exact(Yd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ts))|exact Work|exact D|exact Byte|exact Name|].
intros b len a K C;apply Words;exists b,len;auto.
- split;[|exact(conj(Ygz8 s t bs tx msg fence first owns X(proj1(proj1 Ts))Cover Keep)Keep)].
split;[exact Desc|];intros a W;apply Words;exact(YhSc s bs tx buf arr msg owns X lo a Work Order W).
Qed.
Theorem YhSh {F}(initial scan s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X lo:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in mapped initial ->reached QG.entry_call initial YbH scan ->reached YbH scan(Yh guestFn_remove_storage_write)s ->Tables s ->YbG s msg ->Ydf s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->evaluate((Yh guestFn_remove_storage_write),s)=(Some(panSem.Return ret),t) -> (Tables t/\YbG t msg) /\Ydf t bs tx buf arr msg owns X/\(YmW s t tx(Yfd owns lo bs arr buf) /\YQW s t tx/\Ycd X s t).
Proof.
intros owns Tables M Root At Ts Sep Work Order Run.
pose proof Work as(_&_&_&Index&Cover).
set(all_words:=fun a=>exists b n,X b n/\YA b n a).
destruct(YhSf initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X all_words M Root At(proj1 Ts) (proj1(proj2 Ts))Sep Cover(fun h ix H Name R=>Index h ix H R(or_intror Name)) (fun a W=>W)Run)as(End&Desc&Words).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Ms.
pose proof Qc4k.removal_keys as All.
apply List.forallb_forall with(x:=Yaf false)in All;[|cbn;tauto].
apply Bool.andb_true_iff in All as(Closed&AtKey).
pose proof(Yap _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run)as Name.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct End as(Post&Stable).
destruct Qc4o.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yap _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run)as TrueName.
assert(Keep:Ycd X s t)by(intros b len a W C;apply Words;exists b,len;auto).
split;[exact(conj(YezI s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Ts Post Work TrueName Name Keep)Stable)|split].
- eapply(YhSX s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X);[exact(Yd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ts))|exact Work|exact D|exact Byte|exact Name|].
intros b len a K C;apply Words;exists b,len;auto.
- split;[|exact(conj(Ygz8 s t bs tx msg fence first owns X(proj1(proj1 Ts))Cover Keep)Keep)].
split;[exact Desc|];intros a W;apply Words;exact(YhSc s bs tx buf arr msg owns X lo a Work Order W).
Qed.
End Qc4p.
Module Qc4q.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qfq QaT Qa7 QT QJ QZ QaP QaQ Qiq Qdr QbA Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qiq Qab QJ.
Open Scope N_scope.
Import QbA Qa7 QaQ Qa8 Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QaP Qb6c QI0 QdZ QwL QEo Qc4k QVq.
Lemma YhSi {F}(s:state 64 F)bs tx buf arr msg fence first owns X addr outer:YZ s bs tx msg fence first owns ->Ydf s bs tx buf arr msg owns X ->Yj s tx 32=Word outer ->Yiz s outer addr ->Yca 20 X addr.
Proof.
intros Runtime(_&_&_&_&Cover)Slot Key.
pose proof Runtime as(hp&os0&fs0&ws0&H&_).
destruct(YAc s bs tx msg fence first hp owns Runtime H)as(os&fs&ws&B&T&W&Group&_).
set(spec:=Build_record_table 32 20 24 8).
destruct(Ybo s tx _ _ spec T ltac:(right;right;right;left;reflexivity))as(xs&r&ys&Eq& (_&Field) &Width&_).
change(Yj s tx 32=Word(Yq r))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(YeFw s hp r addr(proj1(proj1 Group r Member))Key)as(Fit&Words).
change(Yav r=20)in Width;rewrite Width in Fit,Words;split;[exact Fit|].
intros a Q;apply(Cover hp os fs ws H B T W Group a);right;right;right.
destruct(Words a Q)as(b&len&Seg&Cell);exists r,b,len;auto.
Qed.
End Qc4q.
Module Qc4r.
Import QiW.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QfA Qkb QrI Qeg Qab QeP Qaf QN QT QJ QY.
Import QayA QayQ Q56.
Example checked_storage_scan_scopes:checked_frame_control YeMM(YuC YeLR)YbH=true/\ checked_frame_control(fun _=>false)YeLS Ygz=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhSj {F}(initial s:state 64 F)P:code initial=Yi ->reached QG.entry_call initial YbH s -> (forall inner,reached YbH s Ygz inner ->P(Yl inner) ->YGB Ygz inner P Ygz) ->YGB YbH s P YbH.
Proof.
intros Code Root Inner;pose proof(YJ _ _ Code _ _ Root)as C.
assert(Read:Yx5 YbH s P(YuC YeLR)).
{ intros f vs cmd ls rt IsCall Lookup on off result At Exec Kept.
unfold YuC in IsCall;apply existsb_exists in IsCall as(name&Listed&Name).
apply bool_decide_spec in Name;subst name.
change(List.In f[strlit "htab_item";strlit "u256_eq"])in Listed.
assert(Frame:Yl off=Yl on);[|now rewrite Frame].
destruct Listed as[<-|[<-|[]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item). exact(YF5(Yh guestFn_htab_item)eq_refl on off _(YJ _ _ C _ _ At)Exec).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq). exact(YF5(Yh guestFn_u256_eq)eq_refl on off _(YJ _ _ C _ _ At)Exec). }
refine(YNe YbH s P C YeMM(YuC YeLR)Read _ YbH(proj1 checked_storage_scan_scopes)).
intros p Mark inner t r At Run Normal Pin.
pose proof(YeMU initial inner p Code(reached_trans _ _ _ _ _ _ Root At)Mark)as Eq;subst p.
exact(Inner inner At Pin inner t r(reached_root _ _)Run Normal Pin).
Qed.
End Qc4r.
Module Qc4s.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QayO QfA Qc7 QdR QaV QcB Qav Qaq Qab QbJ QU QG QN QT Qaf QJ QY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import QayP QayO QasX QaX QiW.
Import QayV QayQ QHO QUH.
Local Opaque evaluate Yi guestAst.
Local Example inner_storage_index_caller_checks:excludes_site(Yij YeME Ymm)(fun _=>true)Ygz=true/\YeME Ygz=false/\forallb(YaG YeM8 YSd)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhSk {F}(initial s en:state 64 F)addr:code initial=Yi ->reached QG.entry_call initial Ygz s ->reached Ygz s index_body en ->Ya en(strlit "addr")addr ->eval s(RField 1(Var Local(strlit "s2")))=Some(ValWord addr).
Proof.
intros Code Root At Arg.
destruct storage_index_caller_checked as((Decl&Parents) &_&_&Mark&Only&Fn).
destruct inner_storage_index_caller_checks as(Allowed&Off&Closed).
pose proof(YJ _ _ Code _ _ Root)as C.
destruct(Ygd _ _ _ Decl Parents Ygz s en index_body C Allowed Off At Mark)as(site&caller&Site&_& [Bad|(f&args&ls&rt&Name&Here& (vs&Args&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "idx_start_storage")site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(Yc3 _ _ _ _ _ Code(reached_trans _ _ _ _ _ _ Root Site)IsCall)as Member.
change(List.In site(YUw(strlit "idx_start_storage")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "idx_start_storage"=strlit "idx_start_storage" /\ [RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"))]=args)in Here.
destruct Here as[_<-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(YJ _ _ C _ _ Site),Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <-|discriminate Look].
assert(Same:FLOOKUP(locals caller)(strlit "s2")=FLOOKUP(locals s)(strlit "s2")).
{ eapply(YbkJ YeM8 YSd(strlit "s2")Ygz s Closed C);[exact(proj1(proj2(proj2(proj2(proj2(proj2 storage_inner_bindings_checked))))))|exact Site|reflexivity]. }
change(Some a=Some(ValWord addr))in Arg;injection Arg as ->;cbn[eval]in Addr|-*;now rewrite<-Same.
Qed.
Local Example inner_add_entry_caller_checks:excludes_site(Yij Ye5A Ymm)(fun _=>true)Ygz=true/\Ye5A Ygz=false/\forallb(YaG add_mark YSd)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhSl {F}(initial s en:state 64 F)addr:code initial=Yi ->reached QG.entry_call initial Ygz s ->reached Ygz s YxU en ->Ya en(strlit "addr")addr ->eval s(RField 1(Var Local(strlit "s2")))=Some(ValWord addr).
Proof.
intros Code Root At Arg.
destruct add_site_checked as((Decl&Parents) &_&_&Mark&Only&Fn).
destruct inner_add_entry_caller_checks as(Allowed&Off&Closed).
pose proof(YJ _ _ Code _ _ Root)as C.
destruct(Ygd _ _ _ Decl Parents Ygz s en YxU C Allowed Off At Mark)as(site&caller&Site&_& [Bad|(f&args&ls&rt&Name&Here& (vs&Args&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "add_storage_write")site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(Yc3 _ _ _ _ _ Code(reached_trans _ _ _ _ _ _ Root Site)IsCall)as Member.
change(List.In site(YUw(strlit "add_storage_write")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "add_storage_write"=strlit "add_storage_write" /\ [RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"));Var Local(strlit "idx");Var Local(strlit "post_v")]=args)in Here.
destruct Here as[_<-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "idx")))as[ix|]eqn:Ix in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "post_v")))as[pv|]eqn:Pv in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(YJ _ _ C _ _ Site),Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <-|discriminate Look].
assert(Same:FLOOKUP(locals caller)(strlit "s2")=FLOOKUP(locals s)(strlit "s2")).
{ eapply(YbkJ add_mark YSd(strlit "s2")Ygz s Closed C);[exact(proj1(proj2(proj2(proj2(proj2(proj2 storage_inner_bindings_checked))))))|exact Site|reflexivity]. }
change(Some a=Some(ValWord addr))in Arg;injection Arg as ->;cbn[eval]in Addr|-*;now rewrite<-Same.
Qed.
End Qc4s.
Module Qc4t.
Import Base.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiW Qkb QayA QeP Qab Qaf QN QT QJ.
Local Lemma YhSm {F} root(start:state 64 F)P key sh exp body:YGB root start P body ->YGB root start P(Dec key sh exp body).
Proof.
intros Body s t r At Run Good Inv;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s exp)as[v|]eqn:V;[|injection Run as<- <-;exact Inv].
destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H|injection Run as<- <-;exact Inv].
destruct(evaluate(body,_))as[o u]eqn:E;injection Run as<- <-.
exact(Body _ _ _(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ V H))E Good Inv).
Qed.
Theorem YhSn {F}(inner:state 64 F)P:code inner=Yi -> (forall x,reached Ygz inner Yh0 x ->P(Yl x) ->Yx5 Yh0 x P(YuC YeLQ)) ->YGB Ygz inner P Ygz.
Proof.
intros Code Writes;rewrite storage_scan_shape at 2.
apply YhSm,YhSm,YbkH.
intros x t r At Run Good Inv;pose proof(YJ _ _ Code _ _ At)as C.
refine(YNe Yh0 x P C(fun _=>false)YeLS(YeLT Yh0 x P C(Writes x At Inv))_ Yh0 _ x t r(reached_root _ _)Run Good Inv).
- intros p Bad;discriminate Bad.
- vm_compute;reflexivity.
Qed.
End Qc4t.
Module Qc4u.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QayO QayQ QayV QaDr Qav QcB QiW QfA Qc7 QaX QUH Qbo QJ QN QT Qaf QG Qab QU QI0 Qa7 Qau QaL QalK QasX QayT.
Open Scope N_scope.
Import Qbpy.
Local Example storage_iteration_checks:excludes_site(Yij Ye5A Ymm)(fun _=>true)Yh0=true/\ Ye5A Yh0=false/\scope_route YeMf add_mark Yh0/\ scope_route YeM9 YeM8 Yh0/\ excludes_site YeMT YSd YeM2=true/\ YSd(strlit "htab_item")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma YhSo {F}(x y:state 64 F):code x=Yi ->reached Yh0 x Yh0 y ->y=x.
Proof.
intros C At;destruct(Ya4 _ _ _ _ At)as[(_& <-)|(p&u&Edge&Tail)];[reflexivity|].
destruct storage_iteration_checks as(_&_&_&_&Seq&Fn).
pose proof(proj1 storage_inner_bindings_checked)as Closed.
assert(E:excludes_site YeMT YSd p=true).
{ rewrite YeMA in Edge;inversion Edge;subst.
- eapply YeL;[exact Closed|exact C|eassumption|exact Fn].
- exact Seq. }
pose proof(YaS _ _ Closed p u Yh0 y(YJ _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))E Tail)as Bad;discriminate Bad.
Qed.
Theorem YhSp {F}(initial x en:state 64 F)slot:code initial=Yi ->reached QG.entry_call initial Yh0 x ->reached Yh0 x YxU en ->Ya en(strlit "slot")slot ->exists ptr j ls finish v,Ya x(strlit "inner")ptr/\ Ya(set_locals ls(dec_clock x))(strlit "t")ptr/\ Ya(set_locals ls(dec_clock x))(strlit "ordinal")j/\ evaluate(Yh guestFn_htab_item,set_locals ls(dec_clock x))= (Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord slot;v])),finish).
Proof.
intros Code Root At Arg.
destruct storage_iteration_checks as(Allowed&Off&Route&IndexRoute&_).
destruct(YeMd Yh0 initial x en Allowed Off Code Root At)as(c&addr&sl&idx&nv&C&Key&Ref&Ad&Sl&_).
unfold Ya in Arg,Sl;rewrite Arg in Sl;injection Sl as<-.
destruct(YeMh Yh0 initial x c Route Code Root C)as(site&I&S2&E).
assert(K:eval site(RField 1(Var Local(strlit "e")))=Some(ValWord slot))by(cbn[eval]in Ref|-*;rewrite<-E;exact Ref).
destruct(YeMD Yh0 initial x site IndexRoute Code Root I)as(y&item_en&finish&k&v&AtItem& (ls&rt&Call& ->) &Item&KeyRead&_).
rewrite K in KeyRead;injection KeyRead as<-.
pose proof(YJ _ _ Code _ _ Root)as Cx.
pose proof(YhSo x y Cx AtItem)as ->.
destruct(YeMa x(strlit "inner")(strlit "j")ls rt Cx Call)as(ptr&j&ArgPtr&T&Ord).
exists ptr,j,ls,finish,v;exact(conj ArgPtr(conj T(conj Ord Item))).
Qed.
Theorem YhSq {F}(initial x en:state 64 F)hp row slot:code initial=Yi ->reached QG.entry_call initial Yh0 x ->reached Yh0 x YxU en ->Ya en(strlit "slot")slot ->Ya x(strlit "inner")(Yq row) ->Ybj x hp row ->Yiz x(Yq row)slot.
Proof.
intros Code Root At Arg Inner Ready.
destruct(YhSp initial x en slot Code Root At Arg)as(ptr&j&ls&finish&v&ArgPtr&T&Ord&Item).
unfold Ya in Inner,ArgPtr;rewrite Inner in ArgPtr;injection ArgPtr as<-.
assert(View:Ybj(set_locals ls(dec_clock x))hp row)by exact(Ydfu x(set_locals ls(dec_clock x))hp row Ready eq_refl eq_refl eq_refl).
destruct(reusable_item_returns_indexed_address _ _ hp row j(ValWord slot)v View T Ord Item)as(actual&Eq&Indexed).
injection Eq as<-;exact Indexed.
Qed.
End Qc4u.
Module Qc4v.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QdZ QaL Qc4u Qvp QayQ QwX QHO QUH QaQ QI0 Qau Qar QiW QfA QG QJ Qaf QN QT QayV QY Qab QU.
Open Scope N_scope.
Theorem YhSr {F}(initial scan inner x en:state 64 F)bs tx msg fence first owns hp outer sources X slot:code initial=Yi ->reached QG.entry_call initial YbH scan ->reached YbH scan Ygz inner ->reached Ygz inner Yh0 x ->reached Yh0 x YxU en ->Ya en(strlit "slot")slot ->YZ scan bs tx msg fence first owns ->YhW scan tx hp outer sources ->Yj4 scan inner tx -> (forall row,List.In row sources ->Yav row=32 ->Ya x(strlit "inner")(Yq row) ->Ybj x hp row) -> (forall row,List.In row sources ->Yav row=32 ->forall b len a,YV row b len ->YA b len a ->exists pp k,X pp k/\ YA pp k a) ->Yca 32 X slot.
Proof.
intros Code Root Inner Item At Arg Runtime Dir Snapshot Ready Coverage.
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as Enter.
pose proof(reached_trans _ _ _ _ _ _ Enter Item)as EnterItem.
destruct(YhSp initial x en slot Code EnterItem At Arg)as(ptr&j&ls&ret&v&Local&_).
destruct storage_inner_bindings_checked as(Closed&_&_&_&Fixed&_&_&Mark&_).
pose proof(YbkJ YeMT YSd(strlit "inner")Ygz inner Closed(YJ _ _ Code _ _ Enter)Fixed Yh0 x Item Mark)as Eq.
assert(AtInner:Ya inner(strlit "inner")ptr)by(unfold Ya;rewrite<-Eq;exact Local).
destruct(Yh2Q initial scan inner bs tx msg fence first owns hp outer sources ptr Code Root Inner Runtime Dir Snapshot AtInner)as(row&In&Place&Width).
rewrite<-Place in Local.
pose proof(Ready row In Width Local)as Live.
pose proof(YhSq initial x en hp row slot Code EnterItem At Arg Local Live)as Indexed.
destruct(YeFw x hp row slot Live Indexed)as(Fit&Words).
rewrite Width in Fit,Words;split;[exact Fit|intros a W;destruct(Words a W)as(b&len&R&CW);exact(Coverage row In Width b len a R CW)].
Qed.
End Qc4v.
Module Qc4w.
Import QzB Qc4p.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qfq QaC QaT Qa7 QU QY QQ QN QT Qaf QJ QZ QaP QbW Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT QU Qiq QQ Qab QJ QN.
Open Scope N_scope.
Import Qa7 Qa8 QayV Qyj Qag Qlr Qzv QG.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import QbS QaC ProtectedGlobal Qb6Y QAg QgI Qb6b.
Import panLang.
Import QaP Qb6c QI0 QdZ QG QEo Qc4k QayB QayA Qkb QeP Qb6Y QAg QgI QfA Qat Qc4l QwL Qc4q QwX Qc4r Qbpz Qc4s QboW QiW Qc4t Qc4n Qc4o.
Theorem YhSs {F}(initial scan last baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv(Carry:(word 64->N->Prop)->state 64 F->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydf u bs tx buf arr msg owns X/\Carry X u) /\YbG u msg) /\YmW baseline u tx wanted/\Yj4 scan u tx in(forall X u v,Yl v=Yl u ->Carry X u ->Carry X v) -> (forall X u v,memaddrs v=memaddrs u ->be v=be u ->Ycd X u v ->Tables X u ->Tables X v ->Ydf u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yaf true)=FLOOKUP(globals u)(Yaf true) ->Carry X u ->Carry X v) ->mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbH scan ->Inv scan ->w2n bs<=w2n arr+128 ->(forall a,wanted a ->Yfd owns lo bs arr buf a) -> (forall inner x s X key slot,reached YbH scan Ygz inner ->Inv inner ->reached Ygz inner Yh0 x ->Inv x ->reached Yh0 x(Yh guestFn_add_storage_write)s ->Inv s ->Tables X s ->Carry X s ->Ydf s bs tx buf arr msg owns X ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Yca 32 X slot) -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached YbH scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->YnD s tx a) ->Inv t) ->evaluate(YbH,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index Run.
assert(Frames:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X&Ts&Work&Extra) &Sep) &Obs&Snap);split;[split|].
- exists X;split;[exact(Y5o u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(YxT u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(YnJ u v msg E Sep).
- exact(conj(Yu2 baseline u v tx wanted Obs(YE0 u v tx wanted E))(YEv scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yl(Yl u)=Yl u)by(intros[];reflexivity).
pose proof AtStart as(((X0&T0&_) &_) &_).
pose proof(proj1(proj1 T0))as Runtime.
assert(Calls:forall inner,reached YbH scan Ygz inner ->Inv(Yl inner) ->YGB Ygz inner Inv Ygz).
{ intros inner Inner StartInner.
destruct(Frames(Yl inner)inner(eq_sym(Id inner))StartInner)as(_&_&SInner).
destruct(Yh2O initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected&Field&SelectedKey).
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as InnerRoot.
apply(YhSn inner Inv(YJ _ _(proj1 M)_ _ InnerRoot));intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Pin;pose proof(reached_trans _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(reached_trans _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yl s)s(eq_sym(Id s))Pin)as Live.
unfold YuC,YeLQ in Allow;cbn[existsb]in Allow.
pose proof Live as(((X&Ts&Work&Extra) &Sep) &Obs&Snap).
pose proof(Yh2N scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Live).
intros a Arg;unfold lookup_code in Look;destruct QayP.storage_index_caller_checked as(_&_&_&_&_&Decl).
rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YhSk initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as<-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct QayB.add_decl as(ps&sh&Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YeMe initial scan s(proj1 M)Root R)as(caller&key&slot&idx&nv&_&_&_&A&K&I&V&Shape&_).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(YhSl initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as<-.
rename selected into key;destruct CurrentKey as(outer&SlotField&Indexed).
pose proof(YhSi s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yj s tx 32=Word outer/\Yiz s outer key)by(exists outer;auto).
destruct(YhSg initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(reached_trans _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct Qc4n.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yap _ _ Checked(_,s)(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Extra)))|exact Stable]|exact(conj(Yu2 baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YJr scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps&sh&Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YhSh initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct Qc4o.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yap _ _ Checked(_,s)(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Extra)))|exact Stable]|exact(conj(Yu2 baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YJr scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yl last)last(eq_sym(Id last))).
exact(YhSj initial scan Inv(proj1 M)Root Calls scan last _(reached_root _ _)Run Logic.I(Frames scan _(Id scan)AtStart)).
Qed.
End Qc4w.
Module Qc4x.
Import QtL Qc4p.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qfq QaT Qa7 QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ.
Open Scope N_scope.
Import Qa7 Qa8 Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QaP Qb6c QEo Qc4k QfA Qat Qc4l Qc4q Qc4w Qbow.
End Qc4x.
Module Qc4y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QasT Qae Qau QaP QT QJ Qab Qdr Qav5 Qeg.
Open Scope N_scope.
Import QaT QeW Qat QfA QbW.
Import SiteTracker.
Import QW2 Qb7n Qb8C.
Definition named_storage_index_covered {F}(s:state 64 F)(X:word 64->N->Prop):=forall hp st,Yn s hp ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq st)) ->YaC s hp st ->forall b len,YV st b len ->X b len.
Import QDm.
  Import QbZv Qc4W Qc4X.
Import Qc4H Qc4I QW2 QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qab QT QJ Qp8 Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4C Qb7R Qat QfA QfD SiteTracker QJ.
Import alignment.
Import Qc4D QboP QUh QauL.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4E Qc4F Qb7Y Qau Qae Qb7Z Qc4Q QDm Qc4U Qc4V Qc4W.
End Qc4y.
Module Qc4z.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qg0 Qau Qa7 Qar Qae Qaa QcJ QbC Qa0 Qbh Qde QbA QaT Qbk QZ QQ QJ Qab QU QT Qo9.
Open Scope N_scope.
Import Qju QlK Q5K Qdr QbW QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaL QaC QHM QbS QIN QkZ QpU QeJ QeW QI0 QYd Qb4A.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qct Q57 Qfi Qb4B Qb3k Qj2.
Import Q2C QbpW Quu Qay.
  Theorem YhSt(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->YemM s spec dst ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,owns b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YeZ s bs arr ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp row,Yn t hp/\Yq row=dst/\YaC t hp row) /\ registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ (forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\YeZ t bs arr.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value R0 Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:Yzq s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(Y0b s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply YeYd;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YemN s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhR s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydc s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(YhH _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybo s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
assert(Rdy:YaC s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _(record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq front)(map Yq post)(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,YcJ key(Yav item)x ->exists b len,YnK extended peers b len/\YA b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yav item<=dimword 64)by congruence.
destruct(Yeoj s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YBZ s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YwV parts hp top)in*.
set(new:=YdN item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YBZ t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoE s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoE s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaC t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaC t top r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L&Wd&Wide&Live).
split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;refine(Keep b len a(or_intror(ex_intro _ r(conj _ Seg)))C).
unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact I. }
pose proof(rows_transfer_same_old s t hp top bs arr old Block BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split.
{ exists top,new;split;[exact P|split;[change(Yq item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact(conj Protected RowsT)].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YV8 t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y0P s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcI parts records zones b len ->YcI more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcI parts records zones packet(w2n stop-w2n packet) ->YcI more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Yeok s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YA in*;lia].
Qed.
End Qc4z.
Module Qc50.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qay QZ.
Open Scope N_scope.
Import alignment.
Import Qau QbM Qbh Qa0 QeJ Qar Qfq Qae QaT Qa7 QQ QT QJ QZ QaP Qks Qeh Qbi QaQ Qiq Qdr Qbk QbA Qde Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qiq QQ Qab QJ Qar Qae.
Open Scope N_scope.
Import Qbi Qbh Qbk QbA Qde Qa0 Qa7 QaQ QpU QkZ QBq Qfi Qwj QVq Qoq.
Import QbpW Quu Qay.
  Theorem YhSu {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns -> (p=buf/\len=64 \/p=YD bs/\len=52/\w2n p+52<=w2n arr+128) ->w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->YeZ s bs arr ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YeZ t bs arr.
Proof.
intros M(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX)Choice Before After Own G Dom Byte Write R0.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Stop:Yn t hp)by(unfold Yn;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[->_]]];lia).
assert(WordFrame:forall b n a,YU b n p len ->YA b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(YAc s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YU;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(YhR s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(YhR s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YA b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:YZ t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs&TxR&Pivot&Buf&Key).
assert(Protected:YcI parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> &_)];assumption).
assert(Dt:YcV t hp dir parts records zones).
{ destruct Protected as(Cover&Rows&Zones);pose proof Dir as(_&_&_&_&_&C).
eapply(Yp0 s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YCL s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,YaC s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->YaC t hp r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yf3 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:YaC t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> &E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Ydn s hp index b k Ready S);lia. }
assert(HeatT:YBO t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YeYe s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yl6 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaC t hp r).
{ intros r I;apply(Move r(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))).
exact(RowWords r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))). }
pose proof(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply Yls;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YA;assert(i+8<=72)by(cbn in Off;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- exact(conj Packet HeatT).
Qed.
End Qc50.
Module Qc51.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfi Q4N QQ Qab Qac QT QJ Qp8 Qay Qeg Qa9.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC Qhl Qar Qau Qa0 QZ Qa7 QaT QU QbS QbA QaP.
Import lemmas.
Import Qb7Q QauW Q9f QhH QbC QcJ Qct Qat Qez.
Import alignment.
Import Qb7R Qc4z Qc50 QKT Quu Qay.
  Theorem YhSv {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret:let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,regular b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YeZ s bs arr ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\YeZ t bs arr.
Proof.
intros regular owns M Init Tin Supported Slot Fit Q D K V R0 Run.
assert(Q2:forall x,YcJ key(record_key_size spec)x ->exists b len,owns b len/\YA b len x).
{ intros a W;destruct(Q a W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
destruct(YhSt true s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns(fun _ _ H=>H)M Init Tin(or_introl Supported)Slot Fit Q2 D K V R0 Run)as(_&Tt&_&Rt).
exact(conj Tt Rt).
Qed.
Theorem YhSw {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in let key:=YD bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yal bs tx ->w2n key+52<=w2n arr+128 ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YeZ s bs arr ->evaluate(body,s)=(Some(panSem.Return rv),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\YeZ t bs arr.
Proof.
intros base owns key M Sk(Before&After)Early Inv R0 Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,mapped u ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->registered_scan_tables v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
{ intros u v Mu T Mem G D B;apply(YeYl u v bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 Mu T(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B);intros a _;now rewrite Mem. }
destruct(YeB1 s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Same&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- split;[exact(Frame s t M Inv(f_equal fst Same)(f_equal snd Same)Dom Byte)|].
exact(Yevp s t bs _ Dom Byte(fun a=>f_equal(fun mm=>mm a)(f_equal fst Same))R0).
- destruct(YhSu s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write R0)as(Iu&Ru).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(YlX u mid 40 "k" tx(Yq q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(YrX u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yq q)).
{ change(Yj(Yl en)tx 40=Word(Yq q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,YcJ key(record_key_size spec)a ->exists b len,YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx b len/\YA b len a).
{ intros a(j&J& ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold YA;rewrite(Yov key 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
destruct(YhSv en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec(Yq q)key(n2w 1)r Me Ie Member ltac:(cbn;tauto)Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia)Query Tab Key Val(YqI u en bs _ Entry Ru)Ev)as(Done&Rfin).
pose proof(YrX fin mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain&_&_&_&_&_&Code&_);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
split;[exact(Frame mid t Mid End(f_equal fst Final)(f_equal snd Final)Dom Byte)|].
exact(Yevp mid t bs _ Dom Byte(fun a=>f_equal(fun mm=>mm a)(f_equal fst Final))(YqI fin mid bs _ Exit Rfin)).
Qed.
End Qc51.
Module Qc52.
Import Qat.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qau QaL Qae Qa7 Qar Qhl QT QU QJ QrW QQ QaT Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QU QgU QbX Qab Qfq Qat Qau QaL Qar Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QrW QaL.
  Theorem YhSx {F}(s t:state 64 F)hp r key value ret(x:word 64):Ybj s hp r ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->88<=w2n x ->w2n x+24<=w2n(Yq r) ->memory t x=memory s x.
Proof.
intros Ready H Hi M T K V Run Lo Below.
pose proof Ready as Ready0.
destruct Ready0 as(_&_&_&_&_&_&_&End&pos&next&live&slots&Lay&_).
destruct Lay as((Rn&Ro&_) &Rk&_).
apply(Yk7 s t hp r key value ret Ready H Hi M T K V Run x 24 x Lo(N.le_refl _)).
- unfold Yc9 in*;lia.
- unfold YoF,YU;lia.
- unfold YA;lia.
Qed.
End Qc52.
Module Qc53.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb3R Qfi Q4N Q6l QQ Qab Qac QT QJ Qp8 Qay Qeg Qa9.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC QaL Qdo Qhl Qau Qa0 Qae QZ Qa7 Qaa QaT QbS QbA QaP.
Import lemmas.
Import Qb7Q QauW Qez Q9f QhH.
Lemma scan_words_same_memory {F}(s t:state 64 F)tx:memory t=memory s ->YnW s t tx.
Proof. unfold YnW,Yj;intros E;rewrite E;auto. Qed.
Lemma scan_words_trans {F}(s u t:state 64 F)tx:YnW s u tx ->YnW u t tx ->YnW s t tx.
Proof.
intros(A&Fields)(B&Next);split;[exact(eq_trans B A)|intros aw H off I;exact(eq_trans(Next aw(eq_trans A H)off I)(Fields aw H off I))].
Qed.
Import Qc52 Qb6P Qc4B Qbv Qoq QaL.
  Theorem YhSy {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in let key:=YD bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yal bs tx ->w2n key+52<=w2n arr+128 ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YevI buf tx s ->forall x:word 64,88<=w2n x ->w2n x+24<=w2n buf ->w2n key+52<=w2n x ->memory t x=memory s x.
Proof.
intros base owns key M Sk(Before&After)Early Inv Run Floor x X88 XBuf XKey.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
destruct(YeB1 s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Same&_)|(u&mid&At&K&G&D&B&Write&Mark&Final&_)].
- pose proof(f_equal fst Same:memory t=memory s)as E;now rewrite E.
- pose proof(YeYl s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write)as Iu.
pose proof(YemD s u bs tx msg fence first owns key 52(proj1 Inv)Own ltac:(lia)ltac:(lia)Write)as Prefix.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h&os&fs&ws&Hu&_&Hlim&_&T72&_&_&_&_&Ts&_&Rows&_&Grp&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(YlX u mid 40 "k" tx(Yq q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(YrX u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Fields:YEK en transaction_code tx(Yq q)key).
{ split;[change(FLOOKUP(globals(Yl en))(strlit "ts")=Some(ValWord tx));now rewrite Entry|].
split;[change(memaddrs(Yl en)(tx+n2w 40)%w);rewrite Entry;exact(proj1 Slot)|].
split;[change(Yj(Yl en)tx 40=Word(Yq q));rewrite Entry;exact(proj2 Slot)|auto]. }
destruct(YexS en fin bs pl rows n bo arr tx log buf msg fence first packet stop r(ex_intro _ tx(ex_intro _(Yq q)(ex_intro _ key Fields)))Me(proj1 Ie)Ev)as(Head&Keep).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory u)as A.
pose proof(f_equal(@memory 64 F)Exit:memory mid=memory fin)as Z.
pose proof(f_equal fst Final:memory t=memory mid)as E.
assert(Inq:List.In q((os++fs)++ws))by(rewrite Eq;apply List.in_or_app;left;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity).
assert(Ready:Ybj en h q).
{ destruct(proj1(Grp)q Inq)as((LowQ&WidthQ&WideQ&ContentQ) &_).
split;[exact LowQ|split;[exact WidthQ|split;[exact WideQ|]]].
apply(Yl6 u en h h(Yq q)(Yav q)(table_stride q)(table_lanes q)(table_arrays_at q)ContentQ(N.le_refl _)WidthQ eq_refl).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cellQ _ _;change(memory(Yl en)cellQ=memory u cellQ);now rewrite Entry. }
assert(He:Yn en h)by(change(Yn(Yl en)h);rewrite Entry;exact Hu).
assert(T40:memory s(tx+n2w 40)%w=Word(Yq q)).
{ rewrite<-(Write(tx+n2w 40)%w ltac:(right;rewrite Yo by(pose proof(w2n_lt fence);lia);lia));exact(proj2 Slot). }
assert(Below:w2n x+24<=w2n(Yq q)).
{ unfold YevI,Y8 in Floor;rewrite T40 in Floor;cbn in Floor;lia. }
rewrite E,Z,(YhSx en fin h q key(n2w 1)r x Ready He Hlim Me Tab Key Val Ev X88 Below),A.
exact(Write x(or_intror XKey)).
Qed.
End Qc53.
Module Qc54.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qar Qae Qaa Qau QaP QbT QcA QG QQ QT QN QJ Qaf QY Qab QU QeJ Qdr Qav5 Qeg.
Open Scope N_scope.
Import QaQ Qa0 Qbh QaT QbA QeW Qat QeJ Qbk QaL QdZ QZ QbC QPY Qie Qj2 QVK QazP Qauv QfA QbW Qag Qeo Qwj QlK.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:=YZ s bs tx msg fence first owns/\YVA s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>YcI parts records zones packet bytes/\YBO s hp parts records zones msg).
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QeW Qau Qbh QbC Qa0 QeJ QcJ Qar Qfq Qae QaL QaT Qa7 QU QY QQ QN QT Qaf QJ QZ QaP QbW Qbi QaQ Qiq Qdr Qbk QbA Qde Qeo Qat.
Import Base.
Import words alignment.
Import QZ QT QU Qaa Qiq QQ QbC Qab QJ QaL QN Qar Qae Qbi Qbh Qbk QbA Qde Qa0 Qa7 QaQ QlK QkZ QVK Qie QBq Qfi Qj2 QbpW Quu.
  Theorem YhSz {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes(extra ending:word 64 -> (word 64->N->Prop) -> (word 64->Prop) ->YzF ->Prop):YVA s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) -> (forall hp parts records zones old fresh,YcV s hp dir parts records zones ->YTm parts records zones bs tx buf cell ->List.Forall2(YaU s tx)tx_rows fresh ->Ydc s hp(YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) -> (forall r,List.In r(old++fresh) ->YuP parts records zones r) ->extra hp parts records zones ->exists top more rs zs,w2n hp<=w2n top/\ YpS hp parts records zones more rs zs/\ YcV t top dir more rs zs/\ (forall base len a,YcI parts records zones base len ->YA base len a ->memory t a=memory s a) /\ ending top more rs zs) ->YeZ s bs arr ->YVA t bs pl rows n bo arr tx log buf cell dir floor packet bytes ending/\YeZ t bs arr.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads&IX)Dom Byte Global Advance R0.
destruct(Advance hp parts records zones old fresh Dir Regions T Group Sep Reads)as(top&more&rs&zs&Grow&Step&End&Keep&Next).
assert(Below:forall b len,YcI parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,YcI parts records zones b len ->YcI more rs zs b len).
{ intros b len R;exact(YZd hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
assert(Move:forall r,YaC s hp r ->YuP parts records zones r ->YaC t top r).
{ intros r(Base&W&Wide&Live)S;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len a(S b len Seg)Inside). }
pose proof Regions as(Bs&Tx&Cell&Buf&Key).
pose proof(Below _ _ Bs)as BsEnd;pose proof(Below _ _ Tx)as TxEnd.
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep bs 80 a Bs))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaC t top r).
{ intros r I;exact(Move r(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))(Sep r(in_or_app _ _ _(or_introl I)))). }
pose proof(rows_transfer_same_old s t hp top bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
exists top,more,rs,zs,old,fresh,index;split;[exact(proj1 End)|split;[exact End|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep bs 80 a Bs))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep tx 72 a Tx))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*eapply Yls;[exact Group|exact Grow|exact Dom|exact Byte|].
intros r b len a I Seg;exact(Keep b len a(Sep r I b len Seg)).
*split.
-- intros r I Case;apply(Move r);[apply(Strong r I)|exact(Sep r I)].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(Keep tx 72 _ Tx).
unfold YA;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
-- split;[intros r I b len Seg;apply Protect;exact(Sep r I b len Seg)|].
split;[now rewrite Global|split;[exact Width|split;[exact Start|split;[exact(Move index Ready Safe)|split;[exact Apart|split;[exact Scratch|]]]]]].
split;[intros b len Seg;apply Protect;exact(Safe b len Seg)|].
split;[exact(Ye9F hp dir _ _ _ _ _ _ floor Floor Bound Step)|split;[lia|]].
exact(conj(conj(Protect _ _ Bs)(conj(Protect _ _ Tx)(conj(Protect _ _ Cell)(conj(Protect _ _ Buf)(Protect _ _ Key)))))(conj Next IX)).
Qed.
  Theorem YhT0 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns -> (forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybj u h r/\Yj u tx 16=Word(Yq r)) ->YeZ u bs arr ->registered_scan_tables z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YeZ z bs arr.
Proof.
intros M Base Root Target Look Build At Run Low Inv Index R0.
split;[exact(YeYj start en b u z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build At Run Low Inv Index)|].
destruct Inv as(Tables&Cat).
pose proof Tables as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
pose(Operand:=fun hp old fresh reg parts records zones Rows Group Sep=>YeYi u tx hp old fresh reg parts records zones Rows Group Sep Index).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build At)))as Code.
assert(Key:keeps_key(Yaf false)YeC6 cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
refine(proj2(YhSz u z bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>YcI parts records zones packet bytes/\YBO u hp parts records zones msg) (fun hp parts records zones=>YcI parts records zones packet bytes/\YBO z hp parts records zones msg)Cat Dom Byte(Yap _ _ vector_index_closed(cmd,u)Code Key _ _ Run)_ R0)).
intros hp parts records zones old fresh Dir Regions T G Sep(Packet&Heat).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeYZ start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (Operand _ _ _ _ _ _ _ T G Sep))as(top&more&rs&zs&Grow&Step&End&Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split]]]].
+exact(proj1(YeYb u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End)).
+exact(YeYf u z h top dir parts records zones more rs zs msg Dir Step(proj1 Grow)Dom Byte Heat Keep).
Qed.
End Qc54.
Module Qc55.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qar Qa0 Qde QaT Qbk QZ QQ QG QJ Qaf QY Qab QU QT QN Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaC QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfi Qb4D Q4N QI0 Qab QaT QU Qb7p QjH QcQ.
Import SourceSemantics Parameters.
Import Qb7q Qb7 QcR Qan Qah Qai QbL9 QKI.
Import alignment.
Import QgI Qb6Y QbLA QbLB Qaw.
Import QboR QbpV QbpW Qb7i Quu Qay.
  Theorem YhT1 input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yrd false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yiz s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG s msg ->YeZ s bs arr ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->evaluate(Yrd false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\YbG t msg/\ YeZ t bs arr/\forall x:word 64,YA(YD bs)(w2n bo-w2n(YD bs))x ->lo<=w2n x ->memory t x=memory s x.
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable R0 K88 KBo BoArr ArrBuf Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YJ _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrX u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye4p false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:Yiz g aw addr)by(change(Yiz(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaF=Some(ValWord nib));now rewrite En).
pose proof(Yfoj input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as Ready.
pose proof(Yfol input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init) (YnJ s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(YnJ m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(reached_trans _ _ _ _ _ _ Full A)as AR.
destruct(Yh1U input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia)(YqI s g bs _ En R0)K88 KBo BoArr)as(RowsM&XM).
destruct(Yh1V start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yab _ _ _ D)AR B Low Hi Align Key(Frame m a After Ready)Sa(YqI m a bs _ After RowsM)Alloc)as(TabZ&RowsZ).
destruct(Yexw start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M(Yab _ _ _ D)AR B Low Hi Align Key(Frame m a After Ready)Alloc)as(_&KeepA).
split;[exact(Frame z t Exit TabZ)|split;[|split;[exact(YqI z t bs _ Exit RowsZ)|]]].
- exact(YnJ z t msg Exit(Yfok start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yab _ _ _ D)AR B Low Hi Align Key(Frame m a After Ready)Sa Alloc)).
- intros x XGap Lo.
assert(X88:88<=w2n x)by(unfold YA in XGap;lia).
assert(XBo:w2n x+8<=w2n bo)by(unfold YA in XGap;lia).
change(memory(Yl t)x=memory s x);rewrite Exit;change(memory z x=memory s x).
rewrite(KeepA x X88 ltac:(right;split;[lia|left;lia])).
change(memory(Yl a)x=memory s x);rewrite After;change(memory m x=memory s x).
rewrite(XM x XGap Lo).
change(memory(Yl g)x=memory s x);now rewrite En.
Qed.
End Qc55.
Module Qc56.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qar Qaa QbC Qa0 Qde QaT Qbk QZ QQ QG QJ QY Qab Qac QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaL QaC QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfi Qb4D Q4N QI0 Qab QaT QU Qb7p QjH QcQ.
Import SourceSemantics Parameters.
Import Qb7q QUN Qb7 QcR Qan Qah Qai QaW QbL9 QKI QboQ Qav7 Q8E Qew QfA.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import QgI Qb6Y Qb7l QboR QAg QboS.
Import Qb3R Qfi Q4N Q6l QQ QG QY Qab Qac QT QJ Qp8 Qb7 Qeg Qah Qat QaC QaL QasS Qhl Qar Qau Qa0 QZ Qa7 Qaa QaT QU QbS Qca QaP Qez QKS.
Import Q8E QbC ProtectedGlobal.
Import Qc4D Qc50 Qc55 Quu Qay.
  Theorem YhT2 {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in YBw p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YeZ s bs arr ->evaluate(p,s)=(None,t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YnW s t tx/\(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) /\YeZ t bs arr.
Proof.
intros base owns Piece M K Low Hi Inv R0 Run.
destruct(YMe s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Own:owns buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YvL k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(YhSu s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns buf 64 M Inv(or_introl(conj eq_refl eq_refl))Low Hi Own G D Byte Words R0)as(Tb&Rb).
split;[exact Tb|split;[exact(YemD s t bs tx msg fence first owns buf 64(proj1 Inv)Own ltac:(lia)Hi Words)|split;[exact Words|exact Rb]]].
Qed.
  Theorem YhT3 input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->reached YcB x index_body en ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Tables en ->aligned 3 buf ->YbG en msg ->YeZ en bs arr ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->((Tables t/\YbG t msg) /\YmW en t tx(Yfd owns lo bs arr buf)) /\ YeZ t bs arr/\forall x:word 64,YA(YD bs)(w2n bo-w2n(YD bs))x ->lo<=w2n x ->memory t x=memory en x.
Proof.
intros owns Tables D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Init Align Stable R0 K88 KBo BoArr ArrBuf Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx.
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrX u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
set(wanted:=Yfd owns lo bs arr buf).
set(Gap:=fun x:word 64=>YA(YD bs)(w2n bo-w2n(YD bs))x).
set(Inv:=fun u=>((Tables u/\YbG u msg) /\YmW en u tx wanted) /\ YeZ u bs arr/\forall x,Gap x ->lo<=w2n x ->memory u x=memory en x).
assert(Transfer:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((Tu&Su) &O) &Ru&Xu).
split;[exact(conj(conj(Frame u v E Tu)(YnJ u v msg E Su))(Yu2 en u v tx wanted O(YE0 u v tx wanted E)))|].
split;[exact(YqI u v bs _ E Ru)|].
intros y G Ly;rewrite<-(Xu y G Ly);exact(f_equal(fun z=>memory z y)E). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
apply(Transfer(Yl t)t(eq_sym(Id t))).
refine(YeCV en buf Inv Me _ _ t ret KB(Transfer en _(Id en) (conj(conj(conj Init Stable)(YE0 en en tx wanted eq_refl))(conj R0(fun y _ _=>eq_refl))))Run).
- intros p a b Piece Reach Key Ev Ta.
pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YMe a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Transfer b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(((Ta' &Sa) &O) &Ra&Xa).
destruct(YhT2 a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Ra Ev)as(Tb&Fd&Words&Rb).
split;[split;[exact(conj Tb(Yexz a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Sa Ev))|]|split;[exact Rb|]].
+apply(Yu2 en a b tx wanted O);split;[exact Fd|intros w(_&_&_&Away&_);exact(Words w Away)].
+intros y G Ly;rewrite(Words y ltac:(left;unfold Gap,YA in G;lia));exact(Xa y G Ly).
- intros a b v Reach Key Ta Ev.
destruct(YgzG start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1 Init)KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib)).
{ rewrite(Yks input ctxt s0 k out a _ D Root OA), <-(Yks input ctxt s0 k out en _ D Root Out);exact Nib. }
change(reached index_body en(Yrd false)a)in Reach.
pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Transfer b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(((Ta' &Sa) &O) &Ra&Xa).
destruct(YhT1 input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Sa Ra K88 KBo BoArr ArrBuf Ev ltac:(lia))as(Tb&Sb&Rb&Xb).
split;[split;[exact(conj Tb Sb)|]|split;[exact Rb|]].
+exact(Yu2 en a b tx wanted O(YgzI input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Ev ltac:(lia))).
+intros y G Ly;rewrite(Xb y G Ly);exact(Xa y G Ly).
Qed.
End Qc56.
Module Qc57.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qar Qaa Qau QaP QbT QcA QG QQ QT QN QJ QY Qab Qac QU Qdr Qav5 Qeg.
Open Scope N_scope.
Import QaQ Qat QaL QdZ QZ QbC Q6l QPY QfA QazN QaC.
Import Qfi Q4N Qb6V SiteTracker.
Import QgI Qb6Y Qk3 Qb7n QwL QDm QbZv QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfi Q6l QaQ QQ QG QY Qab Qac QN QT Qp8 Qb7 Qay Qeg Qa9 Qah.
Import QaL QaC QZ Qat QbS QU QbT QfA QcA SiteTracker Qaa Qb6V Q4N QJ.
Import alignment.
Import Qb6Y Qc4E QwL QPY QaL Qau Qar Quu QgI Qai Qan QcR Qew Qp8 Qah Qay Qb7 QbS.
Import Qfi Qa7 QDm Qk3 QaQ Qc51 Qc53 Qc54 Qb6V Qc56 QcD QgY QaC QbC.
  Theorem YhT4 input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in let lo:=N.max(w2n nib+64)(w2n YG)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n(YD bs)+52<=w2n bo ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(Yl caller) ->Inv(Yl fin) ->YeZ(Yl caller)bs arr ->YeZ((Yl fin))bs arr/\(forall y:word 64,YA(YD bs)(w2n bo-w2n(YD bs))y ->lo<=w2n y ->w2n(YD bs)+52<=w2n y ->memory(Yl fin)y=memory(Yl caller)y) /\forall off,16<=off/\off+8<=72 ->memory(Yl fin)(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan Ord Low BoArr ArrBuf KBo52 caller ls fin rv u At Ev Pre _ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ ToScan At)as To.
destruct Pre as(((X&Inc&T&Mk) &Sc) &_&_).
destruct(Yez5(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(YoU input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
pose proof(YqI(Yl caller)u bs _ eq_refl Rc)as Ru.
destruct(YhSw u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ru Ev)as(_&Rf).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
split;[exact(YqI fin(Yl fin)bs _(Id fin)Rf)|split].
2:{ pose proof(proj1 Ord)as Ob.
intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w).
rewrite(YhSy u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ReadFloor(bo+n2w off)%w ltac:(lia)ltac:(lia)ltac:(lia));reflexivity. }
intros y G Ly Ky.
assert(Y88:88<=w2n y)by(unfold YA in G;destruct Ord as(Ob&_);lia).
assert(YBuf:w2n y+24<=w2n buf)by(unfold YA in G;lia).
change(memory fin y=memory(Yl caller)y).
rewrite(YhSy u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ReadFloor y Y88 YBuf Ky).
reflexivity.
Qed.
Theorem YhT5(start en b x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in let lo:=N.max(w2n nib+64)(w2n YG)in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->reached Yba en Ybp b ->reached Ybp b YcB x ->sourceBase<=w2n msg ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->88<=w2n(YD bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(YD bs)<=w2n bo ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->YeZ u bs arr ->YeZ(z)bs arr/\(forall y:word 64,YA(YD bs)(w2n bo-w2n(YD bs))y ->lo<=w2n y ->w2n(YD bs)+52<=w2n y ->memory z y=memory u y) /\forall off,16<=off/\off+8<=72 ->memory z(bo+n2w off)%w=memory u(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X&Inc&Rg&Mk) &Su) &Ret&_)_ Ru.
destruct Rg as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybj u h r/\Yj u tx 16=Word(Yq r)).
{ intros key K;destruct(YeYU start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeYV x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
destruct(YhT0 start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build(reached_trans _ _ _ _ _ _ Scan At)Run Low Tu Key Ru)as(_&Rz).
destruct(Y0b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tu)as(Group&Cat).
destruct(YewF start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv M Base Root Target Look Build Scan At Run Group Cat Rx Capture Ret)as(Keep&_).
split;[exact Rz|split].
- intros y G Ly Ky;unfold YA in G;exact(Keep y ltac:(lia)ltac:(lia)).
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
exact(Keep(bo+n2w off)%w ltac:(lia)ltac:(lia)).
Qed.
Theorem YhT6 input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in let lo:=N.max(w2n nib+64)(w2n YG)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->registered_scan_tables x bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->aligned 3 buf ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n bo+88<=w2n arr ->lo<=w2n bo ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(Yl caller) ->Inv(Yl fin) ->YeZ(Yl caller)bs arr ->YeZ((Yl fin))bs arr/\(forall y:word 64,YA(YD bs)(w2n bo-w2n(YD bs))y ->lo<=w2n y ->w2n(YD bs)+52<=w2n y ->memory(Yl fin)y=memory(Yl caller)y) /\forall off,16<=off/\off+8<=72 ->memory(Yl fin)(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan KB Nib L F I Before Hi U P Capture Init Align K88 KBo BoArr ArrBuf BoArr88 LoBo caller ls fin rv u At Ev Time((_&Sc) &_)_ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YhS3 start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybt=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))Ybt=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaF=Some(ValWord nib));now rewrite Fr).
pose proof(YqI(Yl caller)u bs _ eq_refl Rc)as Ru.
destruct(YhT3 input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init)) (YrX x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YnJ(Yl caller)u msg eq_refl Sc)Ru K88 KBo BoArr ArrBuf Ev Time)as((_&Obs) &Rf&Xf).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
split;[exact(YqI fin(Yl fin)bs _(Id fin)Rf)|split].
- intros y G Ly Ky;change(memory fin y=memory(Yl caller)y);rewrite(Xf y G Ly);reflexivity.
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w).
rewrite(proj2 Obs(bo+n2w off)%w);[reflexivity|].
split;[unfold lo in*;lia|split;[lia|split;[right;lia|split;[left;lia|]]]].
exists bo,72;split;[left;left;left;unfold Ybz,journal_output_regions,YLV;right;right;right;left;left;right;left;split;reflexivity|unfold YA;lia].
Qed.
End Qc57.
Module QJv.
Import QW2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qab QT QJ Qp8 Qay Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4C Qb7R Qat QfA QfD SiteTracker QJ.
Import alignment.
Import Qc4D QboP QUh QauL.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4E Qc4F.
Import panLang.
Import Qc4G QfC QaT.
Local Abbreviation YHu:=(While outer_guard YcB).
Import QCx QL7 Qau Qar.
Import Qc4Y Qc4Z QzN.
  Import Quu Qay.
  Definition Yoo(b:state 64 HostMemory.HostMemory)(bs bo arr tx buf:word 64)(lo:N)(u:state 64 HostMemory.HostMemory):Prop:=YjC u bs tx buf arr/\YeZ u bs arr/\ (forall y:word 64,YA(YD bs)(w2n bo-w2n(YD bs))y ->lo<=w2n y ->w2n(YD bs)+52<=w2n y ->memory u y=memory b y) /\ forall off,16<=off/\off+8<=72 ->memory u(bo+n2w off)%w=memory b(bo+n2w off)%w.
End QJv.
Module Qc58.
Import QtL Qc4p.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qfq QaT Qa7 QN QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ QN.
Open Scope N_scope.
Import Qa7 Qa8 Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QaP Qb6c QEo Qc4k QfA Qat Qc4l Qc4q Qc4w Qbow.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qc4x Qbos.
    End Qc58.
Module Qc59.
Import QVq Qey.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qae Qau QaP QT QJ Qab Qdr Qav5 Qeg.
Open Scope N_scope.
Import Qbh QaT QbA Qat Qbk QfA.
Import Qfi SiteTracker.
Import Qb7n QwL QZA.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qau Qbh Qfq Qae QaT Qa7 QT QJ QaP Qiq Qdr Qbk QbA Qde Qat.
Import Base.
Import words alignment.
Import QT Qiq Qab QJ Qae Qbh Qbk QbA Qde Qa7 QkZ QBq Qfi QVq Qey QbpW Quu Qlr QpU.
  Theorem YhT7 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X:word 64->N->Prop):registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Ydf s bs tx buf arr msg owns X ->memaddrs t=memaddrs s ->be t=be s ->Ycd X s t ->YeZ s bs arr ->YeZ t bs arr.
Proof.
intros(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&_)(_&_&_&_&Cover)Dom Byte Keep R0.
pose proof Runtime as(h&oo&ff&ww&Ptr&Al&Max&BsTx&TxF&FM&MF&FH&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YAc s bs tx msg fence first hp owns Runtime H)as(os&fs&ws&Bl&Tr&Warm&Gr&_).
assert(Frame:forall a,YiD bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Bl Tr Warm Gr a C)as(p&k&A&S);exact(Keep p k a A S). }
assert(BoEq:old=os).
{ apply(YhR s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaC t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
exact(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0).
Qed.
End Qc59.
Module Qc5A.
Import QtL Qc4p.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qfq QaT Qa7 QN QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ QN.
Open Scope N_scope.
Import Qa7 Qa8 Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QaP Qb6c QEo Qc4k QfA Qat Qc4l Qc4q Qc4w Qbow.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qc4x Qbos.
  Import Qc58.
  End Qc5A.
Module Qc5B.
Import QtL Qc4p.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qfq QaT Qa7 QN QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ QN.
Open Scope N_scope.
Import Qa7 Qa8 Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QaP Qb6c QEo Qc4k QfA Qat Qc4l Qc4q Qc4w Qbow.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qc4x.
  Import Qc58 Qc5A Qbou Qbos.
  End Qc5B.
Module Qc5C.
Import QtL Qc4p.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qar Qfq QaT Qa7 QN QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ QN Qar.
Open Scope N_scope.
Import Qa7 Qa8 Qyj Qag Qlr Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qfi Qb6b.
Import panLang.
Import QaP Qb6c QEo Qc4k QfA Qat Qfi Qc4l QwL Qc4q Qc4w Qbow.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qc4x Qbos.
  Import Qc58 Qc5A Qlr QVq QwL.
  Lemma YhT8 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X:word 64->N->Prop):registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Ydf s bs tx buf arr msg owns X ->Ycd X s t ->forall a,YA tx 72 a ->memory t a=memory s a.
Proof.
intros(Runtime&_)(_&_&_&_&Cover)Keep a C.
pose proof Runtime as(h&oo&ff&ww&Ptr&_).
destruct(YAc s bs tx msg fence first h owns Runtime Ptr)as(os&fs&ws&Bl&Tr&Warm&Gr&_).
destruct(Cover h os fs ws Ptr Bl Tr Warm Gr a(or_intror(or_introl C)))as(p&k&A&S);exact(Keep p k a A S).
Qed.
  End Qc5C.
Module Qc5D.
Import QtL Qc4p.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qfq QaT Qa7 QN QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ QN.
Open Scope N_scope.
Import Qa7 Qa8 Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QaP Qb6c QEo Qc4k QfA Qat Qc4l Qc4q Qc4w Qbow.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qc4x.
  Import Qc58 Qc5A Qc5C Qc5B Qbou Qbos.
  End Qc5D.
Module Qc5E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qc4a QW2 QazN QaC QhH Qb7 Qbk QbW QeV Qew Qat QfA Qp8 QZ QT Qag Qc4V Qb7S Qb7Z QU QbS Qan Qah QgI QDm Qauv QQ Qa9 Qno QCe QcR QPb Qac Qai QdZ QJ Qcv Qbv QCB Qfi Qk3 QY QaL Qay1 QN QQf Q6l Qar Qau QG Qay QwL QBz QaT QcA QbT Qae QbA Qa0 Qcy QazP QPY.
Open Scope N_scope.
Example vector_storage_index_closed:forallb(Qag.entry_ok(Yaf true)YeC6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
  Import SourceSemantics.
  Theorem YhT9 {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv X Y:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b YcB x ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->YPq u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YPq z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->YnW x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->forall(stop:word 64)len0(sources:word 64->N->Prop)b0,w2n msg+176<=w2n fence+len0 ->YjT b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources ->YbD u msg ->YbD z msg.
Proof.
intros M Base Root Target Look Build Scan At Run Low Ru Rz Rx Capture Retained BsBuf BufTx stop len0 sources b0 Fit((Runtime&Cat) &_).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybj u h r/\Yj u tx 16=Word(Yq r)).
{ intros key K;destruct(YeYU start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeYV x u bs tx msg fence first _ Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&_&_&_&_&_&_&_&_&_&Regions& (_&Slab) &_).
pose proof Runtime as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tl&_&Gr&ND&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(YeYi u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(YeYZ start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(top&more&rs&zs&Grow&_&End&Keep).
apply(YrU u z msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep fence len0 a);[exact Slab|unfold YA in*;lia].
Qed.
Theorem YhTA input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydf u bs tx buf arr msg owns X ->YPq fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YbD u msg ->YbD fin msg.
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong&Span&Apart&ReadFloor&CovIx).
destruct Rf as(StrongF&SpanF&SepF&FloorF&_).
destruct Wu as(Cover&Xb&Xp&Cov&LC).
pose proof(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(YoU input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(proj1 Tu)as(hu&os&fs&ws&H&A&L&BsTx&TxF&FM&MF&FH&Block&Ts&Bl&Tl&_&Gr&ND&_).
rewrite Block in B;injection B as<-.
destruct(YhSO u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Yg0 u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yexc u fin hp top X H T))as(_&Origin&_&_).
set(key:=YD bs)in*.
destruct Ord as(KeyLo&KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo u tx _ fs spec Tl Member)as(xs&q&ys&Eq&Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->Ybj u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,YV q p size ->YU key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold YU in*;lia. }
destruct Rq as(Slot&_).
pose proof(w2n_lt fence).
destruct(YexU u fin hu tx key q rv Mu H A L Sk ltac:(lia)ltac:(lia)Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top&Pt&_&Grow&_) &_&Keep).
apply(YrU u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep msg 176 a);[lia|lia|lia|unfold YU;lia| |exact C].
intros c w Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold YU in*;lia.
Qed.
Theorem YhTB input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix Y:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->reached YcB x(Yh guestFn_idx_start_account)u ->FLOOKUP(globals u)Ybt=Some(ValWord buf) ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YB7 u bs X ->YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->aligned 3 buf ->YbG u msg ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->YPq fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->YbD u msg ->YbD fin msg.
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
assert(Initial:YdW u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X u dir packet) /\ YOl u dir buf/\YsU u bs/\Y8(memory u)tx 40=Y8(memory u)tx 40/\YrB u u)by exact(conj Input(conj Span(conj Apart(conj eq_refl(YDA u u eq_refl))))).
pose proof(proj1 Input)as(hu&os&fs&ws&H&A&Lim&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&ND&_).
set(K:=fun(b:word 64)(len:N)=>b=msg/\len=176).
assert(KBd:forall h b len,Yn u h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b).
{ intros h b len Hh(-> & ->);assert(h=hu)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in*;change(w2n YG)with 2701132496 in*. lia. }
assert(KBf:forall b len,K b len ->YU b len buf 64)by(intros b len(-> & ->);right;lia).
assert(K72:forall h r,Yn u h ->Ybj u h r ->Yj u bs 72=Word(Yq r) ->Yau K r).
{ intros h r Hh R Gr72.
destruct(YEH _ _ _ 6%nat YaJ Bl eq_refl)as(q&J& ((_&Slot) &_)).
change(Yj u bs 72=Word(Yq q))in Slot.
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;eapply List.nth_error_In;exact J).
assert(r=q)by(apply(Ya8 u h hu r q R(proj1(proj1 Gr q Iq)));congruence);subst r.
intros b len c w(-> & ->)Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold YU in*;lia. }
assert(KAI:forall h r,Yn u h ->YaC u h r ->FLOOKUP(globals u)(Yaf false)=Some(ValWord(Yq r)) ->Yau(Yu5 K buf)r).
{ intros h r Hh R N b len c w[(-> & ->)|(-> & ->)]Sc.
- pose proof(proj1(Stable h r Hh N R c w Sc));unfold YU in*;lia.
- destruct(proj2 Input)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&ApartAI&BufAI&_).
assert(r=ai).
{ apply(Ya8 u h hc r ai(YaQ u h r R)(YaQ u hc ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;exact(BufAI buf 64 c w(conj eq_refl eq_refl)Sc). }
pose proof(YhST input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
apply(YrU u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;exact(Kept msg 176 a(conj eq_refl eq_refl)C).
Qed.
End Qc5E.
Module Qc5F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QBz QQf QPb QgI Qai Qan QcR Qew Qb7Z Qp8 Qah Qay Qb7 QbS Qlr Qbv Qar Qae Qaa Qau QaP QbT QcA QG QQ QT QN QJ Qaf QY Qab Qac QU Qdr Qav5 Qeg.
Open Scope N_scope.
Import Qa0 Qbh QaT QbA Qat Qbk QaL QdZ Qcv QZ Qcy QbC Q6l QPY QazP Qauv QfA QbW QazN Qag QaC Qfi Qk3 Qa7 QCB.
Example vector_storage_index_closed:forallb(Qag.entry_ok(Yaf true)YeC6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import QDm QUm QzN Qb8J Qk3 QbA.
  Import SourceSemantics.
Import Qc4V Qb7S QhH Qa9 QwL Qbi QW2 Qc4U Qc4a Qcr QeV Qc4b.
Import Qc3g QboM Qaz5.
  Lemma YhTC {F}(s t:state 64 F)bs tx hp os fs ws:List.Forall2(YaU s bs)(block_rows++[YaJ])os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybj s hp r) ->List.NoDup(map Yq((os++fs)++ws)) ->w2n tx+72<dimword 64 ->Ycd(scan_kept s bs tx(os++fs))s t ->YQW s t tx.
Proof.
intros Bl Tl Rd ND Fit Keep.
split;[exact(YhRF s t _ tx 72 32 Keep(or_intror(or_introl(conj eq_refl eq_refl)))ltac:(lia)Fit)|].
intros h src Live Slot.
destruct(Ybo s tx _ fs(Build_record_table 32 20 24 8)Tl ltac:(cbn;tauto))as(xs&q&ys&Eq& (_&Stamp) &Width&_).
assert(Q:List.In q fs)by(rewrite Eq;apply List.in_elt).
assert(Qi:List.In q(os++fs))by(apply List.in_or_app;now right).
change(Yj s tx 32=Word(Yq q))in Stamp.
assert(src=q)by(apply(Ya8 s h hp src q Live(Rd q Qi));congruence);subst src.
destruct(Ybo s bs _ os YaJ Bl ltac:(apply List.in_or_app;right;now left))as(us&mark&vs&B& (_&M) &_).
change(Yj s bs 72=Word(Yq mark))in M.
assert(NeB:Yq q<>Y8(memory s)bs 72).
{ change(Yq q<>theWord(Yj s bs 72));rewrite M.
rewrite<-List.app_assoc in ND.
intros E;apply(YeWN os(fs++ws)mark q ND);[rewrite B;apply List.in_elt|apply List.in_or_app;now left|symmetry;exact E]. }
destruct(Ybo s tx _ fs(Build_record_table 40 52 56 8)Tl ltac:(cbn;tauto))as(us1&codeRow&vs1&C& (_&Code) &W&_).
change(Yj s tx 40=Word(Yq codeRow))in Code.
assert(NeT:Yq q<>Y8(memory s)tx 40).
{ change(Yq q<>theWord(Yj s tx 40));rewrite Code;intro E.
assert(I:List.In codeRow(os++fs))by(apply List.in_or_app;right;rewrite C;apply List.in_elt).
pose proof(Ya8 s hp hp q codeRow(Rd q Qi)(Rd codeRow I)E)as Same.
change(Yav q=20)in Width;change(Yav codeRow=52)in W;congruence. }
intros p n a S A;apply(Keep p n a);[right;right;exists q;auto|exact A].
Qed.
Theorem YhTD {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv X Y:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b YcB x ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->YPq u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YPq z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->YnW x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YjC u bs tx buf arr ->(YQW u z tx/\(YvV u bs ->YvV z bs)) /\YjC z bs tx buf arr/\(forall a,YA tx 72 a ->memory z a=memory u a).
Proof.
intros M Base Root Target Look Build Scan At Run Low Ru Rz Rx Capture Retained BsBuf BufTx P.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
destruct Rz as(InputZ&SpanZ&SepZ&FloorZ&_).
destruct(Yez2 start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv X M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span)as(Origin&_&_).
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybj u h r/\Yj u tx 16=Word(Yq r)).
{ intros key K;destruct(YeYU start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeYV x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&_&_&_&_&_&_&_&_&_&Regions&_).
pose proof Runtime as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tl&_&Gr&ND&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(YeYi u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(YeYZ start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(top&more&rs&zs&Grow&_&End&Keep).
assert(Rd:forall r,List.In r(os++fs) ->Ybj u hp r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(Eo:old=os).
{ apply(Ytw u hp hp bs _ old os B Bl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl I))))|intros r I;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(Ytw u hp hp tx _ fresh fs T Tl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror I))))|intros r I;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct Regions as(Bs&Trr&_).
assert(Kept:Ycd(scan_kept u bs tx(os++fs))u z).
{ intros b0 len a K C;apply(Keep b0 len a);[|exact C].
destruct K as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];[exact Bs|exact Trr|exact(Sep r Ir b0 len S)]. }
assert(Grows:forall h',Yn z h' ->w2n hp<=w2n h').
{ intros h' P';pose proof(proj1 End)as Pt;unfold Yn in Pt,P';rewrite Pt in P';injection P' as<-;exact(proj1 Grow). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[split;[exact(YhTC u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(YhRK u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YhRH u z bs tx buf arr dir hp os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanZ FloorZ(YhSU z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputZ)SepZ P).
Qed.
Theorem YhTE input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydf u bs tx buf arr msg owns X ->YPq fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YjC u bs tx buf arr ->(YQW u fin tx/\(YvV u bs ->YvV fin bs)) /\YjC fin bs tx buf arr/\(forall a,YA tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx P.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong&Span&Apart&ReadFloor&CovIx).
destruct Rf as(StrongF&SpanF&SepF&FloorF&_).
destruct Wu as(Cover&Xb&Xp&Cov&LC).
pose proof(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(YoU input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(proj1 Tu)as(hu&os&fs&ws&H&A&L&BsTx&TxF&FM&MF&FH&Block&Ts&Bl&Tl&_&Gr&ND&_).
rewrite Block in B;injection B as<-.
destruct(YhSO u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Yg0 u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yexc u fin hp top X H T))as(_&Origin&_&_).
set(key:=YD bs)in*.
destruct Ord as(KeyLo&KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo u tx _ fs spec Tl Member)as(xs&q&ys&Eq&Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->Ybj u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,YV q p size ->YU key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold YU in*;lia. }
destruct Rq as(Slot&_).
pose proof(w2n_lt fence).
destruct(YexU u fin hu tx key q rv Mu H A L Sk ltac:(lia)ltac:(lia)Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top&Pt&_&Grow&_) &_&Keep).
assert(Q40:Yq q=Y8(memory u)tx 40).
{ destruct Slot as(_&G40);change(Yj u tx 40=Word(Yq q))in G40;change(Yq q=theWord(Yj u tx 40));rewrite G40;reflexivity. }
assert(Kept:Ycd(scan_kept u bs tx(os++fs))u fin).
{ intros b0 len a K C;destruct K as[(-> & ->)|[(-> & ->)|(r&Ir&N72&N40&S)]].
- apply(Keep bs 80 a);[lia|lia|lia|unfold YU;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)bs 80 c w BsOwn Sc).
- apply(Keep tx 72 a);[lia|lia|lia|unfold YU;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)tx 72 c w TxOwn Sc).
- assert(Ir':List.In r((os++fs)++ws))by(apply List.in_or_app;now left).
destruct(Rd r Ir)as(Lr&Wr&Wide&Live).
destruct(YcF u hu _ _ _ _ Live Lr Wide b0 len S)as(B1&B2&B3).
apply(Keep b0 len a B1 B2 B3);[|intros c w Sc|exact C].
+pose proof(proj2(proj1 Gr r Ir')key 64 b0 len KeyOwn S)as Ap;unfold YU in*;lia.
+refine(proj2 Gr q r Iq Ir' _ b0 len c w S Sc);rewrite Q40;intros E;apply N40;now rewrite E. }
assert(Grows:forall h',Yn fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold Yn in Pt,P';rewrite Pt in P';injection P' as<-;lia. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
split;[split;[exact(YhTC u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(YhRK u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YhRH u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanF FloorF(YhSU fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ StrongF)SepF P).
Qed.
Theorem YhTF input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix Y:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->reached YcB x(Yh guestFn_idx_start_account)u ->FLOOKUP(globals u)Ybt=Some(ValWord buf) ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YB7 u bs X ->YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->aligned 3 buf ->YbG u msg ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->YPq fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->YjC u bs tx buf arr ->(YQW u fin tx/\(YvV u bs ->YvV fin bs)) /\YjC fin bs tx buf arr/\(forall a,YA tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf Prot.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
destruct Rf as(InputF&SpanF&SepF&FloorF&_).
assert(Initial:YdW u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X u dir packet) /\ YOl u dir buf/\YsU u bs/\Y8(memory u)tx 40=Y8(memory u)tx 40/\YrB u u)by exact(conj Input(conj Span(conj Apart(conj eq_refl(YDA u u eq_refl))))).
destruct(YhSN input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable Ev Cut)as(Y' &_&_&_& (_&_&_&_&Origin)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ ToScan At)))as Cu.
pose proof(proj1 Input)as(hu&os&fs&ws&H&A&Lim&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&ND&_).
destruct(proj2 Input)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&ApartAI&BufAI&_).
assert(hc=hu)by(unfold Yn in Pc,H;rewrite H in Pc;now injection Pc);subst hc.
assert(Rd:forall r,List.In r(os++fs) ->Ybj u hu r)by(intros r Ir;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl Ir))))).
assert(Eo:old=os).
{ apply(Ytw u hu hu bs _ old os B Bl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(Ytw u hu hu tx _ fresh fs T Tl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct(Ybo u bs _ _ YaJ Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q(os++fs))by(apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(Q72:Yq q=Y8(memory u)bs 72).
{ destruct Slot72 as(_&G72);change(Yj u bs 72=Word(Yq q))in G72;change(Yq q=theWord(Yj u bs 72));rewrite G72;reflexivity. }
assert(PreOwn:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold Ybz;right;right;right;right;right;split;reflexivity).
assert(BufOwn:owns buf 64)by(left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(InAll:forall r,List.In r(os++fs) ->List.In r((os++fs)++ws))by(intros r Ir;apply List.in_or_app;now left).
assert(Above:forall r b len,List.In r(os++fs) ->YV r b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hu/\24<=len).
{ intros r b len Ir S;destruct(Rd r Ir)as(Lr&Wr&Wide' &Live).
destruct(YcF u hu _ _ _ _ Live Lr Wide' b len S)as(B1&B2&B3).
pose proof(proj2(proj1 Gr r(InAll r Ir))_ _ b len PreOwn S)as Ap;unfold YU in Ap;change(w2n(n2w 88:word 64))with 88 in Ap;lia. }
set(K:=scan_kept u bs tx(os++fs)).
assert(LoB:lo<=w2n bs)by exact L.
assert(KBd:forall h b len,Yn u h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b).
{ intros h b len Hh Kb;assert(h=hu)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in LoB;change(w2n YG)with 2701132496 in LoB.
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];[lia|lia|destruct(Above r b len Ir S);unfold lo;lia]. }
assert(KBf:forall b len,K b len ->YU b len buf 64).
{ intros b len[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];unfold YU;[lia|lia|].
pose proof(proj2(proj1 Gr r(InAll r Ir))buf 64 b len BufOwn S)as Ap;unfold YU in Ap;lia. }
assert(K72:forall h r,Yn u h ->Ybj u h r ->Yj u bs 72=Word(Yq r) ->Yau K r).
{ intros h r Hh R Gr72;assert(h=hu)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=q).
{ apply(Ya8 u hu hu r q R(Rd q Iq));rewrite Q72;change(Yq r=theWord(Yj u bs 72));rewrite Gr72;reflexivity. }
subst r;intros b len c w Kb Sc;destruct(Above q c w Iq Sc)as(Cq&_).
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&N72&_&S)]].
- unfold YU;lia.
- exact(proj2(proj1 Gr q(InAll q Iq))tx 72 c w TxOwn Sc).
- refine(proj2 Gr q r(InAll q Iq)(InAll r Ir)_ b len c w S Sc);rewrite Q72;intros E;apply N72;now rewrite E. }
assert(KAI:forall h r,Yn u h ->YaC u h r ->FLOOKUP(globals u)(Yaf false)=Some(ValWord(Yq r)) ->Yau(Yu5 K buf)r).
{ intros h r Hh R N;assert(h=hu)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=ai).
{ apply(Ya8 u hu hu r ai(YaQ u hu r R)(YaQ u hu ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;intros b len c w[Kb|Bf]Sc;[|exact(BufAI b len c w Bf Sc)].
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]].
- pose proof(ApartAI(n2w 88)(w2n bs+80-88)c w(or_introl(conj eq_refl eq_refl))Sc)as Ap;unfold YU in Ap|-*;change(w2n(n2w 88:word 64))with 88 in Ap;unfold lo in LoB;change(w2n YG)with 2701132496 in LoB;lia.
- exact(ApartAI tx 72 c w(or_intror(or_introl(conj eq_refl eq_refl)))Sc).
- exact(ApartAI b len c w(or_intror(or_intror(ex_intro _ r(conj Ir S))))Sc). }
pose proof(YhST input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
destruct(YhV(Yh guestFn_idx_start_account)u fin(w2n hu)rv Cu eq_refl eq_refl eq_refl(ex_intro _ hu(conj H(conj(N.le_refl _)Lim)))Ev)as(top&Pt&GrowT).
assert(Grows:forall h',Yn fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold Yn in P';rewrite Pt in P';injection P' as<-;exact(proj1 GrowT). }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
pose proof(w2n_lt fence).
split;[split;[exact(YhTC u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(YhRK u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YhRH u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanF FloorF(YhSU fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputF)SepF Prot).
Qed.
End Qc5F.
Module QWw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qae Qau QaP QbT QcA QG QQ QT QN QJ Qaf QY Qab QU QeJ Qdr Qav5 Qeg.
Open Scope N_scope.
Import QaQ QaT Qat QeJ QaL QdZ QZ QPY Qj2 QVK QazP Qauv QfA QbW Qag Qwj.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:=YZ s bs tx msg fence first owns/\YVA s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>YcI parts records zones packet bytes/\YBO s hp parts records zones msg).
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qau QeJ Qfq Qae QaL QaT Qa7 QU QY QQ QN QT Qaf QJ QZ QaP QbW QaQ Qiq Qdr Qat.
Import Base.
Import words alignment.
Import QZ QT QU Qiq QQ Qab QJ QaL QN Qae Qa7 QaQ QkZ QBq Qfi.
  Import Qc54 Qj2 Qk3 QVK.
  Theorem YhTG {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv(fence0:word 64)(len0:N):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->YdW u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0) -> (forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybj u h r/\Yj u tx 16=Word(Yq r)) ->YdW z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0).
Proof.
intros M Base Root Target Look Build At Run Low Inv Index.
pose proof(Yd6 u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns _ Inv)as InvT.
split;[exact(proj1(YeYj start en b u z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build At Run Low InvT Index))|].
destruct Inv as(Tables&Cat).
pose proof Tables as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
pose(Operand:=fun hp old fresh reg parts records zones Rows Group Sep=>YeYi u tx hp old fresh reg parts records zones Rows Group Sep Index).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build At)))as Code.
assert(Key:keeps_key(Yaf false)YeC6 cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
refine(YeYc u z bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>(YcI parts records zones packet bytes/\YBO u hp parts records zones msg) /\YcI parts records zones fence0 len0) (fun hp parts records zones=>(YcI parts records zones packet bytes/\YBO z hp parts records zones msg) /\YcI parts records zones fence0 len0)Cat Dom Byte(Yap _ _ vector_index_closed(cmd,u)Code Key _ _ Run)_).
intros hp parts records zones old fresh Dir Regions T G Sep((Packet&Heat) &Slab0).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeYZ start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (Operand _ _ _ _ _ _ _ T G Sep))as(top&more&rs&zs&Grow&Step&End&Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split;[split|exact(proj1(YeYb u z h top dir parts records zones more rs zs fence0 len0 Dir Slab0 Step End))]]]]].
+exact(proj1(YeYb u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End)).
+exact(YeYf u z h top dir parts records zones more rs zs msg Dir Step(proj1 Grow)Dom Byte Heat Keep).
Qed.
End QWw.
Module Qc5G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qae Qau QaP QbT QcA QG QQ QT QN QJ Qab QU QeJ Qdr Qav5 Qeg.
Open Scope N_scope.
Import QaQ QaT Qat QeJ QaL QdZ QZ QPY Qj2 QazP QfA Qwj.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:=YZ s bs tx msg fence first owns/\YVA s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>YcI parts records zones packet bytes/\YBO s hp parts records zones msg).
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qau QeJ Qfq Qae QaL QaT Qa7 QU QQ QN QT QJ QZ QaP QaQ Qiq Qdr Qat.
Import Base.
Import words alignment.
Import QZ QT QU Qiq QQ Qab QJ QaL QN Qae Qa7 QaQ QkZ QBq Qfi.
  Import Qc54 Qj2 Qk3.
Import QWw QazP QIg Qlr.
  Theorem YhTH {F}(start en b u z b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->YdW u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0) -> (forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybj u h r/\Yj u tx 16=Word(Yq r)) -> (forall b1 len,sources b1 len ->w2n fence0<=w2n b1/\w2n b1+len<=w2n fence0+len0) ->Ycd(sources)b0 u ->Ycd(sources)b0 z.
Proof.
intros M Base Root Target Look Build At Run Low Inv Index Inside Kb.
destruct Inv as(Tables&Cat).
pose proof Tables as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H2&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&CatBound&Regions& ((Packet&Heat) &Slab0) &IX).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeYZ start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (YeYi u tx h old fresh _ parts records zones T Group Sep Index))as(top&more&rs&zs&Grow&Step&End&Keep).
intros b1 len a S C;destruct(Inside b1 len S)as(Lo&Hi).
rewrite(Keep b1 len a(YemZ parts records zones fence0 len0 b1 len Slab0 Lo Hi)C);exact(Kb b1 len a S C).
Qed.
End Qc5G.
Module Qc5H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qae Qau QaP QbT QcA QG QQ QT QN QJ Qaf QY Qab QU Qdr Qav5 Qeg.
Open Scope N_scope.
Import Qat QaL QdZ QZ Qcy Q6l QPY QazP Qauv QfA QbW QazN Qag QaC.
Import Qfi SiteTracker.
Import QgI Qb7n QwL QDm QbZv QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfi Q6l QQ QG QY Qab QN QT Qp8 Qay Qeg.
Import QaL QaC QZ Qat QbS QU QbT QfA QcA Qaf SiteTracker QJ.
Import alignment.
Import QwL QPY QaL Qau Qae QgI Qan Qp8 Qay QbS.
Import Qa7 QDm QaC.
  Import QWw Qc5G.
Import QCe QZA Qcy Qauv QazP Qfi Qag.
  Theorem YhTI(start en b x b0:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop)(fence0:word 64)(len0:N)(sources:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in let lo:=N.max(w2n nib+64)(w2n YG)in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->reached Yba en Ybp b ->reached Ybp b YcB x ->sourceBase<=w2n msg ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->88<=w2n(YD bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(YD bs)<=w2n bo ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z -> (forall b1 len,sources b1 len ->w2n fence0<=w2n b1/\w2n b1+len<=w2n fence0+len0) ->YjT b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->YjT b0 z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X&Inc&Rg&Mk) &Su) &Ret&_) (((Y&_&Rz&_) &_) &_)Inside(SlabU&Ex&Kb&Kai).
destruct Rg as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybj u h r/\Yj u tx 16=Word(Yq r)).
{ intros key K;destruct(YeYU start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeYV x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
set(ext:=fun p k=>owns p k \/sources p k).
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct(YhTG start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first ext f vs cmd ls rt rv fence0 len0 M Base Root Target Look Build Here Run Low(conj Ex(proj2 SlabU))Key)as(Next&CatZ).
refine(conj(conj(proj1(proj1 Rz))CatZ) (conj Next(conj _ _))).
- exact(YhTH start en b u z b0 bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv fence0 len0 sources M Base Root Target Look Build Here Run Low SlabU Key Inside Kb).
- destruct SlabU as(Rt&Cat).
pose proof Rt as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H2&Dir&B&T&Group&StrongU&Sep&Name&Width&Start&Ready&Away&Scratch&Safe&Floor&CatBound&Regions& ((Packet&Heat) &Slab0) &IX).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeYZ start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (YeYi u tx h old fresh _ parts records zones T Group Sep Key))as(top&more&rs&zs&Grow&Step&End&Keep).
assert(Closed:keeps_key(Yaf false)YeC6 cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Here)))as Code.
intros hz q Hz ReadyQ Nq.
pose proof(eq_trans(Yap _ _ vector_index_closed(cmd,u)Code Closed _ _ Run)Name)as Nz.
rewrite Nz in Nq;injection Nq as AddrEq.
assert(E:q=index).
{ refine(YGU u z h hz index q(YaQ u h index Ready) (YaQ z hz q ReadyQ)ltac:(congruence)_).
intros a W;exact(Keep(Yq index)88 a(Safe _ _(or_introl(conj eq_refl eq_refl)))W). }
subst q;exact(Kai h index H Ready Name).
Qed.
End Qc5H.
Module Qc5I.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qay QZ.
Open Scope N_scope.
Import alignment.
Import Qau QbM Qbh Qa0 QeJ Qar Qfq Qae QaT Qa7 QQ QT QJ QZ QaP Qks Qeh Qbi QaQ Qiq Qdr Qbk QbA Qde Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qiq QQ Qab QJ Qar Qae.
Open Scope N_scope.
Import Qbi Qbh Qbk QbA Qde Qa0 Qa7 QaQ QpU QkZ QBq Qwj QVq Qoq.
Import QbpW Quu Qay.
  Import Qk3.
  Import Qbpj QZW.
Theorem YhTJ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len(fence0:word 64)(len0:N):mapped s ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0) -> (p=buf/\len=64 \/p=YD bs/\len=52/\w2n p+52<=w2n arr+128) ->w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->YeZ s bs arr ->YNa s t/\ YdW t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0) /\YeZ t bs arr.
Proof.
intros M(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &SlabE) &IX)Choice Before After Own G Dom Byte Write R0.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Stop:Yn t hp)by(unfold Yn;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[->_]]];lia).
assert(WordFrame:forall b n a,YU b n p len ->YA b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(YAc s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YU;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(YhR s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(YhR s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YA b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:YZ t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs&TxR&Pivot&Buf&Key).
assert(Protected:YcI parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> &_)];assumption).
assert(Dt:YcV t hp dir parts records zones).
{ destruct Protected as(Cover&Rows&Zones);pose proof Dir as(_&_&_&_&_&C).
eapply(Yp0 s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YCL s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,YaC s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->YaC t hp r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yf3 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:YaC t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> &E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Ydn s hp index b k Ready S);lia. }
assert(HeatT:YBO t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YeYe s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yl6 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaC t hp r).
{ intros r I;apply(Move r(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))).
exact(RowWords r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))). }
pose proof(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[exact(Yh1m s t hp hp index H Ready Name Stop Ix ltac:(now rewrite G))|].
split;[|exact RowsT].
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply Yls;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YA;assert(i+8<=72)by(cbn in Off;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- exact(conj(conj Packet HeatT)SlabE).
Qed.
End Qc5I.
Module Qc5J.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qg0 Qau Qa7 Qar Qae Qaa QcJ QbC Qa0 Qbh Qde QbA QaT Qbk QZ QQ QJ Qab QU QT Qo9.
Open Scope N_scope.
Import Qju QlK Q5K Qdr QbW QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaL QaC QHM QbS QIN QkZ QpU QeJ QeW QI0 QYd Qb4A.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qct Q57 Qfi Qb4B.
Import Q2C QbpW Quu Qay.
  Import Qc4z Qk3.
  Import Qbpj QZW.
Theorem YhTK {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop)(fence0:word 64)(len0:N):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YdW s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0) ->List.In spec tx_rows ->YemM s spec dst ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,owns b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YeZ s bs arr ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YNa s t/\ (exists hp row,Yn t hp/\Yq row=dst/\YaC t hp row) /\ YdW t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0) /\ (forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\YeZ t bs arr.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value R0 Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:Yzq s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ exact(proj2(Y0b s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yd6 s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init))). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YemN s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhR s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydc s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(YhH _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybo s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
assert(Rdy:YaC s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _(record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq front)(map Yq post)(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,YcJ key(Yav item)x ->exists b len,YnK extended peers b len/\YA b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yav item<=dimword 64)by congruence.
destruct(Yeoj s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YBZ s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YwV parts hp top)in*.
set(new:=YdN item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YBZ t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoE s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoE s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaC t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaC t top r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L&Wd&Wide&Live).
split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;refine(Keep b len a(or_intror(ex_intro _ r(conj _ Seg)))C).
unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact I. }
pose proof(rows_transfer_same_old s t hp top bs arr old Block BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[exact(Yh1m s t hp top index H IndexReady IndexName P Ix ltac:(rewrite(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto));exact IndexName))|].
split.
{ exists top,new;split;[exact P|split;[change(Yq item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact(conj Protected RowsT)].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YV8 t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y0P s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcI parts records zones b len ->YcI more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcI parts records zones packet(w2n stop-w2n packet) ->YcI more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet&Heat) &SlabE);split;[split;[now apply MovePacket|]|].
2:{ destruct SlabE as((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
apply(Yeok s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YA in*;lia].
Qed.
End Qc5J.
Module Qc5K.
Import Base.
Import words.
Import panSem.
Import Qau Qlr Qab QT QJ.
Open Scope N_scope.
Import Qlr.
  Lemma YhTL {F}(s t b0:state 64 F)(sources:word 64->N->Prop)(p:word 64)(len:N): (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) -> (forall b n,sources b n ->w2n p+len<=w2n b) ->Ycd(sources)b0 s ->Ycd(sources)b0 t.
Proof.
intros W Above Kb b n a S(Lo&Hi);pose proof(Above b n S)as Ab.
rewrite(W a ltac:(right;lia));exact(Kb b n a S(conj Lo Hi)).
Qed.
End Qc5K.
Module Qc5L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ Qab QT QJ Qp8 Qay Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC Qhl Qar Qau Qa0 QZ Qa7 QaT QU QbS QaP.
Import lemmas.
Import Qb7Q QbC QcJ Qct Qat.
Import alignment.
Import Qb7R Quu Qay.
  Import Qc51 Qc5I Qc5J.
Import QCe Qbpj Qc5K QaQ.
Lemma YhTM {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):YZ s bs tx msg fence first(fun b n=>owns b n \/X b n) ->YZ s bs tx msg fence first owns.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds).
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(or_introl O))]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|intros b k c l O P;exact(Ap b k c l(or_introl O)P)].
Qed.
Lemma YhTN {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p len fence0 len0(sources:word 64->N->Prop)(b0:state 64 F):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Carry:=fun u=>YjT b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in mapped s ->Carry s -> (p=buf/\len=64 \/p=YD bs/\len=52/\w2n p+52<=w2n arr+128) ->w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->YeZ s bs arr -> (forall b k,sources b k ->w2n p+len<=w2n b) ->Carry t/\YeZ t bs arr.
Proof.
intros owns Carry M(Sl&Ex&Kb&Kai)Choice Before After Own G Dom Byte Write Rows Above.
set(ext:=fun b k=>owns b k \/sources b k).
destruct(YhTJ s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first ext p len fence0 len0 M(conj Ex(proj2 Sl))Choice Before After(or_introl Own)G Dom Byte Write Rows)as(O& (Et&Cat) &Rt).
refine(conj(conj(conj(YhTM t bs tx msg fence first owns _ Et)Cat) (conj Et(conj _(Yh1l _ _ _ _ O Kai))))Rt).
refine(YhTL s t b0 sources p len Write Above Kb).
Qed.
Theorem YhTO {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 F):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Carry:=fun u=>YjT b0 u bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence first fence0 len0 sources in mapped s ->Carry s ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,regular b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YeZ s bs arr ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Carry t/\YeZ t bs arr.
Proof.
intros regular owns Carry M(Sl&Ex&Kb&Kai)Tin Supported Slot Fit Q D K V R0 Run.
set(ext:=fun b k=>owns b k \/sources b k).
assert(Q2:forall x,YcJ key(record_key_size spec)x ->exists b len,ext b len/\YA b len x).
{ intros a W;destruct(Q a W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl(or_introl R)))C). }
destruct(YhTK s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret ext fence0 len0(fun _ _ H=>or_introl H)M(conj Ex(proj2 Sl))Tin(or_introl Supported)Slot Fit Q2 D K V R0 Run)as(O&_& (Et&Cat) &Words&Rt).
refine(conj(conj(conj(YhTM t bs tx msg fence first owns _ Et)Cat) (conj Et(conj _(Yh1l _ _ _ _ O Kai))))Rt).
intros b l a S W;rewrite(Words b l a(or_intror S)W);exact(Kb b l a S W).
Qed.
End Qc5L.
Module Qc5M.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qaa QbC Qa0 Qde QaT Qbk QZ QQ QG QJ QY Qab Qac QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaL QaC QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4D QI0 Qab QaT QU Qb7p QjH QcQ.
Import SourceSemantics Parameters.
Import Qb7q QUN Qb7 QcR Qan Qah Qai QaW QbL9 QKI QboQ Qav7 Q8E Qew QfA.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import QgI Qb6Y Qb7l QboR QAg QboS QaT Qa0 Qc4P QbC Qat Qaa QW2 Qc4R Qk3 Qb7n Qb82 QMw Qb8H QPb QCB Qb87 Qb8C QQf QBz Qbv QbLH Qc4S Qc4T Qc4D Qc55.
Import ProtectedGlobal QCe Qc5L Quu Qay Qc56.
Theorem YhTP input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix fence0 len0 sources(b0:state 64 HostMemory.HostMemory):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u Y=>YdW u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms Y u dir packet) /\ YOl u dir buf/\YsU u bs/\Y8(memory u)tx 40=Y8(memory en)tx 40/\YrB en u in let Carry:=fun u=>YjT b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->reached YcB x index_body en ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YB7 en bs X ->Reg en X ->aligned 3 buf ->YbG en msg ->YeZ en bs arr ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf -> (forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry en ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Carry t.
Proof.
intros owns Reg Carry D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable R0 K88 KBo BoArr ArrBuf Above Cen Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X/\(YjX en bs tx msg owns X ->YjX a bs tx msg owns X) /\YB7 a bs X/\YbG a msg).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YJM u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Yeyl u v dir buf E Span)(conj(YMP u v bs E S)(conj(eq_trans(f_equal(fun z=>Y8(memory z)tx 40)E)W)(YFG en u v OrU(YDA u v E))))). }
assert(Fr:forall a b,Yl b=Yl a ->Pre a ->Pre b).
{ intros a b E(T&Cx&Mk&A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YT9 a b bs tx msg owns X E(Cx Ce))(conj(Yey0 a b bs X E Mk)(YnJ a b msg E A)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(Move:forall a b,Yl b=Yl a ->Carry a ->Carry b).
{ intros a b E;exact(Yh1p a b b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources E). }
set(Full:=fun u=>Pre u/\YeZ u bs arr/\Carry u).
assert(Transfer:forall a b,Yl b=Yl a ->Full a ->Full b).
{ intros a b E(T&R&C);exact(conj(Fr a b E T)(conj(YqI a b bs _ E R)(Move a b E C))). }
apply(Move(Yl t)t(eq_sym(Id t))).
refine(YhSK false en buf Full Carry _ Me _ _ t ret KB(Transfer en _(Id en)(conj(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))) (conj R0 Cen)))Run).
- intros a(_&_&Ca);exact Ca.
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(YMe a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
split;[exact Loc|apply(Transfer b _(Id b))].
destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa) &RowsA&CarryA).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Own:owns buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals b=globals a).
{ apply fmap_ext;intro g;refine(ProtectedGlobal.globals_check_sound g _(YvL g 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(YhTN a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first buf 64 fence0 len0 sources b0 Ma CarryA(or_introl(conj eq_refl eq_refl))Low Hi Own G Dom Byte Words RowsA Above)as(CarryB&RowsB).
split;[|exact(conj RowsB CarryB)].
destruct(YhSM a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhSL a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:YsU b bs).
{ apply(Yeyy a b bs Origin);[|exact(Yeyz b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 Rq S0 W CW;exact(Adv W CW h r P0 Rq S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFG en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yexz a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YeyP a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(YgzG start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib))by(rewrite(Yks input ctxt s0 k out a _ D Root OA),<-(Yks input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached index_body en(Yrd false)a)in Reach;pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Move b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa) &RowsA&CarryA).
exact(Yh1q input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix fence0 len0 sources b0 D Root OA Na L F I U P(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Arg Slot Row Key Low Hi Align Sa RowsA K88 KBo BoArr ArrBuf Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))Ra SpanA SepA Above CarryA Ev ltac:(lia)).
Qed.
End Qc5M.
Module Qc5N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab Qac QT QJ Qp8 Qay Qeg Qa9.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC Qhl Qar Qau Qa0 QZ Qa7 QaT QbS QbA QaP.
Import lemmas.
Import Qb7Q QauW QhH QbC QcJ Qct Qat Qez.
Import alignment.
Import Qb7R QKT Quu Qay.
  Import Qc51.
Import QCe Qc5L.
Theorem YhTQ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 F):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in let key:=YD bs in let Carry:=fun u=>YjT b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in(forall b k,sources b k ->w2n key+52<=w2n b) ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yal bs tx ->w2n key+52<=w2n arr+128 ->Carry s ->YeZ s bs arr ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Carry t/\YeZ t bs arr.
Proof.
intros base owns key Carry Above M Sk(Before&After)Early Inv R0 Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,mapped u ->Carry u ->YeZ u bs arr ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->Carry v).
{ intros u v Mu T Ru Mem G D B;refine(proj1(YhTN u v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key 52 fence0 len0 sources b0 Mu T(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B _ Ru Above));intros a _;now rewrite Mem. }
destruct(YeB1 s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Same&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- split;[exact(Frame s t M Inv R0(f_equal fst Same)(f_equal snd Same)Dom Byte)|].
exact(Yevp s t bs _ Dom Byte(fun a=>f_equal(fun mm=>mm a)(f_equal fst Same))R0).
- destruct(YhTN s u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key 52 fence0 len0 sources b0 M Inv(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write R0 Above)as(Iu&Ru).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(YlX u mid 40 "k" tx(Yq q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(Yh1p u en b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yq q)).
{ change(Yj(Yl en)tx 40=Word(Yq q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,YcJ key(record_key_size spec)a ->exists b len,YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx b len/\YA b len a).
{ intros a(j&J& ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold YA;rewrite(Yov key 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
destruct(YhTO en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec(Yq q)key(n2w 1)r fence0 len0 sources b0 Me Ie Member ltac:(cbn;tauto)Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia)Query Tab Key Val(YqI u en bs _ Entry Ru)Ev)as(Done&Rfin).
pose proof(Yh1p fin mid b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain&_&_&_&_&_&Code&_);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
split;[exact(Frame mid t Mid End(YqI fin mid bs _ Exit Rfin)(f_equal fst Final)(f_equal snd Final)Dom Byte)|].
exact(Yevp mid t bs _ Dom Byte(fun a=>f_equal(fun mm=>mm a)(f_equal fst Final))(YqI fin mid bs _ Exit Rfin)).
Qed.
End Qc5N.
Module Qc5O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qbk QeJ QZ QkU QU Qaa QgN QQ Qbh QdZ QJ Qcv Qfi QaL QN Qar Qau QG QaT QcA QbT Qae QbA Qfj QazP QPY QWw.
Open Scope N_scope.
Import list.
Lemma YhTR {F}(s t:state 64 F)bs hp top os rest owns(cover:word 64->N->Prop):Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->be t=be s ->List.Forall2(YaU s bs)(block_rows++[YaJ])os ->Ydc s hp owns(os++rest) ->cover bs 80 ->(forall r,List.In r os ->forall b len,YV r b len ->cover b len) -> (forall b len x,cover b len ->YA b len x ->memory t x=memory s x) ->YcM s bs ->YcM t bs.
Proof.
intros H Top Grow Limit Dom Byte Block Group Base Rows Keep R.
destruct R as(h&item&P0& (D&Cell) &R&W).
unfold Yn in H,P0;rewrite H in P0;injection P0 as<-.
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ _ _ Block In)as(pre&q&post&ListEq&Sq&_).
assert(Member:List.In q os)by(rewrite ListEq;apply in_elt).
assert(I:List.In q(os++rest))by(apply in_or_app;auto).
destruct(proj1 Group q I)as(Ready&Apart).
assert(E:item=q).
{ apply(Ya8 s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaJ record_offset]in Q;congruence. }
subst item.
exists top,q;split;[exact Top|split;[split;[now rewrite Dom|]|split;[|exact W]]].
- unfold Yj in*;rewrite(Keep bs 80 _ Base);[exact Cell|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- apply(Yrr t hp top q Grow);apply(YeM s t hp q R Dom Byte).
intros b len x Seg;exact(Keep b len x(Rows q Member b len Seg)).
Qed.
Theorem YhTS {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns -> (forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybj u h r/\Yj u tx 16=Word(Yq r)) ->YcM u bs ->YcM z bs.
Proof.
intros M Base Root Target Look Build At Run Low Inv Index.
destruct Inv as(Tables&Cat).
pose proof Tables as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H2&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&CatBound&Regions& (Packet&Heat) &IX).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeYZ start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (YeYi u tx h old fresh _ parts records zones T Group Sep Index))as(top&more&rs&zs&Grow&Step&End&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YhTR u z bs h top old fresh _(YcI parts records zones)H(proj1 End) (proj1 Grow)ltac:(lia)Dom Byte B Group(proj1 Regions)_ Keep).
intros r I;apply Sep;apply in_or_app;auto.
Qed.
End Qc5O.
Module Qc5P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QhH Qat QauW QZ QT QbS QgN QQ Qa9 Qac Qaj Q9f Qfi QaQ Qar Qay QaT Qae Q3u Qfj Qc5O.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import lemmas.
Import alignment.
  Lemma YhTT {F}(s t:state 64 F)bs:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YcM s bs ->YcM t bs.
Proof.
intros Same Dom Byte(hp&r&H& (D&Cell) &R&W).
assert(M:memory t=memory s)by exact(f_equal fst Same).
assert(G:globals t=globals s)by exact(f_equal snd Same).
exists hp,r;split;[unfold Yn;now rewrite G|].
split;[split;[now rewrite Dom|unfold Yj;now rewrite M]|].
split;[apply(YeM s t hp r R Dom Byte);intros;now rewrite M|exact W].
Qed.
Theorem YhTU {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in let key:=YD bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yal bs tx ->w2n key+52<=w2n arr+128 ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YcM s bs ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YcM t bs.
Proof.
intros base owns key M Sk(Before&After)Early Inv R0 Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
destruct(YeB1 s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Same&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- exact(YhTT s t bs Same Dom Byte R0).
- pose proof(YeYl s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write)as Iu.
apply(YhTT mid t bs Final Dom Byte).
refine(Y8T u mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Build_record_table 40 52 56 8) "k" key(Yqa u _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Iu))_ ltac:(cbn;tauto) (path_mapped _ _ _ _ M At)K Mark).
destruct(proj1 Inv)as(h&os&fs&ws&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
refine(YhTR s u bs h h os(fs++ws)owns(fun c len=>w2n c+len<=w2n key \/w2n key+64<=w2n c)H _(N.le_refl _)ltac:(lia)D B Block _(or_introl Before)_ _ R0).
+unfold Yn;now rewrite G.
+now rewrite app_assoc.
+intros r Ir c len Seg;apply or_comm;exact(proj2(proj1 Gr r ltac:(apply in_or_app;left;apply in_or_app;auto))key 64 c len Own Seg).
+intros c len y Sep C;unfold YA in C;apply Write;lia.
Qed.
End Qc5P.
Module Qc5Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qbk QYd Qat QZ QT QU Qqa QbS Qaa QgN QI0 Qb3M QQ Qab Qcv Q4N Qfi QaL QaQ Qar Qau Qg0 QaT Qae QbA Qa0.
Open Scope N_scope.
Import alignment.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Lemma YhTV {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop):owns bs 80 ->mapped s ->YZ s bs tx msg fence first owns ->Yj s bs 72=Word dst ->YemG s tx YaJ owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YcM s bs ->YcM t bs.
Proof.
intros BsO M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)D Operand ArgD Key Val Run(h&q&H& (DomQ&Slot) &Rq&Width).
assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybo s bs _ _ YaJ Block Bin)as(pre&target&post&Old& ((_&Dptr) &Dw&_)).
change(Yj s bs 72=Word(Yq target))in Dptr;rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya8 s hp hp q target(proj1 Rq)Rt);congruence);subst q.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\Ybj s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(YemH s hp tx YaJ owns key owns(pre++tail)target fresh Operand Dw(fun _ _ H=>H)Tx FreshPeer)as(Fit&Q).
destruct(Yem0 s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
exists top,(YdN target arrays);split;[exact P|split;[split|exact(conj Ready Width)]].
- now rewrite Dom.
- unfold Yj in*;rewrite(W bs 80 _ BsO);[exact Slot|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem YhTW {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yiz s aw addr ->YcM s bs ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YcM t bs.
Proof.
intros owns M Inv Addr Aw Indexed Index Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ _ YaJ Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YpK s t bs(Yq q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YrX s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaJ)=Word(Yq q))by(change(Yj(Yl en)bs 72=Word(Yq q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(I:Yiz en aw addr)by(change(Yiz(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
apply(YnZ fin t bs Exit).
refine(YhTV en fin bs tx msg fence first _ addr(n2w 1)rv owns _ Me(proj1 Ie)D _ T K V Body(YnZ s en bs Entry Index)).
- left;left;left;left;auto.
- right;exists spec,aw;auto.
Qed.
End Qc5Q.
Module Qc5R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QcQ Qb7 Qc5Q Qat QZ QT QU Qaw QbS Qan Qah QgN QI0 QQ QcR QUN Qac Qai QbC QjH Qaf QJ QaW Qab Qb7p Q4N Qfi Qcr QY Qbi QN Qar Qau QG Qc5O Qg5 Qhu.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem YhTX input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YcM en bs ->YcM last bs.
Proof.
intros owns D start At Nib lo L U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&Bg&Tg&Br&Tr&Warm&Gr&ND&Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YkD en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybz;right;right;right;right;right;auto. }
assert(SegLo:forall m,List.In m((os++fs)++ws) ->forall c kl,YV m c kl ->w2n bs+80<=w2n c/\w2n c+kl<=w2n hp).
{ intros m Im c kl Seg.
destruct(proj1 Gr m Im)as((V&Wd&Wide&Live) &Apart).
destruct(YcF en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb&Min&End).
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold YU in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
lia. }
destruct(YhV after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
refine(YhTR en last bs hp next os(fs++ws)owns(fun p len=>lo<=w2n p/\w2n p+len<=w2n hp)Hp H(proj1 Span)ltac:(lia)Dom Byte Br _ _ _ _).
- now rewrite app_assoc.
- split;lia.
- intros r I0 b len Seg.
destruct(SegLo r ltac:(apply in_or_app;left;apply in_or_app;left;exact I0)b len Seg);split;lia.
- intros b len x[Lb Hb] [Lx Hx];apply Old;lia.
Qed.
Theorem YhTY input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yiz s aw addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcM s bs ->YcM t bs.
Proof.
intros owns D start Root At Nib lo L U P Init Arg Slot Row Run Cut R0.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(Yqj block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- exact(YnZ s t bs Eq R0).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(YrX s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:Yiz en aw addr)by(change(Yiz(Yl en)aw addr);rewrite Entry;exact Row).
pose proof(YhTW en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE(YnZ s en bs Entry R0)Exec)as RowsF.
destruct(Yey9 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf&_).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(Yks input ctxt s0 k out before _ D Root To),<-(Yks input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(YrX fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
apply(YnZ last t bs Exit).
exact(YhTX input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L U P Tb RunW ltac:(lia)(YnZ fin before bs Next RowsF)).
Qed.
End Qc5R.
Module Qc5S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qb7 Qzv QeV Qc5R Qat Qmv QZ QT QU Qaw QbS Qan Qaa QcJ Qah QgN QI0 QbL9 QQ QKI QcR Qai QbC Qaf QJ Qab Q4N Qfi QY Qbi QN Qar Qau QG Qae Qauc Qc5O.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Local Abbreviation allocation:=(YhT false).
Theorem YhTZ {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->Tables s ->YcM s bs ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->YcM t bs.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Index Run.
destruct Init as(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
set(pinned:=YNZ bs tx(old++fresh)).
assert(Range:forall b k,Yu5 pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[(-> & ->)|[(-> & ->)|(r&I&S)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L&W&Wide&Live);exact(YcF s hp _ _ _ _ Live L Wide b k S).
- unfold sourceBase in Low;lia. }
assert(Away:Yau(Yu5 pinned buf)index).
{ intros b k q m[P|P]Seg;[exact(Apart b k q m P Seg)|exact(Scratch b k q m P Seg)]. }
destruct(YeBC initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Ptr&A&Span&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(OwnBuf:YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,YV r b k ->YA b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a(or_intror(or_intror(ex_intro _ r(conj I Seg))))Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold YA in Cell;[right|left];lia. }
assert(Fb:forall a,YA bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a(or_introl(conj eq_refl eq_refl)));unfold YA in*;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
refine(YhTR s t bs hp top old fresh _(fun b len=>forall a,YA b len a ->memory t a=memory s a)H Ptr(proj1 Span)ltac:(lia)Dom Byte Bl G Fb _(fun b len x K=>K x)Index).
intros r I b k Seg x;exact(RowWords r(in_or_app _ _ _(or_introl I))b k x Seg).
Qed.
Theorem YhTa input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yrd false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yiz s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YcM s bs ->evaluate(Yrd false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcM t bs.
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align R0 Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YJ _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrX u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye4p false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:Yiz g aw addr)by(change(Yiz(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaF=Some(ValWord nib));now rewrite En).
pose proof(Yfoj input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as Ready.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(YhTY input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia)(YnZ s g bs En R0))as Rm.
apply(YnZ z t bs Exit).
exact(YhTZ start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Frame m a After Ready)(YnZ m a bs After Rm)Alloc).
Qed.
End Qc5S.
Module Qc5T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qav7 QboQ QaC Qb7 Q8E Qew Qc5S Qat QfA QZ QT QU QbS Qan Qaa Qah QgN Qb7k QgI Qb7l Qb6Y QboR QQ QKI QcR QUN Qac Qai QbC ProtectedGlobal QJ QaW Qab Q4N Qfi QY QaL Qar QG Qae Qc5O.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Theorem YhTb input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->reached YcB x index_body en ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Tables en ->aligned 3 buf ->YbG en msg ->YcM en bs ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcM t bs.
Proof.
intros owns Tables D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Init Align Stable R0 Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx.
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrX u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
set(Inv:=fun u=>Tables u/\YbG u msg/\YcM u bs).
assert(Transfer:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(Tu&Su&Ru);exact(conj(Frame u v E Tu)(conj(YnJ u v msg E Su)(YnZ u v bs E Ru))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
refine(proj2(proj2(Transfer(Yl t)t(eq_sym(Id t))_))).
refine(YeCV en buf Inv Me _ _ t ret KB(Transfer en _(Id en)(conj Init(conj Stable R0)))Run).
- intros p a b Piece Reach Key Ev Ta.
pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YMe a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Transfer b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(Ta' &Sa&Ra).
destruct(Yexy a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Ev)as(Tb&Fd&Words).
split;[exact Tb|split;[exact(Yexz a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Sa Ev)|]].
destruct(proj1 Ta')as(h&os&fs&ws&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
assert(Own:owns buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals b=globals a).
{ apply fmap_ext;intro k';refine(ProtectedGlobal.globals_check_sound k' _(YvL k' 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
refine(YhTR a b bs h h os(fs++ws)owns(fun c len=>w2n c+len<=w2n buf \/w2n buf+64<=w2n c)H _(N.le_refl _)ltac:(lia)Dom Byte Block _(or_introl Low)_ _ Ra).
+unfold Yn;now rewrite G.
+now rewrite app_assoc.
+intros r Ir c len Seg;apply or_comm;exact(proj2(proj1 Gr r ltac:(apply in_or_app;left;apply in_or_app;auto))buf 64 c len Own Seg).
+intros c len y Sep C;unfold YA in C;apply Words;lia.
- intros a b v Reach Key Ta Ev.
destruct(YgzG start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1 Init)KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib)).
{ rewrite(Yks input ctxt s0 k out a _ D Root OA), <-(Yks input ctxt s0 k out en _ D Root Out);exact Nib. }
change(reached index_body en(Yrd false)a)in Reach.
pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Transfer b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(Ta' &Sa&Ra).
destruct(YgzH input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Sa Ev ltac:(lia))as(Tb&Sb).
exact(conj Tb(conj Sb(YhTa input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Ra Ev ltac:(lia)))).
Qed.
End Qc5T.
Module Qc5U.
Import Qc5E Qno QwL QW2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6l QaQ QQ QG QY Qab Qac QT QJ Qp8 Qb7 Qay Qeg Qa9 Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4C Qb7R QaC Qat QbS QbT QfA QcA QfD SiteTracker QJ.
Import alignment.
Import Qc4D QAg QgI Qb6Y QboP QUh QauL Qew QcR Qan Qai.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4E Qc4F.
Import panLang.
Import Qc4G QfC QAg QaT.
Local Abbreviation YHu:=(While outer_guard YcB).
Import QCx QL7 Qau Qar.
Import Qc4Y Qc4Z QzN QDm QwL Qb6Y QaQ Qk3.
  Import Qc57 QJv Qc5F Quu Qay.
Import QwX QboM QCe Qc5H Qc5M Qc5N QBz Qp8.
  Import Qc3g QgN Qc5P Qc5T Qc5O QazN Q6l.
  Theorem YhTc input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (slab:word 64)(len0:N)(sources:word 64->N->Prop):let WarmAt:=fun u:state 64 HostMemory.HostMemory=>slab=fence ->w2n msg+176<=w2n fence+len0 ->YbD u msg in let Carry:=fun u=>YjT b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Ygt pl bo a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->YjC b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor -> (forall p k,sources p k ->w2n slab<=w2n p/\ w2n p+k<=w2n slab+len0) -> (forall p k,sources p k ->w2n buf+64<=w2n p) ->WarmAt b ->Carry b ->evaluate(Ybp,b)=(None,final) ->exists mid,reached Ybp b YbH mid/\(Inv mid/\(YcM b bs ->YcM mid bs) /\WarmAt mid/\Carry mid/\Yj4 b mid tx/\(YvV b bs ->YvV mid bs) /\Yoo b bs bo arr tx buf lo mid/\(forall a,YA tx 72 a ->memory mid a=memory b a)) /\ (Yqh mid ->Yl final=Yl mid) /\exists last ret,evaluate(YbH,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last.
Proof.
intros WarmAt Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above Warm Seed Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(BsLow:88<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;lia).
destruct Ord as(OrdA&OrdB);pose proof(conj OrdA OrdB:Yal bs tx)as Ord.
assert(K88:88<=w2n(YD bs))by lia.
assert(LoBo:lo<=w2n bo)by lia.
assert(BoArr128:w2n bo<=w2n arr+128)by lia.
assert(KBo24:w2n(YD bs)+24<=w2n bo)by lia.
assert(KeyBo:w2n(YD bs)<=w2n bo)by lia.
assert(Move:forall u v,Yl v=Yl u ->Carry u ->Carry v).
{ intros u v E;exact(Yh1p u v b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources E). }
assert(KeyAbove:forall p k,sources p k ->w2n(YD bs)+52<=w2n p).
{ intros p l S;specialize(Above p l S);lia. }
refine(YhSS input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed(fun u=>(YcM b bs ->YcM u bs) /\WarmAt u/\Carry u/\Yj4 b u tx/\(YvV b bs ->YvV u bs) /\Yoo b bs bo arr tx buf lo u/\(forall a,YA tx 72 a ->memory u a=memory b a))D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut _ _ _ _(conj(fun I=>I)(conj Warm(conj Seed(conj(YTi b tx)(conj(fun H=>H)(conj(conj Cb(conj Rb(conj(fun _ _ _ _=>eq_refl)(fun _ _=>eq_refl))))(fun _ _=>eq_refl)))))))Run).
- intros u v E(Link&Mu0&Src&Snap&Emp& (C1&C2&C3&C4) &C5);split;[intro R;exact(YnZ u v bs E(Link R))|];split;[intros Eq Fit;change(YbD(Yl v)msg);rewrite E;exact(Mu0 Eq Fit)|];split;[exact(Move u v E Src)|];split;[exact(YEv b u v tx E Snap)|];split;[intros EB;exact(YhRI u v bs E(Emp EB))|];split;[split;[exact(YNM u v bs tx buf arr E C1)|split;[exact(YqI u v bs _ E C2)|split]]|].
+intros y G Ly Ky;rewrite<-(C3 y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(C4 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
+intros a Ca;rewrite<-(C5 a Ca);exact(f_equal(fun z=>memory z a)E).
- intros x Xr Cap Tx Kx Nx u z f vs cmd ls rt rv Tg Lk At Ex Iu Iz(Link&Mu0&Src&Snap&Emp& (Cu&C2&C3&C4) &C5).
pose proof Iu as IuK;pose proof Iz as IzK.
destruct Iu as(((X&_&Ru&_) &_) &Ret&_);destruct Iz as(((Y&_&Rz&_) &_) &_).
destruct Tx as(X0&_&R0&_).
pose proof(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(Yd6 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
split.
{ intro Rb0.
refine(YhTS start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Lk Build(reached_trans _ _ _ _ _ _ Xr At)Ex Msg(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))_(Link Rb0)).
intros key K;destruct(YeYU start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr)))Tg At K Cap Rx)as(h&r&Ptr&Row&Field&W&Read).
destruct(YeYV x u bs tx msg fence first owns(proj1(proj1 Ru))Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto.
}
split;[intros Eq Fit;specialize(Mu0 Eq Fit);subst slab;exact(YhT9 start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv X Y M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Ru Rz Rx Cap Ret Before Hi stop len0 sources b Fit Src Mu0)|].
pose proof(YhTD start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv X Y M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Ru Rz Rx Cap Ret Before Hi Cu)as((Outer&Em) &P1&T1).
destruct(YhT5 start en b x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK C2)as(Rz2&Wz&Bz).
split;[exact(YhTI start en b x b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed slab len0 sources M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK Inside Src)|].
split;[exact(YJr b u z _ _ tx Snap Ex Outer)|].
split;[intros EB;exact(Em(Emp EB))|].
split;[split;[exact P1|split;[exact Rz2|split;[intros y G Ly Ky;rewrite(Wz y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bz off FitOff);exact(C4 off FitOff)]]]|intros a Ca;rewrite(T1 a Ca);exact(C5 a Ca)].
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ct Ip If(Link&Mu0&Src&Snap&Emp& (Cp&C2&C3&C4) &C5).
pose proof Ip as IpK;pose proof If as IfK;pose proof Tx as TxK.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr))as ToScan.
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YhS3 start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybt=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))Ybt=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaF=Some(ValWord nib));now rewrite Fr).
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(Yez5(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
destruct(YxT(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as(_&Xb&Xp&IndexCov&_).
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(Yez5(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
destruct Tx as(X0&_&R0&_).
pose proof(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(Yd6 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
pose proof(YNM(Yl caller)u bs tx buf arr eq_refl Cp)as Cu.
split.
{ intro Rb0.
apply(YnZ fin _ bs(Id fin)).
exact(YhTb input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))Align(YnJ(Yl caller)u msg eq_refl Sc) (YnZ(Yl caller)u bs eq_refl(Link Rb0))Ev Ct).
}
destruct TxK as(X1&_&R1&_).
destruct(YhT6 input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed D Root ToScan Kx Nx L F I Before Hi U P Cap(Yd6 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R1))Align K88 KBo24 BoArr128 ArrBuf BoArr88 LoBo caller ls fin rv At Ev Ct IpK IfK C2)as(Rf2&Wf&Bf).
split;[intros Eq Fit;specialize(Mu0 Eq Fit);change(YbD fin msg);exact(YhTB input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov Ru Align(YnJ(Yl caller)u msg eq_refl Sc)Ev Ct Rf Mu0)|].
split.
{ apply(Move fin _(Id fin)).
destruct Ru as(RegU&SpanU&SepU&_).
exact(YhTP input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)slab len0 sources b D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov(conj RegU(conj SpanU(conj SepU(conj eq_refl(YDA u u eq_refl)))))Align(YnJ(Yl caller)u msg eq_refl Sc)(YqI(Yl caller)u bs _ eq_refl C2)K88 KBo24 BoArr128 ArrBuf Above(Move(Yl caller)u eq_refl Src)Ev Ct). }
enough(PT:(YQW u fin tx/\(YvV u bs ->YvV fin bs)) /\YjC(Yl fin)bs tx buf arr/\(forall a,YA tx 72 a ->memory fin a=memory(Yl caller)a)).
{ destruct PT as((Outer&Em) &PT1&PT2);split.
{ apply(YEv b fin _ tx(Id fin)).
exact(YJr b u fin _ _ tx(YEv b(Yl caller)u tx eq_refl Snap)Ev Outer). }
split;[intros EB;exact(YhRI fin _ bs(Id fin)(Em(YhRI _ u bs eq_refl(Emp EB))))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
refine((fun Q=>conj(proj1 Q)(conj(YNM fin(Yl fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q)))) (YhTF input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov Ru Align(YnJ(Yl caller)u msg eq_refl Sc)Ev Ct Rf Cu)).
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ip If(Link&Mu0&Src&Snap&Emp& (Cp&C2&C3&C4) &C5).
pose proof Ip as IpK;pose proof If as IfK.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr))as ToScanC.
destruct(YhT4 input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed D Root ToScanC Ord Low BoArr88 ArrBuf BO caller ls fin rv At Ev IpK IfK C2)as(Rf2&Wf&Bf).
split.
{ intro Rb0.
pose proof(reached_trans _ _ _ _ _ _ ToScanC At)as To.
destruct Ip as(((X&_&T&_) &_) &_).
pose proof(Yez5(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))as Tu.
destruct(YoU input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
apply(YnZ fin _ bs(Id fin)).
exact(YhTU u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(YnZ(Yl caller)u bs eq_refl(Link Rb0))Ev).
}
split.
{ intros Eq Fit;specialize(Mu0 Eq Fit);change(YbD fin msg).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build(reached_trans _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(Yez5(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(YxT(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(Yez5(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
exact(YhTA input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Mu0). }
split.
{ pose proof(reached_trans _ _ _ _ _ _ ToScanC At)as To.
destruct(YoU input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(Move(Yl caller)u eq_refl Src)as Su.
pose proof(proj1(proj1 Su))as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
exact(Move fin _(Id fin)(proj1(YhTQ u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv slab len0 sources b KeyAbove Mu Sk Ord Low Su(YqI(Yl caller)u bs _ eq_refl C2)Ev))). }
enough(PT:(YQW u fin tx/\(YvV u bs ->YvV fin bs)) /\YjC(Yl fin)bs tx buf arr/\(forall a,YA tx 72 a ->memory fin a=memory(Yl caller)a)).
{ destruct PT as((Outer&Em) &PT1&PT2);split.
{ apply(YEv b fin _ tx(Id fin)).
exact(YJr b u fin _ _ tx(YEv b(Yl caller)u tx eq_refl Snap)Ev Outer). }
split;[intros EB;exact(YhRI fin _ bs(Id fin)(Em(YhRI _ u bs eq_refl(Emp EB))))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build(reached_trans _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(Yez5(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(YxT(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(Yez5(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
pose proof(YNM(Yl caller)u bs tx buf arr eq_refl Cp)as Cu.
refine((fun Q=>conj(proj1 Q)(conj(YNM fin(Yl fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q)))) (YhTE input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Cu)).
Qed.
Theorem YhTd input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (len0:N)(sources:word 64->N->Prop):let Carry:=fun u=>YjT b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Ygt pl bo a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->YjC b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor -> (forall p k,sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) ->YbD b msg ->w2n msg+176<=w2n fence+len0 ->Carry b ->evaluate(Ybp,b)=(None,final) ->exists mid,reached Ybp b YbH mid/\(Inv mid/\(YcM b bs ->YcM mid bs) /\YbD mid msg/\Carry mid/\Yj4 b mid tx/\(YvV b bs ->YvV mid bs) /\Yoo b bs bo arr tx buf lo mid/\(forall a,YA tx 72 a ->memory mid a=memory b a)) /\ (Yqh mid ->Yl final=Yl mid) /\exists last ret,evaluate(YbH,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last.
Proof.
intros Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Warm Fit Seed Run.
assert(Above:forall p k,sources p k ->w2n buf+64<=w2n p).
{ pose proof(proj1(proj1 Seed))as(h&os&fs&ws&_&_&_&_&HT&_).
intros p l S;destruct(Inside p l S);lia. }
destruct(YhTc input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed fence len0 sources D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above(fun _ _=>Warm)Seed Run)as(mid&Site& (At&Link&Order&Rest) &End).
exists mid;exact(conj Site(conj(conj At(conj Link(conj(Order eq_refl Fit)Rest)))End)).
Qed.
End Qc5U.
Module Qc5V.
Import QtL Qc4p.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qbh Qa0 Qar Qfq QaL QaT Qa7 QN QT QJ QaP QaQ Qiq Qdr Qbk Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qey Qab QJ QaL QN Qar.
Open Scope N_scope.
Import Qbh Qbk Qa0 Qa7 QaQ Qa8 Qyj Qag Qlr QMw Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import QMw ProtectedGlobal Qb6b.
Import panLang.
Import QaP Qb6c QEo Qc4k QfA Qat QMw Qc4l Qc4q Qc4w Qbow.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qtr Qc4x QaQ.
  Import Qc58 Qc5A Qc5C Qc5B Qlr Qbov QzN Qbou Qbos.
Import QwS Qey Qc3g.
  Definition YXm {F}(s:state 64 F)bs tx sources:=exists h os fs,List.Forall2(YaU s bs)block_rows os/\ List.Forall2(YaU s tx)tx_rows fs/\ (forall r,List.In r(os++fs) ->Ybj s h r) /\ (forall r,List.In r(os++fs) ->Yau(Ydd sources)r) /\YvV s bs.
Lemma YhTe {F}(s:state 64 F)bs tx sources:YXm s bs tx sources ->YvV s bs.
Proof. intros(_&_&_&_&_&_&_&E);exact E. Qed.
Lemma YhTf {F}(s:state 64 F)bs tx sources h os fs:YXm s bs tx sources ->List.Forall2(YaU s bs)block_rows os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybj s h r) ->forall r,List.In r(os++fs) ->Yau(Ydd sources)r.
Proof.
intros(h0&os0&fs0&B&T&R&Apart&_)Bl Tr Ready.
assert(Eo:os0=os)by(exact(Ytw s h0 h bs _ _ _ B Bl(fun r I=>R r(in_or_app _ _ _(or_introl I)))(fun r I=>Ready r(in_or_app _ _ _(or_introl I))))).
assert(Ef:fs0=fs)by(exact(Ytw s h0 h tx _ _ _ T Tr(fun r I=>R r(in_or_app _ _ _(or_intror I)))(fun r I=>Ready r(in_or_app _ _ _(or_intror I))))).
now subst os0 fs0.
Qed.
Lemma YhTg {F}(s t:state 64 F)bs tx sources h os fs:YXm s bs tx sources ->List.Forall2(YaU s bs)block_rows os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybj s h r) ->w2n bs+72<dimword 64 ->w2n tx+72<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->Ycd(YRX bs tx(os++fs))s t ->YXm t bs tx sources.
Proof.
intros St B T R LB LT D Byte Keep.
exists h,os,fs;split;[|split;[|split]].
- exact(Y6a s t bs _ _ 72 D LB Yh03(fun a C=>Keep bs 72 a(or_introl(conj eq_refl eq_refl))C)B).
- exact(Y6a s t tx _ _ 72 D LT YC9(fun a C=>Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C)T).
- exact(Yh04 s t h h bs tx _ D Byte(N.le_refl _)Keep R).
- split;[exact(YhTf s bs tx sources h os fs St B T R)|].
refine(YhRJ s t bs _ 72 os h B(fun r I=>R r(in_or_app _ _ _(or_introl I)))LB ltac:(lia) (or_introl(conj eq_refl eq_refl))_ Keep(YhTe s bs tx sources St)).
intros q I _ _;right;right;exists q;split;[apply in_or_app;now left|left;split;reflexivity].
Qed.
Lemma YhTh {F}(s t:state 64 F)bs tx msg fence first owns X sources:YZ s bs tx msg fence first owns ->YjX s bs tx msg owns X ->memaddrs t=memaddrs s ->be t=be s ->Ycd X s t ->YXm s bs tx sources ->YXm t bs tx sources.
Proof.
intros(h&old&fs&ws&H&_&_&B&T&MF&Fst&Limit&_&_&Bl&Tr&W&Group&_)Cover D Byte Keep St.
specialize(Cover h old fs ws H Bl Tr W Group).
destruct(List.Forall2_app_inv_l _ _ Bl)as(os&tail&Bo&_& ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
refine(YhTg s t bs tx sources h os fs St Bo Tr(fun r I=>proj1(proj1 Group r(Incl r I)))_ _ D Byte _);try(pose proof(w2n_lt h);lia).
intros b n a Owned C.
assert(Cell:YiD bs tx msg(((os++tail)++fs)++ws)a).
{ destruct Owned as[(-> & ->)|[(-> & ->)|(r&I&S)]].
- left;unfold YA in*;lia.
- right;left;exact C.
- right;right;right;exists r,b,n;exact(conj(Incl r I)(conj S C)). }
destruct(Cover a Cell)as(p&k&A&L);exact(Keep p k a A L).
Qed.
Import QWX.
Lemma YhTi {F}(s t:state 64 F)bs tx sources:Yl t=Yl s ->YXm s bs tx sources ->YXm t bs tx sources.
Proof.
intros Frame(h&os&fs&B&T&R&Apart&Em). exists h,os,fs;split;[|split;[|split]].
- change(List.Forall2(YaU(Yl t)bs)block_rows os);now rewrite Frame.
- change(List.Forall2(YaU(Yl t)tx)tx_rows fs);now rewrite Frame.
- intros r I;exact(Yzp s t h r Frame(R r I)).
- exact(conj Apart(YhRI s t bs Frame Em)).
Qed.
Lemma YhTj {F}(s:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)sources:YZ s bs tx msg fence first(fun b n=>owns b n \/Ydd sources b n) ->YvV s bs ->YXm s bs tx sources.
Proof.
intros(h&old&fs&ws&H&_&_&_&_&_&_&_&_&_&Bl&Tr&_&Group&_)Em.
destruct(List.Forall2_app_inv_l _ _ Bl)as(os&tail&Bo&_& ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
exists h,os,fs;split;[exact Bo|split;[exact Tr|split]].
- intros r I;exact(proj1(proj1 Group r(Incl r I))).
- split;[|exact Em];intros r I b n c k S;exact(proj2(proj1 Group r(Incl r I))b n c k(or_intror S)).
Qed.
End Qc5V.
Module Qc5W.
Import QbpQ QGF QUd Qno Qc4d QboW QCr Qc4c QwX QtL QzB Qc4p.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qay.
Open Scope N_scope.
Import alignment.
Import Qju Qau Qar Qfq QaC QaT Qa7 QU QQ QN QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT QU Qaa Qiq QQ Qab QJ QN Qar.
Open Scope N_scope.
Import Qa7 Qa8 Qyj Qag Qzv QG.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import QbS QaC ProtectedGlobal Qaa QAg QgI Qb6b.
Import panLang.
Import QaP Qb6c QG QEo Qc4k Qk3 QAg QgI QfA Qat Qc4l QwL Qc4q Qc4w Qbow.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qtr Qc4v Qvp Qc4x QzN Qbos Qk3.
  Import Qc58 QJv Qc59 Qc5A Quu Qay QwL.
  Import Qc5V Qc5C.
Theorem YhTk(initial scan last baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv hp outer sources(wlo:N):let Carry:=fun X u=>YhC u hp sources X/\YlS u bs bo buf(Ydd sources) /\YXm u bs tx sources/\(YbD scan msg ->Ymh u msg) /\Yh1K scan u bs pl msg X/\(Yoo bentry bs bo arr tx buf wlo u/\(forall a,YA tx 72 a ->memory u a=memory bentry a))in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydf u bs tx buf arr msg owns X/\Carry X u) /\YbG u msg) /\YmW baseline u tx wanted/\Yj4 scan u tx in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbH scan ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->Yfd owns lo bs arr buf a) ->YhW scan tx hp outer sources ->88<=w2n(YD bs) ->w2n bo+88<=w2n arr -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached YbH scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->YnD s tx a) ->Inv t) ->evaluate(YbH,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index Run.
refine(YhSs initial scan last baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv Carry _ _ M Base Root Start Order Selected _ Index Run).
- intros X u v E(R&P&St&Hdr&Payload& (Q&Rw&Wy&W24) &Tx);split;[exact(YUH u v hp sources X E R)|split;[exact(YXO u v bs bo buf _ E P)|split;[exact(YhTi u v bs tx sources E St)|]]].
split;[intro Seed;exact(Yh3h u v msg E(Hdr Seed))|split;[exact(Yh1M scan u v bs pl msg X E Payload)|split]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YNM u v bs tx buf arr E Q)|split;[exact(YqI u v bs _ E Rw)|split]].
+intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name(R&P&St&Hdr&Payload& (Q&Rw&Wy&W24) &Tx);split;[exact(YgH5 u v hp sources X R D B W)|split].
+refine(YhSW u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row&Member&Width&Seg);exact(proj2(R row Member Width)b len Seg).
+split;[exact(YhTh u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)|].
split;[intro Seed;exact(Yh3k u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(Yh1N scan u v bs pl msg tx buf arr owns X Order D B W Work Payload)|]].
split;[|intros a Ca;rewrite(YhT8 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(YezL u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_&_&Prefix&_&_).
split;[exact(YhT7 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
*intros y G Ly Ky;unfold YA in G.
rewrite(W _ _ y Prefix ltac:(unfold YA;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YA;lia)Ly Ky).
*intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YA;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0&T0&_) &_) &_).
destruct Ii as(_&_&Snapshot).
destruct Ix as(((Xi&Ti&Wi&RowsI&_) &_) &_).
apply(YhSr initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
+intros row In Width Local;exact(proj1(RowsI row In Width)).
+intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part)W).
Qed.
End Qc5W.
Module Qc5X.
Import QbpQ Qb7Z QU QGF QUd Qno Qas3 QboW QCr QwX QtL Qah Qew Qaw Qai QzB Qc4p.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qay QZ Qan.
Open Scope N_scope.
Import alignment.
Import Qju Qcy Qcv Qau Qbh QbC Qar Qfq Qae QaL QaC QaT Qa7 QU QY QQ QN QT Qaf QJ QZ QaP QbW Qiq Qdr Qbk Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT QU Qaa Qiq QQ QbC Qab QJ QaL QN Qar Qae.
Open Scope N_scope.
Import Qbh Qbk Qa7 Qa8 Qyj Qag Qlr Qzv QG.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import QbS QaC ProtectedGlobal Qaa QAg QgI Qb6b.
Import panLang.
Import QaP Qb6c QG QEo Qc4k Qk3 QAg QgI QfA Qat Qc4l QwL Qc4q Qc4w Qbow QaW Qb7Z.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qtr Qvp Qc4x Qk3.
  Import Qc58 Qc5A Qc5C Qc5B QJv Quu Qay Qlr Qbov QzN QayG Qbou Qg2 QpU Qbos.
  Import Qc5V Qc5W.
Theorem YhTl input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv lower hp0 outer sources(wlo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YbH scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydf u bs tx buf arr msg owns X/\YhC u hp0 sources X/\YlS u bs bo buf(Ydd sources) /\YXm u bs tx sources/\(YbD scan msg ->Ymh u msg) /\Yh1K scan u bs pl msg X/\(Yoo bentry bs bo arr tx buf wlo u/\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbG u msg) /\YmW baseline u tx wanted/\Yj4 scan u tx in FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YhW scan tx hp0 outer sources ->88<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YD bs) -> (forall s X,reached YbH scan(Yh guestFn_idx_start_storage)s ->Inv s ->Tables X s ->Ydf s bs tx buf arr msg owns X ->Yh1K scan s bs pl msg X ->FLOOKUP(globals s)Ybt=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->YnD s tx addr) ->YUA start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YvB s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Yh1K scan t bs pl msg(Yg0 s t X)) ->evaluate(YbH,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(YhTk start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _ Run).
intros vs p ls rt Look s t v Here E Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof Live as(((X&Ts&Work&Rows&G&St&Hdr&Cache& ((Prot&Rws&Wy&W24) &TxS)) &Stable) &Obs&Snap).
assert(KB:FLOOKUP(globals s)Ybt=Some(ValWord buf))by(rewrite(YRZ sys s _(YJ _ _(proj1 M)_ _ Sys)(reached_trans _ _ _ _ _ _ At Here));exact Key).
pose proof(Sites s X Here Live Ts Work Cache KB KeyAt)as(S&NextData).
destruct Ts as(Reg&Cov&Sep&Header).
assert(Room:forall h,Yn s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_&h0&parts&records&zones&old&fresh&ix&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
unfold Yn in Ptr,P;rewrite P in Ptr;injection Ptr as<-;lia. }
pose proof(YaP _ _ _ _ Here)as Time;rewrite Run,E in Time;cbn[snd]in Time.
pose proof(proj1(Yd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybz;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Yh07 s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)as(hu&os0&r72&fs&Hu&B0&B72&Tr&Rd&TxHu&Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YD bs/\len=Ydk(YD bs)arr).
set(extra:=fun b len=>(Ydd sources b len \/YRX bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaU s bs)(block_rows++[YaJ])(os0++[r72]))by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybj s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->YaC s hu r).
{ pose proof(proj2(Yd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq&parts0&records0&zones0&old0&fresh0&ix0&Hq&_&Bp&_&Gp&StrongP&_).
assert(Ehq:hq=hu)by(unfold Yn in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(YhR s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yn s hp ->Ypj s hp bo bo bs r ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq ix)) ->Yav ix=60 ->YaC s hp ix -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,extra b len ->YU b len buf 64) /\Yau extra r/\Yau extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1&A1&R1&I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2&A2&R2&I2).
assert(Ehp:hp=hu)by(unfold Yn in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Ya8 s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_& (_&S1) &_);destruct B72 as((_&S2) &_);change(Yj s bs 72=Word(Yq r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Ydk;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Ydk;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1&_).
pose proof(YQK s hu ix Ready c w Sg)as Up;left;unfold Ydk;lia. }
destruct(Yh09 input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(YvB s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[left;left;exact C0|right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|right;left;exact C0]))S E ltac:(lia))as((Wt&Post) &StableT&Observed&Outer&Kept&NewGeometry&Moved&Row72&MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(YgH6 s t hp0 sources X(Yg0 s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(Ygzy t bs bo buf extra(Ydd sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Yh05 s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YD bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YA,Ydk;lia. }
assert(WyT:forall y:word 64,YA(YD bs)(w2n bo-w2n(YD bs))y ->wlo<=w2n y ->w2n(YD bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YA in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YA;lia)Ly Ky). }
assert(W24T:forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YA tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow&MovedIx).
assert(KeepStart:Ycd(YRX bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YWP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yg0 s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&NameT&SizeT& (LiveT&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_&_).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_&_&ApRow&_).
assert(Bt:List.Forall2(YaU t bs)block_rows os0).
{ apply(Y6a s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yh03);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybj t hpt r).
{ intros r I;apply(Yh04 s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:YeZ t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1&o2&B1' &B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(Ytw t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaQ t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Ya8 t hp' hpt r' row(YaQ t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaQ t hpt row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yj t bs 72=Word(Yq r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(StT:YXm t bs tx sources).
{ refine(YhTg s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:YbD scan msg ->Ymh t msg).
{ intro Seed.
refine(Yh11 s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0&oss&fss&wss&PtrR&_&_&_&_&_&MFR&FHR&_).
apply(Yh3j s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
exact(conj(conj(ex_intro _(Yg0 s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj StT(conj HdrT(conj(NextData t v E)(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT)))))))))StableT)(conj(Yu2 baseline s t tx wanted Obs Observed)(YJr scan s t _ _ tx Snap E Outer))).
Qed.
End Qc5X.
Module Qc5Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qp8 Qlr Qar Qaa Qau QaP QT QJ Qab Qdr Qav5 Qeg.
Open Scope N_scope.
Import QaT Qat QfA Qa7 Qc3g QaQ QdS QwS Qaa Qlr QUm.
Theorem YhTm {F}(s t:state 64 F)bs tx msg fence first owns packet bytes:YZ s bs tx msg fence first owns ->owns packet bytes ->96<=bytes ->w2n msg+176<=w2n packet -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->Yb6 s tx ->YvV s bs ->Yb6 t tx/\YvV t bs.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)Own Len Msg Keep Fields Empty.
pose proof(Bounds packet bytes Own)as(_&_&End);pose proof(w2n_lt h).
set(K:=fun b n=>YU packet bytes b n).
assert(Kept:Ycd K s t).
{ intros b n a S C;apply Keep;intros i Li E;subst a;unfold YA in C.
rewrite Yo in C by lia;unfold K,YU in S;lia. }
split.
- apply(Yh7 s t tx Fields).
intros spec I;exact(YhRF s t K tx 72 _ Kept ltac:(right;lia)(YC9 spec I)ltac:(lia)).
- destruct(List.Forall2_app_inv_l _ _ Bl)as(prefix&tail&B&_& ->).
assert(Incl:forall q,List.In q prefix ->List.In q(((prefix++tail)++fs)++ws)).
{ intros q I;apply in_or_app;left;apply in_or_app;left;apply in_or_app;now left. }
refine(YhRJ s t bs K 80 prefix h B(fun r I=>proj1(proj1 Group r(Incl r I)))ltac:(lia)ltac:(lia)ltac:(right;lia)_ Kept Empty).
intros q I _ _;exact(proj2(proj1 Group q(Incl q I))packet bytes _ _ Own(or_introl(conj eq_refl eq_refl))).
Qed.
End Qc5Y.
Module Qc5Z.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qau QeJ Qfq Qae QaT Qa7 QT QJ QaP QaQ Qiq Qdr Qok Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ Qae.
Open Scope N_scope.
Import Qa7 QaQ QkZ QBq QXa Qbv QeJ QWd QVz QIg Qj2.
Definition bounded_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor(fence:word 64)packet bytes:=YVA s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>Y63 s hp dir parts records zones(w2n fence) /\ forall ad k p len,records ad ->zones ad k p len ->w2n p+len<=w2n fence).
Import Qb84 Qk3.
  Theorem YhTn {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(h0:word 64):YZ s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->Yn s h0 ->bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes ->w2n msg+176<=w2n(Y8(memory s)msg 152) ->w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160) ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcI parts records zones fence(w2n h0-w2n fence)).
Proof.
intros Tables Own Gap H0(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Reads&Zones) &IX)A K.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tx&Fence&After&Top&_&_&_&_&_&_&_&Fits).
unfold Yn in Ptr,H,H0;rewrite H in Ptr;injection Ptr as<-;rewrite H in H0;injection H0 as E0;subst h0.
set(more:=YeYK parts fence(w2n hp-w2n fence)).
destruct(YemY s hp dir parts records zones fence(w2n hp-w2n fence)Dir(proj1 Reads)Zones ltac:(lia)ltac:(lia)ltac:(lia))as(D&Slab).
assert(Ret:forall p len,YcI parts records zones p len ->YcI more records zones p len).
{ intros p len R;exact(YeYP _ _ _ _ _ _ _ R). }
split;[exact Tables|exists hp,more,records,zones,old,fresh,index].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Regions as(Bs&Tr&Cell&Buf&Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[apply(YemZ _ _ _ _ _ _ _ Slab);specialize(Fits packet bytes Own);lia|]|exact Slab].
exact(Yema s hp more records zones msg fence first bs tx owns Tables H Slab A K).
Qed.
End Qc5Z.
Module Qc5a.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qau QeJ Qfq Qae QBr QaT Qa7 QT QJ QZ QaP QaQ Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qiq Qab QJ Qae.
Open Scope N_scope.
Import Qa7 QaQ QkZ QBq Qbv QeJ Qdr QBr.
Import Qb85 Qc5Z Qk3.
  Theorem YhTo {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(h0:word 64):YZ s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->Yn s h0 ->YFx s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yj s dir 24=Word(n2w 0) ->w2n msg+176<=w2n(Y8(memory s)msg 152) ->w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160) ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcI parts records zones fence(w2n h0-w2n fence)).
Proof.
intros Tables Own Gap H0 Catalog Count.
exact(YhTn s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns h0 Tables Own Gap H0(YeyY s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Catalog Gap Count)).
Qed.
End Qc5a.
Module Qc5b.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcF FrameIterationWork Qao Qbs QaC Qab.
Import QJ QaL.
Open Scope N_scope.
Import RegisteredStackPhrase.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qat Qer.
Import ProtectedGlobal.
Import Qb5Y Qb5V Qbr Qa5 QaR QaI FrameIterationWork.
Import panLang.
Import QT QN Qfx QaI QJ Qa5 QaR Qab QaC.
Import Qao FrameIterationWork Qbd.
Import Qa3.
Import finite_map alist.
Import extra.
Import QN QT QJ.
Import asm.
Import QO2 QPC Qof Qsu Q8C QbJ Qcw.
Import FrameIterationWork Qer Qa5.
Import Qab Qj5 Qb5k Qb5l Qb5j.
Import Base.
Import panSem.
Import Qey QaP Qat QaC Quw Qar QfA Qau Qa7 Qab QN QT QJ QaL.
Import panProps.
Import QaT Qar Qa0.
Import list.
Import pan_commonProps.
Import Qey.
Import lemmas.
Import alignment.
Import Qar Qau QaP Qdr Qav5 Qeg Qa0 Qbh QaT Qbk QaL QfA QaC.
Import Qawi SiteTracker.
Import Qb7n QZA Qa7 Qat Qbb QT Qao QN Qa6 QuP Qbd QbY Qab.
Import FrameIterationWork QfC QaR.
Import Qa5.
Import ProtectedGlobal Qvv QJ.
Import Qb5n Qtr Qj6 Qke.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QT QN Qbd QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar Qa0 Qbk QaT Qbh Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QvH QoA Qbk QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import QaC.
Import Qiq QSz QaP Quw Qey QjZ QCy QRp Qbs Qbh Qa7 Qau QaL QT QN Qhi Qab QaT Qa0 QJ Qar Qeg.
Import SiteTracker.
Import Permutation.
Import Qiq QaP.
Import Qbq0.
Import Qb5z QpU Quw Qey Qtr Qau.
  Theorem YhTp {F}(live t:state 64 F)bs pl rows count bo arr tx log builder msg fence first hp old fresh warm sources(hq:word 64)(old2 fresh2 warm2:list table_instance)(owns2:word 64->N->Prop):YgV live bs pl rows count bo arr tx log builder msg fence first hp old fresh warm ->memory t=memory live ->memaddrs t=memaddrs live ->be t=be live -> (forall row,List.In row sources ->Yav row=32 ->Yau(YHd(YS bs pl rows count bo arr tx log builder fence first)((old++fresh)++warm))row) ->List.Forall2(YaU t bs)(block_rows++[YaJ])old2 ->List.Forall2(YaU t tx)tx_rows fresh2 ->List.Forall2(YaU t msg)message_access_rows warm2 ->Ydc t hq owns2((old2++fresh2)++warm2) ->forall r,List.In r((old2++fresh2)++warm2) ->Yau(Ydd sources)r.
Proof.
intros Lay Mem Dom Byte Sep Bl2 Tr2 Wa2 G2 r I.
destruct Lay as(_&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&G&_).
pose proof(Yety live t Mem Dom _ _ _ Bl)as BlT.
pose proof(Yety live t Mem Dom _ _ _ Tr)as TrT.
pose proof(Yety live t Mem Dom _ _ _ Wa)as WaT.
pose proof(Yeu0 live t Mem Dom Byte _ _ _ G)as GT.
assert(Eo:old2=old).
{ apply(YhR t hq hp bs _ _ _ Bl2 BlT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(YhR t hq hp tx _ _ _ Tr2 TrT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
assert(Ew:warm2=warm).
{ apply(YhR t hq hp msg _ _ _ Wa2 WaT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_intror Iq))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_intror Iq))))]. }
subst old2 fresh2 warm2.
intros b k c m(q&Iq&W&Sq)Sr.
pose proof(Sep q Iq W c m b k(or_intror(ex_intro _ r(conj I Sr)))Sq)as Ap.
unfold YU in*;lia.
Qed.
End Qc5b.
Module Qc5c.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcF FrameIterationWork Qao Qae Qbs QaC Qab.
Import QJ QaQ.
Open Scope N_scope.
Import RegisteredStackPhrase.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qat Qer.
Import ProtectedGlobal.
Import Qb5Y Qb5V Qbr Qa5 QaR QaI FrameIterationWork.
Import panLang.
Import QT QN Qfx QaI QJ Qa5 QaR Qab QaC.
Import Qao FrameIterationWork Qbd.
Import Qae Qa3.
Import finite_map alist.
Import extra.
Import QN QT QJ.
Import asm.
Import QO2 QPC Qof Qsu Q8C QbJ Qcw.
Import FrameIterationWork Qer Qa5.
Import Qab Qj5 Qb5k Qb5l Qb5j.
Import Base.
Import panSem.
Import Qbi Qey QaP Qat QaC Quw Qae QfA Qau Qa7 Qab QN QT QJ QaQ.
Import panProps.
Import QaT QaQ.
Import list.
Import pan_commonProps.
Import Qey.
Import lemmas.
Import alignment.
Import Qae Qau QaP Qdr Qav5 Qeg QaQ QaT QfA QaC.
Import Qawi SiteTracker.
Import Qb7n QZA Qa7 Qbi Qat Qbb QT Qao QN Qa6 QuP Qbd QbY Qab.
Import FrameIterationWork QfC QaR.
Import Qa5.
Import ProtectedGlobal Qvv QJ.
Import Qb5n Qtr Qj6 Qke.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QT QN Qbd QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QvH QoA QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import QaC QaQ.
Import Qiq QSz QaP Quw Qey QjZ QCy QRp Qbs Qa7 Qau Qbi QT QN Qhi Qab QaT QJ Qae Qeg.
Import SiteTracker.
Import Permutation.
Import Qiq QaP.
Import Qbq0.
Import Quw Qey Qau.
Import Qc5b QVA QaQ Qtr Qae.
  Lemma YhTq {F}(s:state 64 F)hp0 sources(Y:word 64->N->Prop):YhC s hp0 sources Y ->Yn s hp0 ->forall b len,Ydd sources b len ->88<=w2n b/\24<=len/\forall hp,Yn s hp ->w2n b+len<=w2n hp.
Proof.
intros Rows H b len(r&I&W&S);destruct(Rows r I W)as((Base&Wd&Wide&Live) &_).
destruct(YcF s hp0 _ _ _ _ Live Base Wide b len S)as(L&Sz&E).
split;[exact L|split;[exact Sz|intros hp Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-;exact E]].
Qed.
  Theorem YhTr {F}(live t:state 64 F)bs pl rows count bo arr tx log builder msg fence first hp old fresh warm sources hp0(Y:word 64->N->Prop)(owns:word 64->N->Prop):YZ t bs tx msg fence first owns ->YgV live bs pl rows count bo arr tx log builder msg fence first hp old fresh warm ->memory t=memory live ->memaddrs t=memaddrs live ->be t=be live -> (forall row,List.In row sources ->Yav row=32 ->Yau(YHd(YS bs pl rows count bo arr tx log builder fence first)((old++fresh)++warm))row) ->YhC t hp0 sources Y ->Yn t hp0 ->YZ t bs tx msg fence first(fun b n=>owns b n \/Ydd sources b n).
Proof.
intros Tables Lay Mem Dom Byte Sep Rows H0.
apply(Yf0N t bs tx msg fence first owns _ Tables);[|exact(YhTq t hp0 sources Y Rows H0)].
intros hq o f w Hq Bl Tr Wa G r I.
exact(YhTp live t bs pl rows count bo arr tx log builder msg fence first hp old fresh warm sources hq o f w owns Lay Mem Dom Byte Sep Bl Tr Wa G r I).
Qed.
End Qc5c.
Module Qc5d.
Import Base.
Import words.
Import panSem.
Import Qtr QIg Qa7 QaP Qar Qau.
Open Scope N_scope.
Definition YhTs sources(packet:word 64):=forall b len,Ydd sources b len ->YU b len packet 96.
Lemma YhTt {F}(s:state 64 F)hp sources X packet:YhC s hp sources X -> (forall r,List.In r sources ->Yav r=32 ->w2n packet+96<=w2n(Yq r)) ->YhTs sources packet.
Proof.
intros Rows Above b len(r&Member&Width&Seg);right.
pose proof(YnM s hp r b len(proj1(Rows r Member Width))Seg).
specialize(Above r Member Width);lia.
Qed.
End Qc5d.
Module Qc5e.
Import Base.
Import words.
Import panSem.
Import Qtr Qa7 QaP Qae Qau.
Open Scope N_scope.
Import Base Classical.
Import Qb7a Qdr QaT Qae QaP Qa7 Qau.
Import finite_map.
Import Qae Qau Qab QT QJ Qc5d Qb7a Qb7c Qtr.
  Lemma YhTu {F}(s:state 64 F)hp sources(Y:word 64->N->Prop)(dir buf packet:word 64):YhC s hp sources Y ->Yn s hp ->YhTs sources packet -> (forall r,List.In r sources ->Yav r=32 ->w2n buf<=w2n(Yq r)) ->YhC s hp sources(YWK s dir buf packet).
Proof.
intros Rows H Apart Low row I W;destruct(Rows row I W)as(Ready&_);split;[exact Ready|].
intros b len Seg;left.
exact(Yexg s hp dir buf packet row b len H Ready(Low row I W)Seg(Apart b len(ex_intro _ row(conj I(conj W Seg))))).
Qed.
  Lemma YhTv sources(tx buf:word 64): (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) ->w2n buf+64<=w2n tx ->forall r,List.In r sources ->Yav r=32 ->w2n buf<=w2n(Yq r).
Proof. intros Floor Order r I _;specialize(Floor r I);lia. Qed.
End Qc5e.
Module Qc5f.
Import Base.
Import words.
Import panSem.
Import Qtr QIg Qa7 QaP Qae Qar Qau.
Open Scope N_scope.
Import Base Classical.
Import QIg Qdr QaT Qae QaP Qar Qa7 Qau.
Import finite_map.
Import Qae Qau Qar Qlr Qab QT QJ Qc5d Qb7c Qtr.
Import finite_map.
Import Qc5e QJI Qar Qlr Qaa.
  Theorem YhTw {F}(tailfin before:state 64 F)hp0 sources(Y:word 64->N->Prop)(dir buf packet tx:word 64):YhC tailfin hp0 sources Y ->Yn tailfin hp0 -> (forall r,List.In r sources ->Yav r=32 ->w2n packet+96<=w2n(Yq r)) -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) ->w2n buf+64<=w2n tx ->memaddrs before=memaddrs tailfin ->be before=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) -> (forall k,List.In k YrQ ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->YhC before hp0 sources(YWK before dir buf packet).
Proof.
intros Rows Hp Above Floor Order Dom Byte Keep Keys.
pose proof(YhTt tailfin hp0 sources Y packet Rows Above)as Apart.
assert(Seg:YhC tailfin hp0 sources(Ydd sources)).
{ intros row I W;destruct(Rows row I W)as(R&_);split;[exact R|intros b len S;exists row;auto]. }
assert(Kept:Ycd(Ydd sources)tailfin before).
{ intros b len a(row&I&W&S)(Lo&Hi);apply Keep;intros i Li E.
pose proof(Apart b len(ex_intro _ row(conj I(conj W S))))as Ap.
pose proof(YnM tailfin hp0 row b len(proj1(Rows row I W))S)as St.
pose proof(Above row I W)as Ab;pose proof(w2n_lt(Yq row))as Wt.
subst a;rewrite Yo in Lo,Hi by lia;unfold YU in Ap;lia. }
assert(HpB:Yn before hp0)by(unfold Yn in*;rewrite Keys by(cbn;tauto);exact Hp).
exact(YhTu before hp0 sources _ dir buf packet(YgH6 tailfin before hp0 sources _ _ Seg Dom Byte(fun b len X=>X)Kept)HpB Apart(YhTv sources tx buf Floor Order)).
Qed.
End Qc5f.
Module Qc5g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QbS Qbv Qab QCe Qbpj Qc5a Qc5c Qbpp Qc5f Qbpo Qc5L Qvp Qtr QwX Qb7c QBr QaQ Quw Qey QIg Qae QZ Qau QJI QaC Qat QJ.
Open Scope N_scope.
  Theorem YhTx {F}(live tailfin before b:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm hp0 outer sources:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in YZ tailfin bs tx msg fence first owns ->YgV live bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->memory tailfin=memory live ->memaddrs tailfin=memaddrs live ->be tailfin=be live ->YhW tailfin tx hp0 outer sources ->YhC tailfin hp0 sources(Ydd sources) ->Yn tailfin hp0 -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) -> (forall r,List.In r sources ->Yav r=32 ->w2n packet+96<=w2n(Yq r) /\ Yau(YHd(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))r) ->96<=bytes ->w2n msg+176<=w2n packet ->w2n buf+64<=w2n tx ->memaddrs before=memaddrs tailfin ->be before=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) -> (forall k,List.In k YrQ ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->YFx before bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yj before dir 24=Word(n2w 0) ->w2n msg+176<=w2n(Y8(memory before)msg 152) ->w2n(Y8(memory before)msg 152)+88<=w2n(Y8(memory before)msg 160) ->Yl b=Yl before ->YhW b tx hp0 outer sources/\ YhC b hp0 sources(YWK before dir buf packet) /\ (forall p k,Ydd sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\ YjT b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (Ydd sources).
Proof.
intros owns bytes Tables Layout Mem Dom Byte Directory Rows H0 Floor Sep Len Msg Buf Db Bb Keep Keys Cat Zero AA AK Frame.
pose proof Tables as(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&_).
assert(Own:owns packet bytes)by(right;auto).
assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(Hb:Yn before hp0)by(unfold Yn in*;rewrite Keys by(cbn;tauto);exact H0).
set(ext:=fun p k=>owns p k \/Ydd sources p k).
pose proof(YhTr live tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm sources hp0 _ owns Tables Layout Mem Dom Byte(fun r I W=>proj2(Sep r I W))Rows H0)as Et.
pose proof(Yh23 tailfin before bs tx msg fence first ext packet bytes Et(or_introl Own)Len ltac:(lia)ltac:(lia)Msg Fit(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Db Bb Keep)as Eb.
pose proof(YhTw tailfin before hp0 sources _ dir buf packet tx Rows H0(fun r I W=>proj1(Sep r I W))Floor Buf Db Bb Keep Keys)as Rb.
pose proof(Yh22 tailfin before bs tx msg fence first owns packet bytes Tables Own Len ltac:(lia)ltac:(lia)Msg Fit Keep)as O.
assert(Tb:FLOOKUP(globals before)(strlit "ts")=Some(ValWord tx))by(rewrite Keys by(cbn;tauto);exact Ts).
pose proof(YL4 tailfin before tx hp0 outer sources Directory(conj Db(conj Bb O))Tb)as DirB.
assert(Above:forall p k,Ydd sources p k ->w2n fence<=w2n p).
{ intros p k(r&I&W&S);pose proof(YnM tailfin hp0 r p k(proj1(Rows r I W))S);pose proof(proj1(Sep r I W));lia. }
assert(Tbuild:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));now rewrite Frame).
split;[exact(YL4 before b tx hp0 outer sources DirB(YEv before before b tx Frame(YTi before tx))Tbuild)|].
split;[exact(YUH before b hp0 sources _ Frame Rb)|].
split.
- intros p k S;split;[exact(Above p k S)|].
pose proof(proj2(proj2(YhTq tailfin hp0 sources _ Rows H0 p k S))hp0 H0);lia.
- pose proof(YhTo before bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp0(YhTM before bs tx msg fence first owns _ Eb)Own ltac:(lia)Hb Cat Zero AA AK)as Slab.
assert(C:YjT before before bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (Ydd sources)).
{ exact(conj Slab(conj Eb(conj(fun _ _ _ _ _=>eq_refl)(Yh1n before bs pl rows n bo arr tx log buf cell dir floor _ sources Cat Above)))). }
destruct(Yh1p before b before bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence _(Ydd sources)Frame C)as(S&E&_&K).
exact(conj S(conj E(conj(fun _ _ _ _ _=>eq_refl)K))).
Qed.
End Qc5g.
Module Qc5h.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QbS Qab QCe Qvp Qtr Qb7c QBr QaQ Qae QZ Qau QJI Qaa QaC Qat QJ.
Open Scope N_scope.
Import Qbq2 Qc5g Qy9 QQ Ql3 Qno Qar.
  Theorem YhTy {F}(tailfin before b:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address(Good:table_instance->Prop):let P:=fun t=>Yh2S bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first Good t(w2n packet+96)in((exists h0 o,Yn tailfin h0/\YhW tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoN,ep)=(None,fin) /\Yl tailfin=Yl fin) ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in YZ tailfin bs tx msg fence first owns ->96<=bytes ->w2n msg+176<=w2n packet ->w2n buf+64<=w2n tx ->memaddrs before=memaddrs tailfin ->be before=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) -> (forall k,List.In k YrQ ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->YFx before bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yj before dir 24=Word(n2w 0) ->YbD tailfin msg ->Yl b=Yl before ->exists hp0 outer sources,Yn b hp0/\YbD b msg/\w2n msg+176<=w2n fence+(w2n hp0-w2n fence) /\ ((exists h0 o,Yn tailfin h0/\YhW tailfin tx h0 o nil) ->sources=nil) /\ (forall r,List.In r sources ->Yav r=32 ->Good r/\w2n packet+96<=w2n(Yq r)) /\ (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) /\ (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) /\ YhW b tx hp0 outer sources/\ YhC b hp0 sources(YWK before dir buf packet) /\ (forall p k,Ydd sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\ YjT b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (Ydd sources).
Proof.
intros P Ret owns bytes Tables Len Msg Buf Db Bb Keep Keys Cat Zero Order Frame.
pose proof Tables as(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&_).
assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(W:YbD before msg).
{ refine(YrU tailfin before msg ltac:(lia)_ Order).
intros a Within;apply Keep;intros i I E;subst a.
unfold YA in Within;rewrite Yo in Within by lia;lia. }
assert(Wb:YbD b msg)by(change(YbD(Yl b)msg);rewrite Frame;exact W).
assert(HeapB:forall q,Yn tailfin q ->Yn b q).
{ intros q Ptr;change(Yn(Yl b)q);rewrite Frame;change(Yn before q).
unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr. }
assert(Space:forall top,Yn tailfin top ->w2n msg+176<=w2n fence+(w2n top-w2n fence)).
{ intros top Pt;unfold Yn in Pt,H;rewrite H in Pt;injection Pt as<-;lia. }
destruct(classic(exists h0 o,Yn tailfin h0/\YhW tailfin tx h0 o nil))as[(h0&o&EmptyHp&EmptyDir)|Nonempty].
{ destruct(Yqa tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables)as(hp&old&fresh&warm&Layout).
exists h0,o,nil;split;[exact(HeapB h0 EmptyHp)|]. split;[exact Wb|split;[exact(Space h0 EmptyHp)|]]. split;[reflexivity|]. split;[intros r[]|]. split;[intros r[]|split;[intros r q[]|]].
exact(YhTx tailfin tailfin before b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm h0 o nil Tables Layout eq_refl eq_refl eq_refl EmptyDir ltac:(intros r[])EmptyHp ltac:(intros r[])ltac:(intros r[])Len Msg Buf Db Bb Keep Keys Cat Zero(proj1 W)(proj2 W)Frame). }
destruct Ret as[FalseCase|Ret];[contradiction|].
destruct(Yh2U bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first Good tailfin _ Ret)as(live&Live&Mem&Dom&Byte&Heap).
destruct(Yh2T bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first Good tailfin live _ Live Mem Dom Byte Ts)as(hp0&outer&sources&hp&old&fresh&warm&Hlive&Directory&Rows&GoodRows&Floor&Pair&Layout&Sep).
assert(H0:Yn tailfin hp0)by(unfold Yn in*;now rewrite Heap).
exists hp0,outer,sources;split;[exact(HeapB hp0 H0)|]. split;[exact Wb|split;[exact(Space hp0 H0)|]]. split;[contradiction|]. split;[intros r I B;exact(conj(GoodRows r I B)(proj1(Sep r I B)))|]. split;[exact Floor|split;[exact Pair|]].
exact(YhTx live tailfin before b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm hp0 outer sources Tables Layout Mem Dom Byte Directory Rows H0 Floor(fun r I B=>conj(proj1(Sep r I B))(proj1(proj2(Sep r I B))))Len Msg Buf Db Bb Keep Keys Cat Zero(proj1 W)(proj2 W)Frame).
Qed.
Theorem YhTz {F}(tailfin before b:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address:let P:=fun t=>Yj7 t bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in((exists h0 o,Yn tailfin h0/\YhW tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoN,ep)=(None,fin) /\Yl tailfin=Yl fin) ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in YZ tailfin bs tx msg fence first owns ->96<=bytes ->w2n msg+176<=w2n packet ->w2n buf+64<=w2n tx ->memaddrs before=memaddrs tailfin ->be before=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) -> (forall k,List.In k YrQ ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->YFx before bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yj before dir 24=Word(n2w 0) ->YbD tailfin msg ->Yl b=Yl before ->exists hp0 outer sources,Yn b hp0/\YbD b msg/\w2n msg+176<=w2n fence+(w2n hp0-w2n fence) /\ ((exists h0 o,Yn tailfin h0/\YhW tailfin tx h0 o nil) ->sources=nil) /\ (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) /\ (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) /\ YhW b tx hp0 outer sources/\ YhC b hp0 sources(YWK before dir buf packet) /\ (forall p k,Ydd sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\ YjT b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (Ydd sources).
Proof.
intros P Ret owns bytes Tables Len Msg Buf Db Bb Keep Keys Cat Zero Order Frame.
pose(Good:=fun _:table_instance=>True).
assert(Lift:forall x,P x ->Yh2S bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first Good x(w2n packet+96)).
{ intros x(prior& (rn&L&R) &Fl);exists L;split;[exists prior;split;[exists rn;exact R|exact Fl]|intros;exact I]. }
destruct(YhTy tailfin before b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address Good ltac:(destruct Ret as[Empty|[At|(ep&fin&M&V&Run&E)]];[now left|right;left;exact(Lift _ At)|right;right;exists ep,fin;exact(conj M(conj(Lift _ V)(conj Run E)))])Tables Len Msg Buf Db Bb Keep Keys Cat Zero Order Frame)as(h&outer&src&A&B&C&D&_&Rest).
exists h,outer,src;exact(conj A(conj B(conj C(conj D Rest)))).
Qed.
End Qc5h.
Module QXf.
Import Qbpn QeY Qbpm Qaa Qlr QbpQ Qb7Z QboW Qew QU QGF QUd Qno QwL QW2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6l QaQ QQ QG QY Qab Qac QT QJ Qp8 Qb7 Qay Qeg Qa9 Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4C Qb7R QaC QZ Qat QbS QU QbT QfA QcA QfD SiteTracker Qaa QJ.
Import alignment.
Import Qc4D QAg QgI QboP QUh QauL Qew QcR Qan Qai.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4E Qc4F.
Import panLang.
Import Qc4G QfC QAg QaT QbA.
Local Abbreviation YHu:=(While outer_guard YcB).
Import QCx QL7 Qau Qar Qae.
Import Qc4Y Qc4Z QzN QDm QwL QaQ Qk3.
  Import QboW QCr Qc4c QwX QtL Qah Qew Qai QzB.
Import list.
Import pan_commonProps.
Import Qay Qan QeW Qcv Qau Qar Qfq Qae QaC QaT Qa7 QU QY QQ QT QJ QZ QaP QaQ Qiq Qdr Qbk QbA Qat.
Import Base.
Import words alignment.
Import QT QU Qiq QQ Qab QJ Qar Qae Qa7 QayV Qlr.
Import QbS QaC ProtectedGlobal Qac Qaa.
Import QaP QG QgI QfA Qat QwL Qbow Qb7Z QzN Qbos QaQ Qk3.
Import QJv Quu Qay QzB QAg QwX Qvp Qtr.
Import QCe Qc5U QCr QPb Qbk QbA Qcv Qau QZ.
  Lemma source_peers {F}(s:state 64 F)bs tx msg fence first bo buf dir(owns X:word 64->N->Prop):YZ s bs tx msg fence first(fun b n=>owns b n \/X b n) ->YOl s dir buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx -> (forall p k,X p k ->w2n fence<=w2n p) ->YlS s bs bo buf X.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Span Before Hi Above hp r ix Ptr(_& (_&Slot) &_&_&_&Ready&_)Name Width Live.
assert(h=hp)by(unfold Yn in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ybo s bs _ os YaJ Block ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (_&Field) &_).
assert(I:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q I)as(Rq&Apart).
change(Yj s bs 72=Word(Yq q))in Field.
assert(r=q)by(apply(Ya8 s hp hp r q Ready Rq);congruence);subst r.
split;[|split;[|split]].
- intros b m S;specialize(Above b m S);pose proof(Bounds b m(or_intror S));lia.
- intros b m S;specialize(Above b m S);unfold YU;lia.
- intros b m c k S P;exact(Apart b m c k(or_intror S)P).
- intros b m c k S P;specialize(Above b m S);pose proof(Span hp ix Ptr Name Live c k P);unfold YU;lia.
Qed.
  Import Qc5V Qc5X Qc3g Qxr Qb9Q.
Theorem YhU0 input ctxt s0 k out(sys:state 64 HostMemory.HostMemory)en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)hp0 outer sources(len0:N):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Ygt pl bo a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->YjC b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yba en ->FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->w2n bs+80<=w2n(YD bs) ->w2n bo+72<=floor ->YvV b bs ->YhW b tx hp0 outer sources ->YhC b hp0 sources seed -> (forall p k,Ydd sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) ->YbD b msg ->w2n msg+176<=w2n fence+len0 ->YjT b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0(Ydd sources) ->Yh1w b fence ->(forall hp,Yn b hp ->w2n hp<=w2n fence+len0) -> ((exists v,Ygm sources v) ->wanted(pl+n2w 48)%w/\ Yh1v b bs pl tx msg fence first seed/\ forall mid,reached Ybp b YbH mid ->let Loop:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Ydf u bs tx buf arr msg owns X/\YhC u hp0 sources X/\YlS u bs bo buf(Ydd sources) /\YjC u bs tx buf arr) /\YbG u msg) /\YmW b u tx wanted/\Yj4 mid u tx in(forall s X,reached YbH mid(Yh guestFn_idx_start_storage)s ->Done s ->Ymh s msg ->Loop X s ->Ydf s bs tx buf arr msg owns X ->Yh1K mid s bs pl msg X ->FLOOKUP(globals s)Ybt=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->YnD s tx addr) ->YUA start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YvB s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Yh1K mid t bs pl msg(Yg0 s t X))) ->evaluate(Ybp,b)=(None,final) -> (exists Z,YkK final bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\ YhC final hp0 sources Z/\YhW final tx hp0 outer sources/\ Ydf final bs tx buf arr msg owns Z/\YXm final bs tx sources/\ YlS final bs bo buf(Ydd sources)) /\ Yoo b bs bo arr tx buf lo final/\(forall a,YA tx 72 a ->memory final a=memory b a) /\YmW b final tx wanted.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor Emp Dir0 Rows0 Inside Warm Fit Seed Ceiling Limit0 Sites0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
set(Need:=fun a=>wanted a \/ (lo<=w2n a/\Yh1s pl bs a)).
assert(Sp:104<=lo)by(unfold lo;change(w2n YG)with 2701132496;lia).
assert(RangeN:forall a,Need a ->104<=w2n a/\w2n a+8<=floor).
{ intros a[W|(L0&_&E)];[exact(Range a W)|lia]. }
assert(SelN:forall a,Need a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Ygt pl bo a).
{ intros a[W|(L0&_&E)];[exact(Selected a W)|left;lia]. }
assert(WordsN:forall a,Need a ->Yfd owns lo bs arr buf a).
{ intros a[W|(L0&E)];[exact(Words a W)|].
exact(Yh1t bs pl rows n bo arr tx log buf fence first packet stop lo a ltac:(lia)L0 ltac:(lia)E). }
destruct(Yh1x b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first len0 seed(Ydd sources) (exists v,Ygm sources v)Seed Ceiling Limit0(fun U0=>proj1(proj2(Sites0 U0))))as(Extra&Joined&InsideEx&Bind).
set(AllParts:=fun p k=>Ydd sources p k \/Extra p k).
assert(AllInside:forall p k,AllParts p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0).
{ intros p k0[J|J];[exact(Inside p k0 J)|exact(InsideEx p k0 J)]. }
destruct(YhTd input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib Need seed len0 AllParts D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend RangeN SelN Msg Init KB Nib L F I Before Hi Align Stable WordsN U P Cut Cb Rb BoArr88 ArrBuf ArrFloor AllInside Warm Fit Joined Run)as(mid&TailS& (((Facts&Sep) &Dsc&KeepN) &_&WarmMid&Src&SnapMid&Em&CarryMid&TxMid) &Empty&LastS).
pose proof(fun a(W:wanted a)=>KeepN a(or_introl W))as Keep.
destruct LastS as(endTail&returnTail&Eval&Exit&Clock).
destruct Facts as(Y&Ext& (RegisteredMid&NamedSpan&SepMid&ReadMid&CoverMid) &WorkMid).
assert(HeadFloor:Y2y mid bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(NamedSpan hp ix Pt Named Rd(Yq ix)88(or_introl(conj eq_refl eq_refl))));lia. }
destruct Src as(Slab&RtAll&KeepAll&Kai).
pose proof(Yet mid bs tx msg fence first(fun p k=>owns p k \/Ydd sources p k)_ RtAll ltac:(intros p k0[J|J];[now left|right;now left]))as Rt.
assert(Kept:Ycd(Ydd sources)b mid)by(intros p k0 a J;exact(KeepAll p k0 a(or_introl J))).
pose proof Rt as(_&_&_&_&_&_&_&_&_&_&_&_&_&TsMid&_).
pose proof(YL4 b mid tx hp0 outer sources Dir0 SnapMid TsMid)as Directory.
pose proof(YgH6 b mid hp0 sources seed Y Rows0(proj1 SnapMid) (proj1(proj2 SnapMid))Ext Kept)as InitialRows.
pose proof(source_peers mid bs tx msg fence first bo buf dir owns(Ydd sources)Rt NamedSpan Before Hi(fun p l S=>proj1(Inside p l S)))as GeometryMid.
assert(K88:88<=w2n(YD bs))by(unfold lo in L;change(w2n YG)with 2701132496 in L;lia).
pose proof(reached_trans _ _ _ _ _ _ SiteS(reached_trans _ _ _ _ _ _ Build TailS))as ToMid.
pose proof(YhTj mid bs tx msg fence first owns sources Rt(Em Emp))as St.
assert(End:exists u Z,Yl final=Yl u/\ YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\ Ydf u bs tx buf arr msg owns Z/\YhC u hp0 sources Z/\ YlS u bs bo buf(Ydd sources) /\YXm u bs tx sources/\ Yoo b bs bo arr tx buf lo u/\(forall a,YA tx 72 a ->memory u a=memory b a) /\ YmW b u tx wanted/\Yj4 mid u tx).
{ destruct(classic(exists v,Ygm sources v))as[Used|NoneUsed].
2:{ destruct Directory as(Ts&Slot&Ready&Term).
destruct(Yf2r mid hp0 outer sources(proj1 Ready) (YeGp mid hp0 outer sources Ready Term))as(count&order&nodes&Count&_&_&Items).
assert(Zero:count=n2w 0).
{ destruct(N.eq_dec(w2n count)0)as[Z|NZ];[rewrite<-(n2w_w2n count),Z;reflexivity|].
destruct(Items(n2w 0)ltac:(change(w2n(n2w 0:word 64))with 0;lia))as(i&v&_&_&V).
exfalso;apply NoneUsed;exists v;exact V. }
subst count.
assert(Short:Yqh mid).
{ exists tx,(Yq outer);exact(conj Ts(conj Slot(proj2 Count))). }
exists mid,Y;exact(conj(Empty Short)(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor))) (conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj CarryMid(conj TxMid(conj(conj Dsc Keep)(YTi mid tx)))))))))). }
pose proof(Sites0 Used)as(WantedPl& (Lpl&_) &SiteMid).
pose proof(SiteMid mid TailS)as Sites.
destruct(Bind Used)as(ws0&item&W0&Data&EqExtra).
assert(CacheMid:Yh1K mid mid bs pl msg seed).
{ refine(Yh20 b mid bs pl tx msg seed ws0 item(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))TailS Lpl W0 Data(proj1 SnapMid)(proj1(proj2 SnapMid))(conj Dsc _)_).
2:{ intros p k0 a J;apply(KeepAll p k0 a);right;now rewrite EqExtra. }
pose proof(proj1(Words _ WantedPl))as Limit.
rewrite Yo in Limit by(pose proof(w2n_lt bs);lia).
intros a W;apply KeepN;right;split;[destruct W;lia|exact W]. }
assert(HdrMid:YbD mid msg ->Ymh mid msg).
{ destruct Rt as(hM&oM&fM&wM&_&_&_&_&TX&FM&_).
exact(Yh3i mid msg dir buf NamedSpan ltac:(lia)). }
assert(AtEnd:=YhTl input ctxt s0 k sys mid endTail b b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo returnTail lower hp0 outer sources lo D SysR ToMid U P BufKey(conj(conj(ex_intro _ Y(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor)))(conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj HdrMid(conj(Yh1L mid mid bs pl msg seed Y CacheMid Ext)(conj CarryMid TxMid)))))))))Sep)(conj(conj Dsc Keep)(YTi mid tx)))ltac:(lia)ArrFloor ltac:(unfold sourceBase;change(w2n YG)with 2701132496 in*;unfold lo in L;lia)ltac:(unfold lo in L;lia)ltac:(lia)BoFloor BOend Before Hi Align Words Directory K88 BO BoArr88 ArrBuf BsKey(fun s0' X0 Here Live Ts Work Payload=>Sites s0' X0 Here ltac:(destruct Live as(((X1&T1&W1&R1&G1&_&_&_& ((P1&_) &_)) &S1) &O1&N1);exact(conj(conj(ex_intro _ X1(conj T1(conj W1(conj R1(conj G1 P1)))))S1)(conj O1 N1)))ltac:(destruct Live as(((x1&_&_&_&_&_&HM&_) &_) &_);exact(HM WarmMid))Ts Work Payload)Eval ltac:(lia)).
destruct AtEnd as(((Z&Post&Work&RowsDone&GeoDone&StableDone&_&_& (CarryDone&TxDone)) &StableZ) &Obs&Snap).
exists endTail,Z;exact(conj Exit(conj Post(conj Work(conj RowsDone(conj GeoDone(conj StableDone(conj CarryDone(conj TxDone(conj Obs Snap))))))))). }
clear Exit Eval Clock endTail.
destruct End as(endTail&Z&Exit&Post&Work&RowsDone&GeoDone&StableDone&CarryDone&TxDone&Obs&Snap).
pose proof(Y5o endTail final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z Exit Post)as LF.
pose proof(proj1(Yd6 final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 LF)))as(hN&osN&fsN&wsN&_&_&_&_&_&_&_&_&_&TsN&_).
pose proof(YEv mid endTail final tx Exit Snap)as SnapN.
split;[exists Z;split;[exact LF|split;[exact(YUH endTail final hp0 sources Z Exit RowsDone)|split;[exact(YL4 mid final tx hp0 outer sources Directory SnapN TsN)|exact(conj(YxT endTail final bs tx buf arr msg owns Z Exit Work)(conj(YhTi endTail final bs tx sources Exit StableDone)(YXO endTail final bs bo buf _ Exit GeoDone)))]]]|split].
- destruct CarryDone as(P1&R1&W1&B1);split;[exact(YNM endTail final bs tx buf arr Exit P1)|split;[exact(YqI endTail final bs _ Exit R1)|split]].
+intros y G Ly Ky;rewrite<-(W1 y G Ly Ky);exact(f_equal(fun z=>memory z y)Exit).
+intros off FitOff;rewrite<-(B1 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)Exit).
- split;[|exact(Yu2 b endTail final tx wanted Obs(YE0 endTail final tx wanted Exit))].
intros a Ca;rewrite<-(TxDone a Ca);exact(f_equal(fun z=>memory z a)Exit).
Qed.
End QXf.
Module Qc5i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import list.
Import Qau QaL Qtr Qxr Qb9M QRN Qar.
Open Scope N_scope.
  Lemma YhU1 sources:exists xs:list table_instance,List.NoDup(map Yq xs) /\ (forall r,List.In r xs ->List.In r sources/\Yav r=32) /\ forall v,Ygm sources v ->Y3r xs v.
Proof.
induction sources as[|r rs(xs&ND&Sub&Cover)].
- exists nil;split;[constructor|split;[intros r I;contradiction|intros v(q&I&_);contradiction]].
- destruct(classic(Yav r=32/\~List.In(Yq r)(map Yq xs)))as[(W&NotIn)|Skip].
+exists(r::xs);split;[constructor;assumption|split].
*intros q[<-|I];[split;[now left|exact W]|destruct(Sub q I);split;auto;now right].
*intros v(q& [<-|I] &E&B).
-- exists r;split;[now left|auto].
-- destruct(Cover v(ex_intro _ q(conj I(conj E B))))as(p&P&G).
exists p;split;[now right|exact G].
+exists xs;split;[exact ND|split].
*intros q I;destruct(Sub q I);split;auto;now right.
*intros v(q& [<-|I] &E&B).
-- assert(InX:List.In(Yq r)(map Yq xs))by(apply NNPP;auto).
apply in_map_iff in InX as(p&Ep&Ip).
exists p;split;[exact Ip|split;[now rewrite Ep|exact(proj2(Sub p Ip))]].
-- apply Cover;exists q;auto.
Qed.
Lemma YhU2 {F}(s:state 64 F)hp owns rows sources:Ydc s hp(fun b n=>owns b n \/Ydd sources b n)rows ->List.NoDup(map Yq rows) -> (forall r,List.In r sources ->Yav r=32 ->Ybj s hp r/\Yau owns r) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) ->exists xs,Ydc s hp owns(rows++xs) /\List.NoDup(map Yq(rows++xs)) /\ (forall r,List.In r xs ->List.In r sources/\Yav r=32) /\ forall v,Ygm sources v ->Y3r xs v.
Proof.
intros(Ready&Peer)ND Good Pair.
destruct(YhU1 sources)as(xs&NX&Sub&Cover).
assert(Cross:forall r q,List.In r rows ->List.In q xs ->Yau(YV q)r).
{ intros r q I J b n c k S T;refine(proj2(Ready r I)b n c k _ T).
right;exists q;exact(conj(proj1(Sub q J))(conj(proj2(Sub q J))S)). }
exists xs;split;[split|split;[|exact(conj Sub Cover)]].
- intros r I;apply in_app_or in I as[A|B].
+split;[exact(proj1(Ready r A))|intros b n c k S;apply(proj2(Ready r A)b n c k(or_introl S))].
+exact(Good r(proj1(Sub r B))(proj2(Sub r B))).
- intros r q I J E;apply in_app_or in I as[A|B];apply in_app_or in J as[C|D].
+exact(Peer r q A C E).
+exact(Cross r q A D).
+exact(apart_sym _ _(Cross q r C B)).
+exact(Pair q r(proj1(Sub q D))(proj1(Sub r B))(fun H=>E(eq_sym H))).
- rewrite map_app;apply NoDup_app;repeat split;try assumption.
intros addr I J;apply in_map_iff in I as(r&Er&Ir);apply in_map_iff in J as(q&Eq&Iq).
pose proof(Cross r q Ir Iq(Yq q)88(Yq r)88(or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as Dis.
unfold YU in Dis;rewrite Er,Eq in Dis;lia.
Qed.
End Qc5i.
Module Qc5j.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QJ QbX Qab QiG Qay Qg2 QN QT QaX Qw9.
Import finite_map.
Import string.
Import mlstring.
Import Qa7 Qjj Qbh Qbk Qay QaT Qau Qg2 QJ Qeg.
Import alignment.
Import Q2q QaL.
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
Import QN QT QaP QhS Qeg QJ Qms Qhi Qgq Qj0 Qab.
Import alignment.
Import Qh8 QlP QnZ Qn0.
Import Qp2 Q0a QZO QaN7 Qnk Qj0 QRM Qo9 Qa0 Qa7 Qau Qbk QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QwS QdS QQm QUm Qg2 Qay.
  Lemma YhU3 {F}(t:state 64 F)bs tx arr hp fresh:Yb6 t tx ->List.Forall2(YaU t tx)tx_rows fresh -> (forall r,List.In r fresh ->Ybj t hp r) ->w2n(YD bs)<=w2n arr+128 ->w2n arr+128<=w2n tx ->forall q,List.In q fresh ->Yau(YDq bs arr)q.
Proof.
intros Floor Tr Rd KeyArr ArrTx q Iq b n c k(-> & ->)Seg.
destruct(YhRE _ _ _ q Tr Iq)as(spec&Ispec& ((_&Slot) &_)).
pose proof(Floor spec(Yq q)Ispec Slot)as Above.
pose proof(Yue t hp q c k(Rd q Iq)Seg)as Up.
left;unfold Ydk;lia.
Qed.
End Qc5j.
Module QMW.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau Qae QJ QbX Qab Qad QiG Qay Qg2 QN QT QaX Qw9.
Import finite_map.
Import string.
Import mlstring.
Import Qa7 Qjj Quu Qbh Qbk Qay Qad QaT Qau Qg2 QJ Qeg.
Import alignment.
Import Q2q QaL Quu.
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
Import QN QT QaP Qad QhS Qeg QJ Qms Qhi Qgq Qae Qj0 Qab.
Import alignment.
Import Qh8 QlP QnZ Qn0.
Import Qp2 Q0a QZO QaN7 Qnk Qj0 QRM Qo9 Qa0 Qa7 Qau Qbk QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QwS QdS QQm Qg2 Qay.
Import Qc5i Qb9M Qxr Qtr Qc5j Quu.
Lemma YAg {A B}(R:A->B->Prop)xs ys:List.Forall2 R xs ys ->forall a,List.In a xs ->exists b,List.In b ys/\R a b.
Proof.
intros P;induction P;intros a I;[contradiction|].
destruct I as[<-|I];[exists y;split;[now left|assumption]|].
destruct(IHP a I)as(b&J&K);exists b;split;[now right|exact K].
Qed.
  Theorem YhU4 {F}(s:state 64 F)hp(owns:word 64->N->Prop)bs tx arr old fresh sources:Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh -> (forall r,List.In r old ->YaC s hp r) ->Ydc s hp(fun b n=>owns b n \/Ydd sources b n)(old++fresh) ->List.NoDup(map Yq(old++fresh)) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->owns bs 80 ->owns tx 72 ->YeZ s bs arr ->Yb6 s tx -> (forall r,List.In r sources ->Yav r=32 ->Ybj s hp r/\w2n tx+72<=w2n(Yq r)) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) -> (forall r,List.In r sources ->Yav r=32 ->Yau owns r) ->exists others,Yh1 s hp owns bs tx arr old others/\ forall v,Ygm sources v ->Y3r others v.
Proof.
intros H A Max Bs Ts Old Fresh R Group ND Bounds K L T OB OT Rows Fields Src Pair Away.
assert(Good:forall r,List.In r sources ->Yav r=32 ->Ybj s hp r/\Yau owns r).
{ intros r I W;exact(conj(proj1(Src r I W))(Away r I W)). }
destruct(YhU2 s hp owns(old++fresh)sources Group ND Good Pair)as(xs&All&Unique&Sub&Cover).
exists(fresh++xs);split.
2:{ intros v V;destruct(Cover v V)as(q&J&Rest);exists q;split;[apply in_or_app;now right|exact Rest]. }
unfold Yh1;rewrite !app_assoc.
split;[exact H|split;[exact A|split;[exact Max|split;[exact Bs|split;[exact Ts|split;[exact Old|split]]]]]].
- intros spec I;destruct(YAg _ _ _ Fresh spec I)as(q&J&Rq).
exists q;split;[apply in_or_app;now left|exact Rq].
- split;[exact R|split;[exact All|split;[exact Unique|split]]].
+intros q I;apply in_app_or in I as[J|X].
*apply in_app_or in J as[O|N].
-- intros b n c k(-> & ->)S;exact(Rows hp old Old R q O c k S).
-- exact(YhU3 s bs tx arr hp fresh Fields Fresh(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))ltac:(lia)T q N).
*destruct(Sub q X)as(I&W);destruct(Src q I W)as(Ready&Floor).
intros b n c k(-> & ->)S;pose proof(Yue s hp q c k Ready S).
left;unfold Ydk;lia.
+destruct(Bounds tx 72 OT)as(_&_&End). split;[exact Bounds|split;[exact K|split;[exact L|split;[lia|exact(conj OB OT)]]]].
Qed.
Theorem YhU5 {F}(s:state 64 F)hp(owns:word 64->N->Prop)bs tx arr old fresh sources:Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh -> (forall r,List.In r old ->YaC s hp r) ->Ydc s hp(fun b n=>owns b n \/Ydd sources b n)(old++fresh) ->List.NoDup(map Yq(old++fresh)) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->owns bs 80 ->owns tx 72 ->YeZ s bs arr ->Yb6 s tx -> (forall r,List.In r sources ->Yav r=32 ->Ybj s hp r/\w2n tx+72<=w2n(Yq r)) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) -> (forall b n,owns b n ->w2n b+n<=w2n tx+72) ->exists others,Yh1 s hp owns bs tx arr old others/\ forall v,Ygm sources v ->Y3r others v.
Proof.
intros H A Max Bs Ts Old Fresh R Group ND Bounds K L T OB OT Rows Fields Src Pair Low.
refine(YhU4 s hp owns bs tx arr old fresh sources H A Max Bs Ts Old Fresh R Group ND Bounds K L T OB OT Rows Fields Src Pair _).
intros r I W b n c k Owned Seg;specialize(Low b n Owned).
destruct(Src r I W)as(Ready&Floor).
pose proof(Yue s hp r c k Ready Seg);left;lia.
Qed.
End QMW.
Module Qc5k.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QZ QJ Qaf QQ QY QbX Qab QiG Qay Qg2 QN QT QaX Qw9 QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa7 Qjj Qbk Qay QaT Qau Qg2 QJ Qeg.
Import alignment.
Import Q2q.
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
Import QN QT QQ QaP QhS Qeg QJ Qaf Qms QG Qhi Qgq QY Qdg Qj0 Qab.
Import alignment.
Import Qh8 QlP QnZ Qn0 QZ.
Import Qp2 QwM Q0a QZO QaN7 Qnk Qj0 QRM Qo9 Qa0 Qa7 Qau Qbk QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QwS Qb9I Qb9K Qb9M Qawq Q0j QwM QbJ QHP.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation Yp1:=(Yh guestFn_htab_get).
Import Qb9N Qb9O Qn8 QrK Qby.
Import Qb9P Qb9Q QayG.
  Lemma YhU6 {F}(s:state 64 F)hp r bits(P:word 64->Prop):YaC s hp r ->Yej s(Yq r) ->YhL s(Yq r)bits P/\YDS s r.
Proof.
intros(_&_&_&Cont)Empty;split;[|left;exact Empty].
destruct Cont as(_&_&_&_&_& [(Lay&Hd&_)|(pos&next&RR&Nx&_)]).
- destruct Lay as(_&_&_&_&_&_&_&_&Ns&_&_).
destruct(Hd 64(n2w 1)(or_intror(or_introl eq_refl)))as(D&G).
exists(array_nodes(table_arrays_at r)),(n2w 1);split;[exact Ns|split;[exact(conj D G)|]].
intros i v L;change(w2n(n2w 1:word 64))with 1 in L;lia.
- exfalso;destruct RR as(_&root&live&tag&Index&Live).
destruct Index as((_&_&_&_&_&_& (_&Root) &Tree&_) &_).
pose proof(Live root(proj1(proj2 Tree)))as(Pos&_).
unfold Yej in Empty;rewrite Root in Empty;injection Empty as E;subst root.
change(w2n(n2w 0:word 64))with 0 in Pos;lia.
Qed.
Theorem YhU7 {F}(initial x y z:state 64 F)h owns bs ts arr old others Src bw ow ret:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->reached(Yh guestFn_merge_tx_into_block)x Ywx y ->Yh1 y h owns bs ts arr old others ->YUB y h old others Src bs ts bw ow ->evaluate(Ywx,y)=(Some(panSem.Return ret),z) ->exists h' old' others' Src' bw' ow',Yh1 z h' owns bs ts arr old' others' /\Yj z bs 32=panSem.Word bw' /\ YhL z bw'(n2w 20*n2w 8)%w(fun v=>YID z h' others' v/\~Src' v/\v<>ow') /\ (forall r,List.In r old' ->Yq r=bw' ->YDS z r).
Proof.
intros M At Ry Ty(Cb&Co&SrcP&Own&Iv&Lnk)Run.
pose proof(YJ _ _(proj1 M)_ _ At)as Cx.
destruct storage_declarations as(_&Eo&Eb).
destruct(Yf2I _ x y z(YR3 owns bs ts arr)ret Cx Ry)as(o&b&w&Fw&h' &o' &ot&Src' &bw' &ow' &Tw&_&Cbw&_&_&_&Ownw&_&Lnkw);[|exact Run|].
- intros o b Ro Rb.
destruct(load_word y _ o ltac:(rewrite<-Eo;exact Ro))as(ow2& ->).
destruct(load_word y _ b ltac:(rewrite<-Eb;exact Rb))as(bw2& ->).
pose proof Ty as(_&_&_&Gb&Gt&_).
pose proof(Yf2J y _ bs bw2 Gb ltac:(rewrite<-Eb;exact Rb))as Cb2.
pose proof(Yf2J y _ ts ow2 Gt ltac:(rewrite<-Eo;exact Ro))as Co2.
rewrite Cb in Cb2;injection Cb2 as<-;rewrite Co in Co2;injection Co2 as<-.
split.
+exists y;split;[reflexivity|].
exists h,old,others,Src,bw,ow;exact(conj Ty(conj eq_refl(conj Cb(conj eq_refl(conj Co(conj SrcP(conj Own(conj Iv Lnk)))))))).
+intros s t r Rs Lo Lb E N Inv.
refine(Yf2V _ x owns bs ts arr _ _ Cx _ s t r Rs Lo Lb E N Inv).
intros u v r' flag key src Ru.
exact(Yf2e initial owns bs ts arr _ _ M(miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(reached_trans _ _ _ _ _ _ At Ru)).
- destruct(Yf2T w z Fw)as(Dz&Mz).
assert(Bz:be z=be w)by exact(eq_sym(f_equal(@be 64 F)Fw)).
pose proof Tw as(_&_&_&_&_&_&_&ReadyW&_).
exists h',o',ot,Src',bw',ow';split;[exact(Yf2j w z h' owns bs ts arr o' ot Fw Tw)|split].
{ unfold Yj;rewrite Mz;exact Cbw. }
split.
{ apply(YWW z _ _(fun v=>YID w h' ot v/\~Src' v/\v<>ow'));[|exact(Yf2g w z _ _ _ Dz Mz Ownw)].
intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;exact(conj Iq(conj Aq(conj Bq(ready_frame w z h' q(eq_sym Fw)Rq)))). }
intros r Ir Ar;apply(YZH w z h' r(ReadyW r Ir)(Lnkw r Ir Ar)Dz Bz).
intros c n a _ _;exact(Mz a).
Qed.
Theorem YhU8 {F}(initial x y:state 64 F)hp owns bs ts arr old others Src bw ow:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route Yew6(Yh guestFn_merge_tx_into_block)x Ywx y ->Yh1 x hp owns bs ts arr old others ->YUB x hp old others Src bs ts bw ow ->forall z ret,evaluate(Ywx,y)=(Some(panSem.Return ret),z) ->exists h' old' others' Src' bw' ow',Yh1 z h' owns bs ts arr old' others' /\Yj z bs 32=panSem.Word bw' /\ YhL z bw'(n2w 20*n2w 8)%w(fun v=>YID z h' others' v/\~Src' v/\v<>ow') /\ (forall r,List.In r old' ->Yq r=bw' ->YDS z r).
Proof.
intros M At Route T0 F0 z ret Run.
pose proof At as At0;pose proof(YdG _ _ _ _ _ Route)as Ry.
rewrite installed_union_order in At,Route;cbn[fold_right Y03]in At,Route.
destruct Route as(q1&u1&D1&E1&q2&u2&D2&E2&q3&u3&D3&E3&q4&u4&D4&E4&q5&u5&D5&E5&Q& <-).
cbn[descend]in D1;injection D1 as<-.
destruct(YMZ initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1&R1).
destruct(Yf2q initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)Src bw ow M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T0 F0 R1)as(h1&o1&L1&T1&F1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as<-.
destruct(YMZ initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2&R2).
destruct(Yf2q initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)Src bw ow M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T1 F1 R2)as(h2&o2&L2&T2&F2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as<-.
destruct(YMZ initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3&R3).
destruct(Yf2q initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)Src bw ow M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T2 F2 R3)as(h3&o3&L3&T3&F3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as<-.
destruct(YMZ initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4&R4).
destruct(Yf2q initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)Src bw ow M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T3 F3 R4)as(h4&o4&L4&T4&F4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as<-.
destruct(YMZ initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5&R5).
destruct(Yf2q initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)Src bw ow M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T4 F4 R5)as(h5&o5&L5&T5&F5).
exact(YhU7 initial x u5 z h5 owns bs ts arr o5 others Src bw ow ret M At0 Ry T5 F5 Run).
Qed.
  End Qc5k.
Module Qc5l.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QZ QJ QbX Qab QiG Qay Qg2 QN QT QaX Qw9.
Import finite_map.
Import string.
Import mlstring.
Import Qa7 Qjj Qbk Qay QaT Qau Qg2 QJ Qeg.
Import alignment.
Import Q2q.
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
Import QN QT QaP QhS Qeg QJ Qms Qhi Qgq Qdg Qj0 Qab.
Import alignment.
Import Qh8 QlP QnZ Qn0 QZ.
Import Qp2 Q0a QZO QaN7 Qnk Qj0 QRM Qo9 Qa0 Qa7 Qau Qbk QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QwS Qg2 Qay.
Import Qb9M Qxr Qc5j.
Import QMW Qb9Q Qc5k Qvp Qb8e Qdg.
  Theorem YhU9 {F}(s:state 64 F)hp owns bs tx arr old others hp0 outer sources:Yh1 s hp owns bs tx arr old others ->YhW s tx hp0 outer sources -> (forall v,Ygm sources v ->Y3r others v) -> (forall bw,Yj s bs 32=panSem.Word bw ->Yej s bw) ->exists bw,YUB s hp old others(Ygm sources)bs tx bw(Yq outer).
Proof.
intros(_&_&_&_&_&Old&Fresh&Ready&_&ND&_) (_& (_&Slot) &R&Terminals)Members Empty.
destruct(YAg _ _ _ Old(Build_record_table 32 20 24 32)ltac:(cbn;tauto))as(br&InB& (_&B) &_).
change(Yj s bs 32=panSem.Word(Yq br))in B.
destruct(Fresh(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(tr&InT& (_&T) &Width&_).
change(Yj s tx 32=panSem.Word(Yq tr))in T.
change(Yav tr=20)in Width.
rewrite Slot in T;injection T as E.
exists(Yq br);split;[exact B|split;[exact Slot|split]].
- intros v V;pose proof(Members v V)as M;split;[exact M|].
destruct M as(q&I&Addr&W);intro Eq.
assert(Same:q=tr)by(exact(Yf08 _ q tr ND(in_or_app _ _ _(or_intror I)) (in_or_app _ _ _(or_intror InT))(eq_trans Addr(eq_trans Eq E)))).
subst q;lia.
- split.
+exact(proj1(YhU6 s hp br _ _(Ready br InB)(Empty _ B))).
+split.
*exact(Yf2r s hp0 outer sources(proj1 R) (YeGp s hp0 outer sources R Terminals)).
*intros r I Eq;left;rewrite Eq;exact(Empty _ B).
Qed.
End Qc5l.
Module Qc5m.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaP.
Import Qab Qeg QwS Qo9 QaX Qao Qaz.
Lemma YhUA {F}(x z:state 64 F)ret:evaluate(Yh guestFn_merge_tx_into_block,x)=(Some(panSem.Return ret),z) ->exists y,follows_route Yew6(Yh guestFn_merge_tx_into_block)x Ywx y/\ evaluate(Ywx,y)=(Some(panSem.Return ret),z).
Proof.
rewrite installed_union_order;cbn[fold_right Y03];intro Run.
destruct(YdE _ _ _ _ _(Ync(YBt 24)eq_refl)Run)as(u1&U1&R1).
destruct(YdE _ _ _ _ _(Ync(YBt 8)eq_refl)R1)as(u2&U2&R2).
destruct(YdE _ _ _ _ _(Ync(YBt 40)eq_refl)R2)as(u3&U3&R3).
destruct(YdE _ _ _ _ _(Ync(YBt 16)eq_refl)R3)as(u4&U4&R4).
destruct(YdE _ _ _ _ _(Ync(YBt 48)eq_refl)R4)as(u5&U5&R5).
exists u5;split;[|exact R5].
cbn[Yew6 follows_route].
eexists;exists u1;split;[reflexivity|split;[apply seq_right_run;exact U1|]].
eexists;exists u2;split;[reflexivity|split;[apply seq_right_run;exact U2|]].
eexists;exists u3;split;[reflexivity|split;[apply seq_right_run;exact U3|]].
eexists;exists u4;split;[reflexivity|split;[apply seq_right_run;exact U4|]].
eexists;exists u5;split;[reflexivity|split;[apply seq_right_run;exact U5|split;reflexivity]].
Qed.
End Qc5m.
