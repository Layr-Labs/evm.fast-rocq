From Candidate Require Import ProofBatch0070 ProofBatch0036 ProofBatch0021 ProofBatch0029 ProofBatch0054 ProofBatch0055 ProofBatch0067 ProofBatch0006 ProofBatch0000 ProofBatch0002 ProofBatch0024 ProofBatch0012 ProofBatch0007 ProofBatch0077 ProofBatch0074 ProofBatch0057 ProofBatch0011 ProofBatch0069 ProofBatch0076 ProofBatch0047 ProofBatch0079 ProofBatch0072 ProofBatch0080 ProofBatch0114 ProofBatch0105 ProofBatch0103 ProofBatch0104 ProofBatch0112 ProofBatch0040 ProofBatch0068 ProofBatch0023 ProofBatch0071 ProofBatch0013 ProofBatch0078 ProofBatch0003 ProofBatch0093 ProofBatch0062 ProofBatch0063 ProofBatch0056 ProofBatch0034 ProofBatch0039 ProofBatch0001 ProofBatch0053 ProofBatch0051 ProofBatch0044 ProofBatch0046 ProofBatch0052 ProofBatch0049 ProofBatch0018 ProofBatch0075 ProofBatch0020 ProofBatch0060 ProofBatch0059 ProofBatch0065 ProofBatch0009 ProofBatch0113 ProofBatch0088 ProofBatch0089 ProofBatch0073 ProofBatch0014 ProofBatch0085 ProofBatch0095 ProofBatch0090 ProofBatch0061 ProofBatch0037 ProofBatch0035 ProofBatch0010 ProofBatch0038 ProofBatch0032 ProofBatch0026 ProofBatch0019 ProofBatch0111 ProofBatch0058 ProofBatch0092 ProofBatch0091 ProofBatch0025 ProofBatch0087 ProofBatch0083 ProofBatch0081 ProofBatch0097 ProofBatch0045 ProofBatch0098 ProofBatch0094 ProofBatch0096 ProofBatch0100 ProofBatch0102 ProofBatch0086 ProofBatch0084 ProofBatch0066 ProofBatch0082 ProofBatch0064 ProofBatch0004 ProofBatch0101 ProofBatch0022 ProofBatch0043 ProofBatch0005 ProofBatch0107 ProofBatch0099 ProofBatch0109 ProofBatch0108 ProofBatch0110.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem pan_commonProps panProps.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src Require list.
From InitE.Guest Require Ast HostMemory.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
Module Qc9l.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaX QaH Qas Qby Qb5 Qab QJ.
Open Scope N_scope.
Import Qae Qbh Ql7 QaJ Qat Qb5 Qw6 Qlq QqU QtM QB5 QMu Qzj QqW QLj QbpG QeX.
Lemma Yhbd {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X(extra:word 64->N->Prop):Yj t=Yj s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun h a b c=>YlV X s dir packet h a b c/\forall p k,extra p k ->YcP a b c p k) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun h a b c=>YlV X t dir packet h a b c/\forall p k,extra p k ->YcP a b c p k).
Proof.
intros Frame[Tables(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) & ((origin&registry&regions&Before&Accounts&Private) &ix&Named&Width60&Live&Guard) &Protected) &IX)].
assert(Move:forall h reg rs,Ydn s h reg rs ->Ydn t h reg rs).
{ intros h reg rs G;eapply YlZ;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
assert(After:YlV X t dir packet hp parts records zones).
{ split.
- exists origin,registry,regions;split;[exact(Yl0 X origin s t hp registry regions packet Frame Before)|split;[change(YgV(Yj t)hp dir registry regions X);rewrite Frame;exact Accounts|exact Private]].
- exists ix;split;[change(FLOOKUP(globals(Yj t))(Yag true)=Some(ValWord(Yo ix)));rewrite Frame;exact Named|split;[exact Width60|split;[change(YaB(Yj t)hp ix);rewrite Frame;exact Live|exact Guard]]]. }
split.
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yj t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with|- (_/\ YC0 _ _ _ _ _ _) /\ _=>split;[|exact(conj After Protected)]end.
all:try match goal with|- _/\ YC0 _ _ _ _ _ _=>split;[exact Packet|eapply YeZR;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(YuX s t hp dir parts records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yj t));rewrite Frame;assumption end end.
Qed.
Lemma protected_frame {F}(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:Yj t=Yj s ->YOa mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->YOa mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros E(L&w&item&W&Data&Peer&Rt&Reg).
split;[exact L|exists w,item;split;[exact W|split;[exact(YQ0 s t w bs pl msg X item L E Data)|]]].
split.
- intros p k High;destruct(Peer p k High)as(A&B);split.
+intros q l J;apply(A q l);change(YuN(Yj t)sources q l)in J;rewrite E in J;exact J.
+intros h ix Pt Name R.
change(Yn(Yj t)h)in Pt.
change(FLOOKUP(globals(Yj t))(Yag false)=Some(ValWord(Yo ix)))in Name.
change(YaB(Yj t)h ix)in R;rewrite E in Pt,Name,R.
exact(B h ix Pt Name R).
- split;[exact(Ywg s t bs tx msg fence first _ E Rt)|].
exact(Yhbd s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X(YdL msg item)E Reg).
Qed.
End Qc9l.
Module Qc9m.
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
Import QaD QsF QcH Qb5 Qas QeN QeX QiL QZ QT Qag QU Qb3 Qht QzC QCP QKz Qc57 Qc58 QQ Qac Qek QJ Qb6s QB5 Qlq Qb7F Qayi QY QMF Qau Qat QG Qb7S Qc52 Qc56 QaT Qae QbE QayQ Qad.
Import alignment.
Import panLang.
Open Scope N_scope.
  Local Abbreviation Yyc:= (Yh guestFn_add_storage_write).
Local Abbreviation YZj:= (Yh guestFn_remove_storage_write).
Theorem Yhbe {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X(extra:word 64->N->Prop) (wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h a b c=>YlV X u dir packet h a b c/\ forall p l,extra p l ->YcP a b c p l)in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yyc s -> (forall h,Yn s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Tables s ->named_storage_index_covered s X ->YbA s msg ->Yj7 s bs tx msg owns X -> (forall h ix,Yn s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s h ix ->forall b n,YV ix b n ->X b n) -> (forall a,wanted a ->exists b n,X b n/\YD b n a) ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->Ycg 20 X key ->Ycg 32 X slot -> (exists outer,Yl s tx 32=Word outer/\YiB s outer key) ->evaluate(Yyc,s)=(Some(panSem.Return ret),t) -> (forall h p,Yn s h ->Yn t p ->w2n h<=w2n p) /\ (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) /\ (Tables t/\YbA t msg) /\Ymf s t tx wanted.
Proof.
intros owns Tables M Base At Bound EntryTables Coverage Stable Cover Ic Wc Ad Sl Id V Shape(Fit&Q) (_&Qs)KeyOwned Run.
pose proof(YdV s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_&hp&parts0&records0&zones0&old0&fresh0&index0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_) &_) &_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeMK X origin s t hp src R packet dir key slot idx nv ret Before AI Ms Ad Sl Id V Shape Q Fit Qs Run)as(top&rows' &R' &Grow&_&_&After&_).
assert(Words:forall b n a,X b n ->YD b n a ->memory t a=memory s a)by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_&_&_&_&_&H&_);pose proof(proj2 After)as(_&_&_&_&_&P&Al&Lim).
assert(Span:w2n hp<=w2n top<=w2n Yy)by lia.
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof ProofBatch0112.Qc57.add_keys as All;apply List.forallb_forall with(x:=k)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(Yyc,s)(proj1 Ms)AtKey _ _ Run). }
destruct ProofBatch0112.Qc57.storage_add_keeps_true_index as(Checked&AtTrue).
assert(TrueName:=Yao _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
split.
{ intros a b A B;unfold Yn in A,B,H,P;rewrite H in A;rewrite P in B.
injection A as<-;injection B as<-;lia. }
split;[intros[];[exact TrueName|apply Names;cbn;tauto]|].
split;[split|split].
- refine(Yexg s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X _ _ Ms EntryTables H P Al Span Cover _(fun ix=>Ic hp ix H)Names D Byte Words).
intros parts records zones old fresh(((other&registry&regions&Before2&AI2&Sites) &st&Named&Width60&CI) &Protect)Dir B T Group Sep.
destruct KeyOwned as(outer&SlotField&Indexed).
set(spec:=Build_record_table 32 20 24 8).
destruct(Ybv s tx _ _ spec T ltac:(right;right;right;left;reflexivity))as(xs&peer&ys&Eq& (_&Field) &Width&Stride).
change(Yl s tx 32=Word(Yo peer))in Field;rewrite SlotField in Field;injection Field as ->.
assert(Member:List.In peer fresh)by(rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group peer(in_or_app _ _ _(or_intror Member))))as Ready.
destruct(YeGh s hp peer key Ready Indexed)as(_&Read).
change(Yaw peer=20)in Width;rewrite Width in Read.
assert(Qc:forall a,YcI key 20 a ->exists b n,parts b n/\YD b n a).
{ intros a A;destruct(Read a A)as(b&k&Seg&Cell);destruct(Sep peer(in_or_app _ _ _(or_intror Member))b k Seg)as((p&len&Known&Low&High) &_).
exists p,len;split;[exact Known|unfold YD in*;lia]. }
destruct(Yey0 X initial other s t hp registry regions packet dir key slot idx nv ret parts records zones M Base At Before2 AI2 Dir Ad Sl Id V Shape Fit Q Qc Qs Sites Run)as(h&more&rs&zs&reg' &owners' &Le&Step&End&Sep' &Live&Owner).
pose proof(proj1 End)as Ph;unfold Yn in Ph,P;rewrite P in Ph;injection Ph as<-.
exists more,rs,zs;split;[exact Step|split;[exact End|split;[split;[exists other,owners',reg';auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(YhTZ s t hp top parts records zones more rs zs st X CI(Coverage hp st H Named(proj1 CI))Step(proj1 Span)D Byte Words)]]]|]]].
intros p l J;exact(Y1i _ _ _ _ _ _ _ _ _(Protect p l J)(Bound hp H p l J)Step).
- exact(YexM s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names(Yag false)ltac:(cbn;tauto))D Byte Cover(fun ix=>Ic hp ix H)Words).
- exact(YexL s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
Qed.
Theorem Yhbf {F}(initial scan s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X(extra:word 64->N->Prop) (wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h a b c=>YlV X u dir packet h a b c/\ forall p l,extra p l ->YcP a b c p l)in mapped initial ->reached QG.entry_call initial Ybf scan ->reached Ybf scan YZj s -> (forall h,Yn s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Tables s ->named_storage_index_covered s X ->YbA s msg ->Yj7 s bs tx msg owns X -> (forall h ix,Yn s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s h ix ->forall b n,YV ix b n ->X b n) -> (forall a,wanted a ->exists b n,X b n/\YD b n a) ->evaluate(YZj,s)=(Some(panSem.Return ret),t) -> (forall h p,Yn s h ->Yn t p ->w2n h<=w2n p) /\ (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) /\ (Tables t/\YbA t msg) /\Ymf s t tx wanted.
Proof.
intros owns Tables M Root At Bound EntryTables Coverage Stable Cover Ic Wc Run.
destruct(YeNW initial scan s(proj1 M)Root At)as(caller&key&slot&idx&_&_&_&Ad&Sl&Id&_).
pose proof(YdV s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_&hp&parts0&records0&zones0&old0&fresh0&index0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_) &_) &_).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Ms.
destruct(YeMB X origin s t hp src R packet dir key slot idx ret Before AI Ms Ad Sl Id Run)as(After&_).
assert(Words:forall b n a,X b n ->YD b n a ->memory t a=memory s a)by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_&_&_&_&_&H&_);pose proof(proj2 After)as(_&_&_&_&_&P&Al&Lim).
assert(Span:w2n hp<=w2n hp<=w2n Yy)by lia.
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof ProofBatch0112.Qc58.removal_keys as All;apply List.forallb_forall with(x:=k)in All;[|cbn[List.In]in In|- *;clear -In;tauto].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(YZj,s)(proj1 Ms)AtKey _ _ Run). }
destruct ProofBatch0112.Qc58.storage_remove_keeps_true_index as(Checked&AtTrue).
assert(TrueName:=Yao _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
split.
{ intros a b A B;unfold Yn in A,B,H,P;rewrite H in A;rewrite P in B.
injection A as<-;injection B as<-;lia. }
split;[intros[];[exact TrueName|apply Names;cbn;tauto]|].
split;[split|split].
- refine(Yexg s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X _ _ Ms EntryTables H P Al Span Cover _(fun ix=>Ic hp ix H)Names D Byte Words).
intros parts records zones old fresh(((other&registry&regions&Before2&AI2&Sites) &st&Named&Width60&CI) &Protect)Dir B T Group Sep.
destruct(YhTX X other s t hp registry regions packet dir parts records zones key slot idx ret Before2 AI2 Sites Dir Ms Ad Sl Id(Names(strlit "bal_accounts")ltac:(cbn;tauto))Run)as(End&Live&Owner).
exists parts,records,zones;split;[apply Y7t|split;[exact End|split;[split;[exists other,registry,regions;auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(YhTZ s t hp hp parts records zones parts records zones st X CI(Coverage hp st H Named(proj1 CI)) (Y7t _ _ _ _) (N.le_refl _)D Byte Words)]]]|exact Protect]]].
- exact(YexM s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X Ts Stable H(proj1 Span)(Names(Yag false)ltac:(cbn;tauto))D Byte Cover(fun ix=>Ic hp ix H)Words).
- exact(YexL s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
Qed.
End Qc9m.
Module Qc9n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD QqW Qzj Qb5 Qas QeX Qb3 Qya QB5 Qlq QaR Qat Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import QMu QeK QWs Q0l QcC QvS QlC QaJ.
Lemma Yhbg {F}(s t:state 64 F)bs tx msg fence first buf arr owns X extra:Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns ->Y7 s bs tx msg fence first extra ->Yc3 s bs tx buf arr msg owns X -> (forall h p,Yn s h ->Yn t p ->w2n h<=w2n p) ->memaddrs t=memaddrs s ->be t=be s ->Ycf X s t ->Y7 t bs tx msg fence first extra.
Proof.
intros R T Ex(_&_&_&_&Cover)Grow D B Keep.
pose proof R as(h&_&_&_&H&_&_&_&_&_&_&_&Bs&Ts&_).
destruct T as(p&_&_&_&P&A&Cap&_&_&_&_&_&Bt&Tt&_).
pose proof(YHp s bs tx msg fence first owns(fun _ _=>False)extra(YeA s bs tx msg fence first(fun p k=>owns p k \/False)_ R ltac:(intros u k[J|[]];exact J))Ex)as Joint.
destruct(YBr s bs tx msg fence first h _ Joint H)as(os&fs&ws&Bl&Tr&Warm&Gr&Recover).
refine(YeA t bs tx msg fence first extra _(Recover t p P A(conj(Grow _ _ H P)Cap) (eq_trans Bt(eq_sym Bs))(eq_trans Tt(eq_sym Ts))D B _) (fun _ _ J=>or_intror(or_intror J))).
intros a C.
assert(G:Ydn s h owns(List.app(List.app os fs)ws)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Rd&Sep).
split;[exact Rd|intros u k b n J;exact(Sep u k b n(or_introl J))]. }
destruct(Cover h os fs ws H Bl Tr Warm G a C)as(b&l&J&Within);exact(Keep b l a J Within).
Qed.
Lemma Yhbh {F}(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u extra=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra in YOa mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->Yj9 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yc3 s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 -> (forall h p,Yn s h ->Yn t p ->w2n h<=w2n p) ->memaddrs t=memaddrs s ->be t=be s ->Ycf X s t -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) -> (forall extra:word 64->N->Prop,(forall h,Yn s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Reg s(fun h a b c=>YlV X s dir packet h a b c/\ forall p k,extra p k ->YcP a b c p k) ->Reg t(fun h a b c=>YlV X t dir packet h a b c/\ forall p k,extra p k ->YcP a b c p k)) ->YOa mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Reg(L&w&item&W&Data&Peer&Rt&C) (Initial&Cov&_)Work Order Grow D B Keep Name Post.
assert(Bounds:forall h,Yn s h ->forall p l,YdL msg item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yn in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
pose proof(Post _ Bounds C)as Next.
split;[exact L|exists w,item;split;[exact W|split]].
- exact(Yh2A s t w bs pl msg tx buf arr owns X item Order L D B Keep Work Data).
- split;[|exact(conj(Yhbg s t bs tx msg fence first buf arr owns X _(proj1 Initial)(proj1 Next)Rt Work Grow D B Keep)Next)].
destruct Initial as(_&hp&parts&records&zones&old&fresh&ix&H&_&_&_&_&_&_&Nm&_&_&Ready&_&_&_&_&_&_& (_&_&st&Nx&_&Rst&_) &_).
intros p k High;destruct(Peer p k High)as(Away&Accounts);split.
+intros q l[I|(top&r&P&N0&R&S)];[exact(Away q l(or_introl I))|].
rewrite Name,Nx in N0;injection N0 as Eq.
assert(r=st)by(apply(YIe s t hp top st r(YaQ s hp st Rst)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;apply Away;right;exists hp,st;auto.
+intros top r P N0 R;rewrite Name,Nm in N0;injection N0 as Eq.
destruct Work as(_&_&_&Index&_).
assert(r=ix)by(apply(YIe s t hp top ix r(YaQ s hp ix Ready)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Index hp ix H Ready(or_intror Nm)_ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(Accounts hp ix H Nm Ready).
Qed.
End Qc9n.
Module Qc9o.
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
Import alignment.
Import panLang.
Import QaD Qzj QMu Qc9n Qb5 Qas QeX Qb3 Qya QB5 Qlq QvS QlC Qae.
Open Scope N_scope.
Definition Yhbi {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:=forall mid sources,YOa mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->YOa mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Lemma Yhbj {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u(extra:word 64->N->Prop)=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h a b c=>YlV X u dir packet h a b c/\ forall p k,extra p k ->YcP a b c p k)in Yj9 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yc3 s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->memaddrs t=memaddrs s ->be t=be s ->Ycf X s t -> (forall extra:word 64->N->Prop,(forall h,Yn s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Reg s extra -> (forall h p,Yn s h ->Yn t p ->w2n h<=w2n p) /\ (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) /\ Reg t extra) ->Yhbi s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X.
Proof.
intros owns Reg Loop Work Order D B Kept Step mid sources Payload.
pose proof Payload as(_&ws&item&_&_&_&Rt&C).
assert(Bounds:forall h,Yn s h ->forall p l,YdL msg item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yn in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
destruct(Step _ Bounds C)as(Grow&Name&_).
exact(Yhbh mid s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources Payload Loop Work Order Grow D B Kept Name(fun e H R=>proj2(proj2(Step e H R)))).
Qed.
End Qc9o.
Module Qc9p.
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
Import QaD Qc9m Qc9o Qb5 Qas Qki QayN QeN QZ QT Qag QU Qb3 Qht QzC Qb6r QKz Qc57 Qc58 Qc59 Qya Qboq QQ Qek Qaf QJ Qab Qfc Qayi QY QN QG QvS QayO Qayc QlC Qc5A QbqJ Qc5C Qc5B QuN Qc5D Qgc.
Import alignment.
Import panLang.
Open Scope N_scope.
Theorem Yhbk {F}(initial scan last baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv(Carry:(word 64->N->Prop)->state 64 F->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Carry X u) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in(forall X u v,Yj v=Yj u ->Carry X u ->Carry X v) -> (forall X u v,memaddrs v=memaddrs u ->be v=be u ->Ycf X u v ->Tables X u ->Tables X v ->Yc3 u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->Yhbi u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Ybf scan ->Inv scan ->w2n bs<=w2n arr+128 ->(forall a,wanted a ->Yew owns lo bs arr buf a) -> (forall inner x s X key slot,reached Ybf scan YgN inner ->Inv inner ->reached YgN inner Yg6 x ->Inv x ->reached Yg6 x(Yh guestFn_add_storage_write)s ->Inv s ->Tables X s ->Carry X s ->Yc3 s bs tx buf arr msg owns X ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ycg 32 X slot) -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached Ybf scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->Ynr s tx a) ->Inv t) ->evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index Run.
assert(Frames:forall u v,Yj v=Yj u ->Inv u ->Inv v).
{ intros u v E(((X&Ts&Work&Extra) &Sep) &Obs&Snap);split;[split|].
- exists X;split;[exact(YYZ u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(Yvh u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(YmU u v msg E Sep).
- exact(conj(YtY baseline u v tx wanted Obs(YDd u v tx wanted E))(YER scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yj(Yj u)=Yj u)by(intros[];reflexivity).
pose proof AtStart as(((X0&T0&_) &_) &_).
pose proof(proj1(proj1 T0))as Runtime.
assert(Calls:forall inner,reached Ybf scan YgN inner ->Inv(Yj inner) ->YHg YgN inner Inv YgN).
{ intros inner Inner StartInner.
destruct(Frames(Yj inner)inner(eq_sym(Id inner))StartInner)as(_&_&SInner).
destruct(Yh3M initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected&Field&SelectedKey).
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as InnerRoot.
apply(YhTj inner Inv(YN _ _(proj1 M)_ _ InnerRoot));intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Pin;pose proof(reached_trans _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(reached_trans _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yj s)s(eq_sym(Id s))Pin)as Live.
unfold Ysy,YeMC in Allow;cbn[existsb]in Allow.
pose proof Live as(((X&Ts&Work&Extra) &Sep) &Obs&Snap).
pose proof(Yh3L scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Live).
intros a Arg;unfold lookup_code in Look;destruct Qayc.storage_index_caller_checked as(_&_&_&_&_&Decl).
rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YhTg initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as<-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct QayO.add_decl as(ps&sh&Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YeNQ initial scan s(proj1 M)Root R)as(caller&key&slot&idx&nv&_&_&_&A&K&I&V&Shape&_).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(YhTh initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as<-.
rename selected into key;destruct CurrentKey as(outer&SlotField&Indexed).
pose proof(YhTe s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yl s tx 32=Word outer/\YiB s outer key)by(exists outer;auto).
destruct(YhTc initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(reached_trans _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc57.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yao _ _ Checked(_,s)(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:Yhbi s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(Yhbj s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhbe initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more(fun _=>False)M Base(reached_trans _ _ _ _ _ _ Root R)Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)A K I V Shape Q Qs O E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(YtY baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YIT scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps&sh&Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YhTd initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc58.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yao _ _ Checked(_,s)(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:Yhbi s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(Yhbj s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhbf initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more(fun _=>False)M Root R Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(YtY baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YIT scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yj last)last(eq_sym(Id last))).
exact(YhTf initial scan Inv(proj1 M)Root Calls scan last _(reached_root _ _)Run Logic.I(Frames scan _(Id scan)AtStart)).
Qed.
End Qc9p.
Module Qc9q.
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
Import Qbm Qas QeN QZ Qaa Qgo QeR QJ QcF QMF QaR Qau Qat QlC QaT Qae QbE Qfu QcU.
Open Scope N_scope.
Import alignment.
Import panLang.
Lemma Yhbl {F}(s t:state 64 F)bs tx msg fence first owns X:Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns ->Yj7 s bs tx msg owns X ->Ycf X s t ->memaddrs t=memaddrs s ->be t=be s ->YcB s bs ->YcB t bs.
Proof.
intros(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&Block&Tx&Warm&Group&_) (top&os2&fs2&ws2&Top&_&_&_&_&_&_&_&_&_&Block2&_&_&Group2&_)Cover Keep Dom Byte R.
assert(Frame:forall a,Yi1 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Block Tx Warm Group a C)as(p&k&A&S);exact(Keep p k a A S). }
destruct R as(h&item&P0& (D&Cell) &R&W).
unfold Yn in H,P0;rewrite H in P0;injection P0 as<-.
assert(In:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ _ Block In)as(pre&q&post&ListEq&Sq&_).
assert(Member:List.In q os)by(rewrite ListEq;apply in_elt).
assert(I:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Group q I)as(Ready&Apart).
assert(E:item=q).
{ apply(Yba s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaL record_offset]in Q;congruence. }
subst item.
assert(Slot:Yl t bs 72=Word(Yo q)).
{ unfold Yl;rewrite Frame;[exact Cell|left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Rt:YaT t hp q).
{ apply(Yfc s t hp q R Dom Byte).
intros b len x Seg C;apply Frame;right;right;right;exists q,b,len;auto. }
destruct(Ybv t bs _ _ _ Block2 In)as(xs&q2&ys&Eq& (_&V) &_).
assert(J:List.In q2((os2++fs2)++ws2))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group2 q2 J))as Ready2.
assert(q=q2)by(apply(Yba t hp top q q2(proj1 Rt)Ready2);cbn[YaL record_offset]in V;congruence).
subst q2;exists top,q;split;[exact Top|split;[split;[now rewrite Dom|exact Slot]|exact(conj(conj Ready2(proj2 Rt))W)]].
Qed.
End Qc9q.
Module Qc9r.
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
Import QaD QSi QF5 Qc9l QMu Qc9p Qc4w Qas QB8 QeN QT QU Qb3 Qaa QH9 Qht QzC Qc4x Qya Qboq QQ QnJ Qc5T QJ Qlq QN Qau QG Qc5p Qaz QvS Qc5F Qyq Qtz Qr3 QuN Qc5W QuJ.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Qc9q Qgo.
Theorem Yhbm(initial scan last baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv hp outer sources(wlo:N):let Carry:=fun X u=>Yhf u hp sources X/\Yll u bs bo buf(Yc9 sources) /\YX4 u bs tx sources/\(YbF scan msg ->YlA u msg) /\YOa scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Carry X u) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Ybf scan ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp outer sources ->88<=w2n(YE bs) ->w2n bo+88<=w2n arr -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached Ybf scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->Ynr s tx a) ->Inv t) ->evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index Run.
refine(Yhbk initial scan last baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv Carry _ _ M Base Root Start Order Selected _ Index Run).
- intros X u v E(R&P&St&Hdr&Payload&Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YTC u v hp sources X E R)|split;[exact(YWN u v bs bo buf _ E P)|split;[exact(YhUe u v bs tx sources E St)|]]].
split;[intro Seed;exact(Yh4f u v msg E(Hdr Seed))|split;[exact(protected_frame scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources E Payload)|split;[intro I;exact(Yov u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YKS u v bs tx buf arr E Q)|split;[exact(YqR u v bs _ E Rw)|split]].
+intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R&P&St&Hdr&Payload&Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YgI3 u v hp sources X R D B W)|split].
+refine(YhTS u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row&Member&Width&Seg);exact(proj2(R row Member Width)b len Seg).
+split;[exact(YhUd u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)|].
split;[intro Seed;exact(Yh4i u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(Effect scan sources Payload)|]].
split;[intro I;exact(Yhbl u v bs tx msg fence first owns X(proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work))))W D B(Link I))|].
split;[|intros a Ca;rewrite(YhU4 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(Yf0I u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_&_&Prefix&_&_).
split;[exact(YhU3 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
*intros y G Ly Ky;unfold YD in G.
rewrite(W _ _ y Prefix ltac:(unfold YD;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YD;lia)Ly Ky).
*intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YD;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0&T0&_) &_) &_).
destruct Ii as(_&_&Snapshot).
destruct Ix as(((Xi&Ti&Wi&RowsI&_) &_) &_).
apply(YhTn initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
+intros row In Width Local;exact(proj1(RowsI row In Width)).
+intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part)W).
Qed.
End Qc9r.
Module Qc9s.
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
Import alignment.
Import Base.
Import words alignment.
Import QaD Qbm Qb5 QzS Qev Qas QZ QT QU Qbow Qb3 Qan Qaa Qgo Qht QbpE QbpG Qboq QHT QasU Qai QbO QJ QcF QB5 QfO Qlq QY QMF QaR QOH Qau Qat QG QvS QlC Qbp9 QaT Qae QbE.
Open Scope N_scope.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
  Theorem Yhbn input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret(wanted:word 64->Prop)X scope:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X en dir packet) ->Yc3 en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->YbA en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YD b n a) -> (forall h,Yn en h ->w2n bo+72<=w2n h) -> (forall hp st,Yn en hp ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo st)) ->YaB en hp st ->w2n bs<=w2n(Yo st)) ->Yru en bs -> (forall h st,Yn en h ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo st)) ->YaB en h st ->forall b len,YV st b len ->X b len) -> (forall addr,Ya en(strlit "addr")addr ->Ynr en tx addr) ->YP5 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Y7 t bs tx msg fence first owns ->YcB en bs ->YcB t bs.
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room HeaderFloor Separation Covers ArgKey Sites Run Cut End Index.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(YVS en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin&registry&R&ks&ns&ord&half&parts&records&zones&hp&r&ix&Name&Size& (Live&CProt) &H&Group&Priv&Dir&Db&AT&Bind&Ready&W&Str&Bound&Buffer&Apart&Ret&RowLow&PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr&slot&ws&item&A&S&Suffix&Alloc&CacheSites&WsLow&WC& (HeadEnd&CacheSeg) &Peer&InitialCache&PI).
pose proof(ArgKey addr A)as Key.
assert(SepBuf:forall b n,YFN bs r b n ->YU b n buf 64).
{ intros b0 size[(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_).
assert(ht=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(Ybv en bs _ _ YaL Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yl en bs 72=Word(Yo q))in Field.
assert(q=r)by(apply(Yba en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J)buf 64 b0 size Scratch Seg)as Apart0;unfold YU in*;lia. }
pose proof(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(proj1 Ts)as(ht&os&fs&ws0&Ptr&Pal&Lim&BL&TL&MF&Fst&Limit&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Index as(h0&old&Ph& (_&Field) &Link&_).
unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
assert(old=r)by(apply(Yba en hp hp old r(proj1 Link)(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence).
subst old.
set(Tables:=fun u:state 64 HostMemory.HostMemory=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
assert(Getter:forall g z v,reached index_body en(YVm true)g ->Ya g(strlit "addr")addr ->Tables g ->YbA g msg ->Ynr g tx addr ->evaluate(YVm true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg(outer&SlotField&Indexed)Get Time.
exact(proj1(proj1(Yh0U input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg SlotField Indexed Owned(fun u h Site=>Suffix u h(reached_trans _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en(YhT true)pre ->Tables pre ->Yn pre h ->exists Z,(forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n h) /\(forall b n,Z b n ->YU b n buf 64) /\Yz7 pre h buf Z/\Y7 pre bs tx msg fence first owns/\Yj7 pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Alloc pre h Site Tb Ph)as(Z&B&Diff0&LiveZ&C&Rest);exists Z;exact(conj B(conj Diff0(conj LiveZ(conj(proj1 Tb)C)))). }
specialize(Room hp H).
destruct(Yh0t input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first bo hp r addr slot ret D Sys At U Pair Ret Link RowLow Room ltac:(lia)H Pal Lim Front Key A KB ltac:(pose proof(w2n_lt hp);lia)SepBuf CacheSites ltac:(lia)ltac:(lia)ltac:(lia)Al BsBuf BufTx Ts Sep S Getter FreshRow Run Cut)as(h&q&P&_&_&Eq&Loc&Lq&Rq&Choice).
pose proof(proj1(proj2 Rq))as Slot.
exists h,q;split;[exact P|split;[exact Slot|split;[exact Lq|]]].
destruct End as(h2&os2&fs2&ws2&H2&_&_&_&_&_&_&_&_&_&Block&_&_&GroupT&_).
destruct(Ybv t bs _ _ YaL Block ltac:(apply in_or_app;right;left;reflexivity))as(xs&q2&ys&E& (_&V) &Width&_).
assert(J:List.In q2((os2++fs2)++ws2))by(apply in_or_app;left;apply in_or_app;left;rewrite E;apply in_elt).
assert(q=q2)by(apply(Yba t h h2 q q2(proj1 Lq)(proj1(proj1 GroupT q2 J)));pose proof(proj2 Slot);cbn[YaL record_offset]in V;congruence).
subst q2;exact Width.
Qed.
End Qc9s.
Module Qc9t.
Import Qb7s QU QF5 QSi QnJ QasG Qboq QB8 QuN Qt5 Qah Qev Qaw Qai Qya.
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
Import Qaz QZ Qan.
Open Scope N_scope.
Import alignment.
Import QcC QcF Qat Qbi QbO Qau QfS Qae QaJ QaD QaT Qa9 QU QY QQ QN QT Qaf QJ QZ QaQ Qb5 QiN QdO Qbm Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QU Qaa QiN QQ QbO Qab QJ QaJ QN Qau Qae.
Open Scope N_scope.
Import Qbi Qbm Qa9 QlC QG.
Import Qb3 QaD ProtectedGlobal Qaa QzC Qht.
Import panLang.
Import QaQ QG Qlq QzC Qht QeN Qas QvS QbpG QaU Qb7s.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qr3 Qtz Qlq.
  Import Qc5S Qc5U Qc5W Qc5V QH9 QuJ Qaz QlC QbpF Qyq QayT QbpE QhN QqA QbpC.
  Import Qc5p Qc5q Qc9r QMu Qc9s Qgo.
Theorem Yhbo input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv lower hp0 outer sources(wlo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybf scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\YX4 u bs tx sources/\(YbF scan msg ->YlA u msg) /\YOa scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp0 outer sources ->88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) -> (forall s X,reached Ybf scan(Yh guestFn_idx_start_storage)s ->Inv s ->Tables X s ->Yc3 s bs tx buf arr msg owns X ->YOa scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->Ynr s tx addr) ->YP5 start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Tables(Ygb s t X)t ->Yc3 t bs tx buf arr msg owns(Ygb s t X) ->Yhf t hp0 sources(Ygb s t X) ->YOa scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygb s t X)sources) ->evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(Yhbm start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _ Run).
intros vs p ls rt Look s t v Here E Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof Live as(((X&Ts&Work&Rows&G&St&Hdr&Cache&Link& ((Prot&Rws&Wy&W24) &TxS)) &Stable) &Obs&Snap).
assert(KB:FLOOKUP(globals s)Ybm=Some(ValWord buf))by(rewrite(YNy sys s _(YN _ _(proj1 M)_ _ Sys)(reached_trans _ _ _ _ _ _ At Here));exact Key).
pose proof(Sites s X Here Live Ts Work Cache KB KeyAt)as(S&NextData).
destruct Ts as(Reg&Cov&Sep&Header).
assert(Room:forall h,Yn s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_&h0&parts&records&zones&old&fresh&ix&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
unfold Yn in Ptr,P;rewrite P in Ptr;injection Ptr as<-;lia. }
pose proof(YaP _ _ _ _ Here)as Time;rewrite Run,E in Time;cbn[snd]in Time.
pose proof(proj1(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold YbE;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Yh16 s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)as(hu&os0&r72&fs&Hu&B0&B72&Tr&Rd&TxHu&Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YE bs/\len=Yds(YE bs)arr).
set(extra:=fun b len=>(Yc9 sources b len \/YQ5 bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaU s bs)(block_rows++[YaL])(os0++[r72]))by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybl s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->YaB s hu r).
{ pose proof(proj2(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq&parts0&records0&zones0&old0&fresh0&ix0&Hq&_&Bp&_&Gp&StrongP&_).
assert(Ehq:hq=hu)by(unfold Yn in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(Yif s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yn s hp ->Ypu s hp bo bo bs r ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB s hp ix -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,extra b len ->YU b len buf 64) /\Yau extra r/\Yau extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1&A1&R1&I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2&A2&R2&I2).
assert(Ehp:hp=hu)by(unfold Yn in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Yba s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_& (_&S1) &_);destruct B72 as((_&S2) &_);change(Yl s bs 72=Word(Yo r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Yds;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Yds;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1&_).
pose proof(ready_segments_above s hu ix Ready c w Sg)as Up;left;unfold Yds;lia. }
destruct(Yh18 input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(YuN s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[left;left;exact C0|right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|right;left;exact C0]))S E ltac:(lia))as((Wt&Post) &StableT&Observed&Outer&Kept&NewGeometry&Moved&Row72&MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(YgI4 s t hp0 sources X(Ygb s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(Yh0x t bs bo buf extra(Yc9 sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Yh14 s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YE bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YD,Yds;lia. }
assert(WyT:forall y:word 64,YD(YE bs)(w2n bo-w2n(YE bs))y ->wlo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YD in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YD;lia)Ly Ky). }
assert(W24T:forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YD tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow&MovedIx).
assert(KeepStart:Ycf(YQ5 bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YVS t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ygb s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&NameT&SizeT& (LiveT&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_&_).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_&_&ApRow&_).
assert(Bt:List.Forall2(YaU t bs)block_rows os0).
{ apply(Y6r s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yh12);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybl t hpt r).
{ intros r I;apply(Yh13 s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:Ye3 t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1&o2&B1' &B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(YtW t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaQ t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Yba t hp' hpt r' row(YaQ t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaQ t hpt row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yl t bs 72=Word(Yo r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(StT:YX4 t bs tx sources).
{ refine(YhUc s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:YbF scan msg ->YlA t msg).
{ intro Seed.
refine(Yh20 s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0&oss&fss&wss&PtrR&_&_&_&_&_&MFR&FHR&_).
apply(Yh4h s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:YcB bentry bs ->YcB t bs).
{ intro InitialIndex.
pose proof(Yhbn input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YuN s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _(Ygb s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj StT(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(YtY baseline s t tx wanted Obs Observed)(YIT scan s t _ _ tx Snap E Outer))).
Qed.
End Qc9t.
Module Qc9u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QqW Qzj Qbpj Qbq7 QMu QeN Qag Qya QJ Qab QaR QN Qau Qo3 Qcv.
Open Scope N_scope.
Import Ast.
Local Opaque guestAst Yi.
  Lemma Yhbp {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Yj9 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->forall b len,X b len ->YU b len packet 96.
Proof.
intros((_&hp&parts&records&zones&old&fresh&index&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&registry&regions&Inv&_) &_)) &_) &_)b len J.
destruct Inv as((_&Sep&_) &_&_&_&_&Out&_).
exact(proj1(proj2(proj2(proj2(Sep b len J))))packet 96 Out).
Qed.
Definition Yhbq {F}(mid s:state 64 F)bs pl tx msg fence first X:=88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\ YhF s ws bs pl msg X item/\ Y7 s bs tx msg fence first(YdL msg item).
Import Qr3.
Definition Yhbr(X:word 64->N->Prop)sources(p:word 64)k:=X p k/\forall q l,Yc9 sources q l ->YU q l p k.
Lemma Yhbs {F}(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:YOa mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->Yhbq mid s bs pl tx msg fence first(Yhbr X sources).
Proof.
intros(L&ws&item&W&Data&Peer&Rt&_).
split;[exact L|exists ws,item;split;[exact W|split;[|exact Rt]]].
refine(Yxv s ws bs pl msg X _ item Data _).
intros p k High J;split;[exact J|].
intros q l S;exact(proj1(Peer p k High)q l(or_introl S)).
Qed.
Lemma Yhbt {F}(b mid s final:state 64 F)bs pl tx msg fence first X:code b=Yi ->reached Ybb b Ybf mid ->evaluate(Ybb,b)=(None,final) ->Yj final=Yj s ->Yhbq mid s bs pl tx msg fence first X ->Yh2t final bs pl tx msg fence first X.
Proof.
intros C At Run E(L&ws&item&W&Data&Rt).
apply(Yh2w s final bs pl tx msg fence first X E).
split;[exact L|exists ws,item;split;[|exact(conj Data Rt)]].
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)Ybb b _ _ C ltac:(vm_compute;reflexivity)At))in W.
rewrite<-(f_equal(@globals 64 F)E:globals final=globals s).
rewrite(Yao _ _(proj1 decoder_keeps_ws)(Ybb,b)C ltac:(vm_compute;reflexivity)_ _ Run);exact W.
Qed.
End Qc9u.
Module Qc9v.
Import QpH QJK Qbq7 QeK Qbq6 Qaa QlC Qb7s Qboq Qev QU QF5 QSi QnJ QvS QVC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7I QQ QG QY Qab Qac QT QJ Qr5 Qb9 Qaz Qef Qba Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4W Qb7k QaD Qas Qb3 QU QbU QeN Qcv QfA SiteTracker Qaa QJ.
Import alignment.
Import Qc4X QzC Qht Qboj QTG QauY Qev Qc1 Qan Qai.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4Y Qc4Z.
Import panLang.
Import Qc4a Qf0 Qag QzC QaT.
Local Abbreviation scan_loop:=(While outer_guard YbX).
Import QBZ QKV Qat Qau Qae.
Import Qc4s Qc4t Qyq QCP QvS Qlq.
  Import Qboq QB8 Qc4w QuN Qt5 Qah Qev Qai Qya.
Import list.
Import pan_commonProps.
Import Qaz Qan Qe2 Qat Qau QfS Qae QaD QaT Qa9 QU QY QQ QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import QT QU QiN QQ Qab QJ Qau Qae Qa9 Qayi Qag QlC.
Import Qb3 QaD ProtectedGlobal Qac Qaa.
Import QaQ QG Qht QeN Qas QvS QbpG Qb7s Qyq QbpC Qlq.
Import QH9 QuJ Qaz Qya QzC QuN Qtz Qr3.
Import QB0 Qc5o QB8 Qat.
  Import Qc99 QMu QbqN QVt Qc9t Qo3.
  Import Qc5p Qc40 Qyg Qb9j Qgo Qc9u QmH Q4x QSi.
Theorem Yhbu input ctxt s0 k out(sys:state 64 HostMemory.HostMemory)en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)hp0 outer sources(len0:N):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaY en ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->w2n bs+80<=w2n(YE bs) ->w2n bo+72<=floor ->YvI b bs ->Yhu b tx hp0 outer sources ->Yhf b hp0 sources seed -> (forall p k,Yc9 sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) ->YbF b msg ->w2n msg+176<=w2n fence+len0 ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0(Yc9 sources) ->Yh2u b fence ->(forall hp,Yn b hp ->w2n hp<=w2n fence+len0) -> (wanted(pl+n2w 48)%w/\ Yh2t b bs pl tx msg fence first seed/\ forall(_:exists v,YgF sources v),YhZZ b bs pl msg sources/\ forall mid,reached Ybb b Ybf mid ->let Loop:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\Yjp u bs tx buf arr) /\YbA u msg) /\Ymf b u tx wanted/\YjN mid u tx in(forall s X,reached Ybf mid(Yh guestFn_idx_start_storage)s ->Done s ->YlA s msg ->Loop X s ->Yc3 s bs tx buf arr msg owns X ->YOa mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->Ynr s tx addr) ->YP5 start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Loop(Ygb s t X)t ->Yc3 t bs tx buf arr msg owns(Ygb s t X) ->Yhf t hp0 sources(Ygb s t X) ->YOa mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygb s t X)sources)) ->evaluate(Ybb,b)=(None,final) -> (exists Z,Yj9 final bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\ Yh2t final bs pl tx msg fence first(Yhbr Z sources) /\ Yhf final hp0 sources Z/\Yhu final tx hp0 outer sources/\ Yc3 final bs tx buf arr msg owns Z/\YX4 final bs tx sources/\ Yll final bs bo buf(Yc9 sources)) /\ (YcB b bs ->YcB final bs) /\YnK b bs bo arr tx buf lo final/\(forall a,YD tx 72 a ->memory final a=memory b a) /\Ymf b final tx wanted/\YkY final dir/\YlA final msg/\Yhat final bs.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor Emp Dir0 Rows0 Inside Warm Fit Seed Ceiling Limit0(WantedPl&InitCache&Sites0)Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
set(Need:=fun a=>wanted a \/ (lo<=w2n a/\Yh2q pl bs a)).
assert(Sp:104<=lo)by(unfold lo;change(w2n YG)with 2701132496;lia).
assert(RangeN:forall a,Need a ->104<=w2n a/\w2n a+8<=floor).
{ intros a[W|(L0&_&E)];[exact(Range a W)|lia]. }
assert(SelN:forall a,Need a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a).
{ intros a[W|(L0&_&E)];[exact(Selected a W)|left;lia]. }
assert(WordsN:forall a,Need a ->Yew owns lo bs arr buf a).
{ intros a[W|(L0&E)];[exact(Words a W)|].
exact(Yh2r bs pl rows n bo arr tx log buf fence first packet stop lo a ltac:(lia)L0 ltac:(lia)E). }
destruct(Yh2v b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first len0 seed(Yc9 sources)True Seed Ceiling Limit0(fun _=>InitCache))as(Extra&Joined&InsideEx&Bind).
set(AllParts:=fun p k=>Yc9 sources p k \/Extra p k).
assert(AllInside:forall p k,AllParts p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0).
{ intros p k0[J|J];[exact(Inside p k0 J)|exact(InsideEx p k0 J)]. }
destruct(YhUZ input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib Need seed len0 AllParts D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend RangeN SelN Msg Init KB Nib L F I Before Hi Align Stable WordsN U P Cut Cb Rb BoArr88 ArrBuf ArrFloor AllInside Warm Fit Joined Run)as(mid&TailS& (((Facts&Sep) &Dsc&KeepN) &LinkMid&WarmMid&Src&SnapMid&Em&CarryMid&TxMid) &Empty&LastS).
pose proof(fun a(W:wanted a)=>KeepN a(or_introl W))as Keep.
destruct LastS as(endTail&returnTail&Eval&Exit&Clock).
destruct Facts as(Y&Ext& (RegisteredMid&NamedSpan&SepMid&ReadMid&CoverMid) &WorkMid).
assert(HeadFloor:YWv mid bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(NamedSpan hp ix Pt Named Rd(Yo ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof Src as(Slab&RtAll&KeepAll&Kai).
pose proof(YeA mid bs tx msg fence first(fun p k=>owns p k \/Yc9 sources p k)_ RtAll ltac:(intros p k0[J|J];[now left|right;now left]))as Rt.
assert(Kept:Ycf(Yc9 sources)b mid)by(intros p k0 a J;exact(KeepAll p k0 a(or_introl J))).
pose proof Rt as(_&_&_&_&_&_&_&_&_&_&_&_&_&TsMid&_).
pose proof(YME b mid tx hp0 outer sources Dir0 SnapMid TsMid)as Directory.
pose proof(YgI4 b mid hp0 sources seed Y Rows0(proj1 SnapMid) (proj1(proj2 SnapMid))Ext Kept)as InitialRows.
pose proof(source_peers mid bs tx msg fence first bo buf dir owns(Yc9 sources)Rt NamedSpan Before Hi(fun p l S=>proj1(Inside p l S)))as GeometryMid.
assert(K88:88<=w2n(YE bs))by(unfold lo in L;change(w2n YG)with 2701132496 in L;lia).
pose proof(reached_trans _ _ _ _ _ _ SiteS(reached_trans _ _ _ _ _ _ Build TailS))as ToMid.
pose proof(YhUf mid bs tx msg fence first owns sources Rt(Em Emp))as St.
destruct(Bind Logic.I)as(ws0&item&W0&Data&EqExtra).
pose proof(proj1 InitCache)as Lpl.
assert(Mb:=path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build))).
assert(Input:Ymf b mid tx(Yh2q pl bs)).
{ split;[exact Dsc|].
pose proof(proj1(Words _ WantedPl))as Limit.
rewrite Yq in Limit by(pose proof(w2n_lt bs);lia).
intros a W;apply KeepN;right;split;[destruct W;lia|exact W]. }
assert(RowSeed:YhZZ b bs pl msg sources).
{ destruct(classic(exists v,YgF sources v))as[Used|NoneUsed].
- exact(proj1(Sites0 Used)).
- intros w q V Name Scan p len High c k0(r&Ir&Width&Seg).
exfalso;apply NoneUsed;exists(Yo r),r;exact(conj Ir(conj eq_refl Width)). }
assert(CacheMid:YOa mid mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Y sources).
{ refine(YhZn b mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Y sources item len0 AllParts ws0 seed Src RegisteredMid NamedSpan Hi _ AllInside RowSeed Lpl W0 _ Data Ext(proj1 SnapMid)(proj1(proj2 SnapMid))Input).
- intros p k0 J;right;now rewrite EqExtra.
- rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)Ybb b _ _(proj1 Mb)ltac:(vm_compute;reflexivity)TailS));exact W0.
}
assert(HdrMid:YbF mid msg ->YlA mid msg).
{ destruct Rt as(hM&oM&fM&wM&_&_&_&_&TX&FM&_).
exact(Yh4g mid msg dir buf NamedSpan ltac:(lia)). }
assert(End:exists u Z,YlA u msg/\YOa mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources/\Yj final=Yj u/\ Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\ Yc3 u bs tx buf arr msg owns Z/\Yhf u hp0 sources Z/\ Yll u bs bo buf(Yc9 sources) /\YX4 u bs tx sources/\ (YcB b bs ->YcB u bs) /\YnK b bs bo arr tx buf lo u/\(forall a,YD tx 72 a ->memory u a=memory b a) /\ Ymf b u tx wanted/\YjN mid u tx).
{ destruct(classic(exists v,YgF sources v))as[Used|NoneUsed].
2:{ destruct Directory as(Ts&Slot&Ready&Term).
destruct(Yf3o mid hp0 outer sources(proj1 Ready) (YeHZ mid hp0 outer sources Ready Term))as(count&order&nodes&Count&_&_&Items).
assert(Zero:count=n2w 0).
{ destruct(N.eq_dec(w2n count)0)as[Z|NZ];[rewrite<-(n2w_w2n count),Z;reflexivity|].
destruct(Items(n2w 0)ltac:(change(w2n(n2w 0:word 64))with 0;lia))as(i&v&_&_&V).
exfalso;apply NoneUsed;exists v;exact V. }
subst count.
assert(Short:Ypx mid).
{ exists tx,(Yo outer);exact(conj Ts(conj Slot(proj2 Count))). }
exists mid,Y;split;[exact(HdrMid WarmMid)|split];[exact CacheMid|].
exact(conj(Empty Short)(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor))) (conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj LinkMid(conj CarryMid(conj TxMid(conj(conj Dsc Keep)(YQ7 mid tx))))))))))). }
pose proof(Sites0 Used)as(_&SiteMid).
pose proof(SiteMid mid TailS)as Sites.
assert(AtEnd:=Yhbo input ctxt s0 k sys mid endTail b b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo returnTail lower hp0 outer sources lo D SysR ToMid U P BufKey(conj(conj(ex_intro _ Y(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor)))(conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj HdrMid(conj CacheMid(conj LinkMid(conj CarryMid TxMid))))))))))Sep)(conj(conj Dsc Keep)(YQ7 mid tx)))ltac:(lia)ArrFloor ltac:(unfold sourceBase;change(w2n YG)with 2701132496 in*;unfold lo in L;lia)ltac:(unfold lo in L;lia)ltac:(lia)BoFloor BOend Before Hi Align Words Directory K88 BO BoArr88 ArrBuf BsKey(fun s0' X0 Here Live Ts Work Payload=>Sites s0' X0 Here ltac:(destruct Live as(((X1&T1&W1&R1&G1&_&_&_&_& ((P1&_) &_)) &S1) &O1&N1);exact(conj(conj(ex_intro _ X1(conj T1(conj W1(conj R1(conj G1 P1)))))S1)(conj O1 N1)))ltac:(destruct Live as(((x1&_&_&_&_&_&HM&_) &_) &_);exact(HM WarmMid))Ts Work Payload)Eval ltac:(lia)).
destruct AtEnd as(((Z&Post&Work&RowsDone&GeoDone&StableDone&HeaderEnd&PayloadDone&LinkDone& (CarryDone&TxDone)) &StableZ) &Obs&Snap).
exists endTail,Z;split;[exact(HeaderEnd WarmMid)|split];[exact PayloadDone|].
exact(conj Exit(conj Post(conj Work(conj RowsDone(conj GeoDone(conj StableDone(conj LinkDone(conj CarryDone(conj TxDone(conj Obs Snap)))))))))). }
clear Exit Eval Clock endTail.
destruct End as(endTail&Z&Header&Protected&Exit&Post&Work&RowsDone&GeoDone&StableDone&LinkDone&CarryDone&TxDone&Obs&Snap).
pose proof(YYZ endTail final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z Exit Post)as LF.
pose proof(proj1(YdV final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 LF)))as(hN&osN&fsN&wsN&_&_&_&_&_&_&_&_&_&TsN&_).
pose proof(YER mid endTail final tx Exit Snap)as SnapN.
pose proof(Yhbs mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected)as CacheDone.
pose proof(Yhbt b mid endTail final bs pl tx msg fence first(Yhbr Z sources) (proj1 Mb)TailS Run Exit CacheDone)as FinalCache.
split;[exists Z;split;[exact LF|refine(conj FinalCache _);split;[exact(YTC endTail final hp0 sources Z Exit RowsDone)|split;[exact(YME mid final tx hp0 outer sources Directory SnapN TsN)|exact(conj(Yvh endTail final bs tx buf arr msg owns Z Exit Work)(conj(YhUe endTail final bs tx sources Exit StableDone)(YWN endTail final bs bo buf _ Exit GeoDone)))]]]|split;[intro Link;exact(Yov endTail final bs Exit(LinkDone Link))|split]].
- destruct CarryDone as(P1&R1&W1&B1);split;[exact(YKS endTail final bs tx buf arr Exit P1)|split;[exact(YqR endTail final bs _ Exit R1)|split]].
+intros y G Ly Ky;rewrite<-(W1 y G Ly Ky);exact(f_equal(fun z=>memory z y)Exit).
+intros off FitOff;rewrite<-(B1 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)Exit).
- split.
2:{ split;[exact(YtY b endTail final tx wanted Obs(YDd endTail final tx wanted Exit))|].
assert(KeysEnd:FLOOKUP(globals endTail)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws")).
{
rewrite<- (f_equal(@globals 64 HostMemory.HostMemory)Exit:globals final=globals endTail).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)Ybb b _ _(proj1 Mb)ltac:(vm_compute;reflexivity)TailS)).
exact(Yao _ _(proj1 decoder_keeps_ws)(Ybb,b)(proj1 Mb)ltac:(vm_compute;reflexivity)_ _ Run). }
split.
2:{ split;[exact(Yh4f endTail final msg Exit Header)|].
exact(Yhav endTail final bs Exit(Yhau mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected KeysEnd)). }
apply(Yhbb endTail final dir Exit);split.
- exact(Yhas mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected KeysEnd ltac:(lia)ArrFloor).
- exact(YhbY mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected KeysEnd ltac:(lia)ArrFloor). }
intros a Ca;rewrite<-(TxDone a Ca);exact(f_equal(fun z=>memory z a)Exit).
Qed.
End Qc9v.
Module QBY.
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
Import alignment.
Import panLang.
Import QRV Qbm QeR Qwm Qbi Qab QMF QaJ QaR Qau Qat QlC Qyq QbpF Qr3 Qa0.
Open Scope N_scope.
  Definition Yp5 {F}(origin s:state 64 F)bs tx sources:=exists h os fs,List.Forall2(YaU s bs)block_rows os/\ List.Forall2(YaU s tx)tx_rows fs/\ (forall r,List.In r(os++fs) ->Ybl s h r) /\ (forall r,List.In r(os++fs) ->Yau(Yc9 sources)r) /\Ycf(YQ5 bs tx(os++fs))origin s.
Lemma Yhbv {F}(origin s:state 64 F)bs tx sources h os fs:Yp5 origin s bs tx sources ->List.Forall2(YaU s bs)block_rows os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybl s h r) -> (forall r,List.In r(os++fs) ->Yau(Yc9 sources)r) /\ Ycf(YQ5 bs tx(os++fs))origin s.
Proof.
intros(h0&os0&fs0&B&T&R&Apart&Earlier)Bl Tr Ready.
assert(Eo:os0=os)by(exact(YtW s h0 h bs _ _ _ B Bl(fun r I=>R r(in_or_app _ _ _(or_introl I)))(fun r I=>Ready r(in_or_app _ _ _(or_introl I))))).
assert(Ef:fs0=fs)by(exact(YtW s h0 h tx _ _ _ T Tr(fun r I=>R r(in_or_app _ _ _(or_intror I)))(fun r I=>Ready r(in_or_app _ _ _(or_intror I))))).
subst os0 fs0;exact(conj Apart Earlier).
Qed.
Lemma Yhbw {F}(origin s t:state 64 F)bs tx sources h os fs:Yp5 origin s bs tx sources ->List.Forall2(YaU s bs)block_rows os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybl s h r) ->w2n bs+72<dimword 64 ->w2n tx+72<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->Ycf(YQ5 bs tx(os++fs))s t ->Yp5 origin t bs tx sources.
Proof.
intros St B T R LB LT D Byte Keep.
exists h,os,fs;split;[|split;[|split]].
- exact(Y6r s t bs _ _ 72 D LB Yh12(fun a C=>Keep bs 72 a(or_introl(conj eq_refl eq_refl))C)B).
- exact(Y6r s t tx _ _ 72 D LT YDh(fun a C=>Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C)T).
- exact(Yh13 s t h h bs tx _ D Byte(N.le_refl _)Keep R).
- destruct(Yhbv origin s bs tx sources h os fs St B T R)as(Away&Earlier).
split;[exact Away|].
intros b len a J C;exact(eq_trans(Keep b len a J C)(Earlier b len a J C)).
Qed.
Lemma Yhbx {F}(origin s t:state 64 F)bs tx msg fence first owns X sources:Y7 s bs tx msg fence first owns ->Yj7 s bs tx msg owns X ->memaddrs t=memaddrs s ->be t=be s ->Ycf X s t ->Yp5 origin s bs tx sources ->Yp5 origin t bs tx sources.
Proof.
intros(h&old&fs&ws&H&_&_&B&T&MF&Fst&Limit&_&_&Bl&Tr&W&Group&_)Cover D Byte Keep St.
specialize(Cover h old fs ws H Bl Tr W Group).
destruct(List.Forall2_app_inv_l _ _ Bl)as(os&tail&Bo&_& ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
refine(Yhbw origin s t bs tx sources h os fs St Bo Tr(fun r I=>proj1(proj1 Group r(Incl r I)))_ _ D Byte _);try(pose proof(w2n_lt h);lia).
intros b n a Owned C.
assert(Cell:Yi1 bs tx msg(((os++tail)++fs)++ws)a).
{ destruct Owned as[(-> & ->)|[(-> & ->)|(r&I&S)]].
- left;unfold YD in*;lia.
- right;left;exact C.
- right;right;right;exists r,b,n;exact(conj(Incl r I)(conj S C)). }
destruct(Cover a Cell)as(p&k&A&L);exact(Keep p k a A L).
Qed.
Lemma Yhby {F}(origin s t:state 64 F)bs tx sources:Yj t=Yj s ->Yp5 origin s bs tx sources ->Yp5 origin t bs tx sources.
Proof.
intros Frame(h&os&fs&B&T&R&Apart&Em). exists h,os,fs;split;[|split;[|split]].
- change(List.Forall2(YaU(Yj t)bs)block_rows os);now rewrite Frame.
- change(List.Forall2(YaU(Yj t)tx)tx_rows fs);now rewrite Frame.
- intros r I;exact(Yv5 s t h r Frame(R r I)).
- split;[exact Apart|].
intros b len a J C;exact(eq_trans(f_equal(fun z=>memory z a)Frame)(Em b len a J C)).
Qed.
Lemma Yhbz {F}(s:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)sources:Y7 s bs tx msg fence first(fun b n=>owns b n \/Yc9 sources b n) ->Yp5 s s bs tx sources.
Proof.
intros(h&old&fs&ws&H&_&_&_&_&_&_&_&_&_&Bl&Tr&_&Group&_).
destruct(List.Forall2_app_inv_l _ _ Bl)as(os&tail&Bo&_& ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
exists h,os,fs;split;[exact Bo|split;[exact Tr|split]].
- intros r I;exact(proj1(proj1 Group r(Incl r I))).
- split;[|intros b len a J C;reflexivity];intros r I b n c k S;exact(proj2(proj1 Group r(Incl r I))b n c k(or_intror S)).
Qed.
End QBY.
Module Qc9w.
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
Import QaD QeK Qbm Qas QB8 QZ QT QQf Qb3 QJ2 Qyg QbpE Qc9i QJG Qwm Qbi QcF QBY QB5 QfO Qlq QaJ QaR QN QVy Qat Qaz QvS Qyq Qr3 Qb9f QuJ Qae QdB QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yhc0 {F}(start s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X(extra reserve:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X s dir packet) ->Yc3 s bs tx buf arr msg owns X ->Yp5 start s bs tx sources ->Yll s bs bo buf(Yc9 sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ye3 s bs arr ->Yb7 s tx ->Yhf s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) -> (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) ->Y7 s bs tx msg fence first extra -> (forall r,List.In r sources ->Yaw r=32 ->Yau extra r) -> (forall b k,reserve b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n tx) -> (forall h old,List.Forall2(YaU s bs)(block_rows++[YaL])old -> (forall r,List.In r old ->YaB s h r) ->forall r,List.In r old ->Yau reserve r) ->exists hp old others,Yh7 s hp(fun b k=>merge_protected bs tx extra b k \/reserve b k)bs tx arr old others/\ (forall v,YgF sources v ->Y5v others v).
Proof.
intros owns bytes Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep Limits Prior.
destruct(YVS s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)as(origin&registry&reg&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&Name&Size& (Live&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End&_&ReadApart&_).
pose proof(YZg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YdV s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Begin.
pose proof(YHp s bs tx msg fence first owns(fun _ _=>False)extra(YeA s bs tx msg fence first(fun b k=>owns b k \/False)owns(proj1 Reg)ltac:(intros b k[J|J];[exact J|contradiction]))Extra)as Combined.
destruct Reg as(_&top&parts&records&zones&os&fs&ix&Pt&_&Os&_&Gr&Strong&_).
pose proof Combined as(hp&old&fresh&warm&H&A&Max&BL&_&_&_&_&Bs&Ts&Old&Fresh&_&Group&ND&Bounds).
assert(Eh:hpt=hp)by(unfold Yn in Ht,H;rewrite H in Ht;now injection Ht);subst hpt.
assert(Et:top=hp)by(unfold Yn in Pt,H;rewrite H in Pt;now injection Pt);subst top.
assert(Eo:os=old).
{ refine(YtW s hp hp bs _ os old Os Old _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
subst os.
assert(Rd:forall r,List.In r old ->YaB s hp r).
{ intros r I;exact(Strong r(in_or_app _ _ _(or_introl I))(or_introl I)). }
set(Rgn:=fun b k=>merge_protected bs tx extra b k \/reserve b k).
assert(Inc:forall b k,merge_protected bs tx extra b k ->owns b k \/False \/extra b k).
{ intros b k[[(-> & ->)|(-> & ->)]|[(-> & ->)|J]];[now left|now left| |now right;right].
left;left;left;left;right;right;right;right;right;split;reflexivity. }
assert(Avoid:forall r,List.In r(old++fresh) ->Yau(Yc9 sources)r).
{ destruct(List.Forall2_app_inv_l _ _ Old)as(o1&o2&B1&B2& ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst;inversion Bnil;subst.
assert(Er:r'=row).
{ apply(Yba s hp hp r' row(proj1(proj1 Group r' ltac:(apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;left;reflexivity)))(YaQ s hp row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yl s bs 72=panSem.Word(Yo r'))in S1;rewrite S1 in S2;now injection S2. }
subst r'.
assert(R1:forall r,List.In r(o1++fresh) ->Ybl s hp r).
{ intros r I;refine(proj1(proj1 Group r _));apply in_or_app;left;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right]. }
pose proof(Yhbv start s bs tx sources hp o1 fresh St B1 Fresh R1)as(Gap&_).
intros r I;apply in_app_or in I as[J|J];[apply in_app_or in J as[J|[<-|[]]]|].
- exact(Gap r(in_or_app _ _ _(or_introl J))).
- exact ReadApart.
- exact(Gap r(in_or_app _ _ _(or_intror J))). }
assert(Sub:Ydn s hp(fun b k=>Rgn b k \/Yc9 sources b k)(old++fresh)).
{ split.
- intros r I;destruct(proj1 Group r(in_or_app _ _ _(or_introl I)))as(G&Apart).
split;[exact G|intros b k c l[[O|P]|S]Seg].
+exact(Apart b k c l(Inc b k O)Seg).
+apply in_app_or in I as[J|J];[exact(Prior hp old Old Rd r J b k c l P Seg)|].
destruct(YhSA _ _ _ r Fresh J)as(spec&Ispec& ((_&Slot) &_)).
pose proof(Fields spec(Yo r)Ispec Slot).
pose proof(YtX s hp r c l G Seg).
destruct(Limits b k P)as(_&_&Cut);left;lia.
+exact(Avoid r I b k c l S Seg).
- intros r q I J;exact(proj2 Group r q(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
assert(U:List.NoDup(map Yo(old++fresh))).
{ rewrite map_app in ND;exact(proj1(YOZ _ _ ND)). }
assert(Src:forall r,List.In r sources ->Yaw r=32 ->Ybl s hp r/\w2n tx+72<=w2n(Yo r)).
{ intros r I W;split;[|exact(Floor r I)].
destruct(proj1(R r I W))as(B&Key&Str&Cont).
split;[exact B|split;[exact Key|split;[exact Str|]]].
destruct Cont as(Min&Ak&An&Ao&_&Shape).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[|exact Shape]]]]].
exact(proj1(proj2(proj2(End _ _(ex_intro _ r(conj I(conj W(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))))))). }
assert(Away:forall r,List.In r sources ->Yaw r=32 ->Yau Rgn r).
{ intros r I W b k c l J Seg.
destruct(Src r I W)as(Ready&Lo).
pose proof(YtX s hp r c l Ready Seg).
destruct J as[J|P];[|destruct(Limits b k P)as(_&_&Cut);left;lia].
destruct J as[[(-> & ->)|(-> & ->)]|[(-> & ->)|E]].
- left;lia.
- left;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Sep r I W b k c l E Seg). }
assert(Wide:forall b k,Rgn b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[O|P];[exact(Bounds b k(Inc b k O))|].
destruct(Limits b k P)as(Lb&Lk&Cut).
destruct(Bounds tx 72(or_introl OT))as(_&_&Hi);lia. }
destruct(YhV0 s hp Rgn bs tx arr old fresh sources H A Max Bs Ts Old Fresh Rd Sub U Wide K L T(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))Rows Fields Src Pair Away)as(others&Top&Cover).
exists hp,old,others;exact(conj Top Cover).
Qed.
End Qc9w.
Module Qc9x.
Import Qc9R QZ Qae Qc9h Qc66 QfO Q9B.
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
Import QaD Qas QB8 QZ QT Qdr Qb3 QQ Qc65 Qc9i Qwm QJ QXk Qc9w QBY QB5 Qlq QaR QN Qat QG Qc5p Qaz QvS Qtz Qr3 QuJ QdB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yhc1 {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(extra:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X s dir packet) ->Yc3 s bs tx buf arr msg owns X ->YX4 s bs tx sources ->Yll s bs bo buf(Yc9 sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ye3 s bs arr ->Yb7 s tx ->Yhu s tx hp0 outer sources ->Yhf s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) -> (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) -> (forall bw,Yl s bs 32=panSem.Word bw ->YeB s bw) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Y7 s bs tx msg fence first extra -> (forall r,List.In r sources ->Yaw r=32 ->Yau extra r) ->exists h rows peers oldOwn,Yh7 z h oldOwn bs tx arr rows peers/\ oldOwn(n2w 88:word 64)(w2n bs+80-88) /\ (forall b k,extra b k ->oldOwn b k) /\ (exists bound,YhaT z bs dir bound/\w2n bound<=w2n h/\ forall start,Yn s start ->w2n start<=w2n bound) /\ Yhac z bs arr/\(forall later:word 64,w2n h<=w2n later ->YtT z h bs later rows peers).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Extra Sep.
assert(Stable:Yp5 s s bs tx sources).
{ destruct St as(h&os&fs&B&F0&Ready&Away&_).
exists h,os,fs;refine(conj B(conj F0(conj Ready(conj Away _)))).
intros b len a Part Cell;reflexivity. }
destruct(Yhc0 s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X extra(fun _ _=>False)Reg Work Stable Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep ltac:(intros b k Bad;contradiction)ltac:(intros h os Bl Rd r In b k c len Bad;contradiction))as(hp&old&others&Top&Cover).
destruct(YhV5 s hp _ bs tx arr old others hp0 outer sources Top D Cover Empty)as(bw&Seed).
destruct(Yhb2 initial s z ret hp _ bs tx arr old others _ bw _ M At Top Seed Run)as(h&rows' &peers&Final&All).
pose proof(YZg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YdV s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Begin.
destruct(YhV6 s z ret Run)as(y&Route&Tail).
destruct(Yhao initial s y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp _ old others _ bw _ M At Route Tail Room Begin Top Seed(Empty bw(proj1 Seed)))as(_& (bound&Le&Frontier&Ceiling) &Late&_).
assert(Age:forall start,Yn s start ->w2n start<=w2n bound).
{ intros start H;pose proof(proj1 Top)as P.
unfold Yn in P,H;rewrite P in H;injection H as<-;exact Le. }
exists h,rows',peers,(fun b k=>merge_protected bs tx extra b k \/False).
split;[exact Final|split;[left;right;left;split;reflexivity|split;[|exact(conj(ex_intro _ bound(conj Frontier(conj(Ceiling h(proj1 Final))Age)))(conj Late All))]]].
intros b k J;left;right;right;exact J.
Qed.
End Qc9x.
Module Qc9y.
Import Qc9R Qae Q9B.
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
Import QaD Qas QB8 QZ QT Qdr Qb3 QQ Qwm QJ QXk QB5 Qlq QaR QN Qat QG Qc5p Qaz QvS Qtz Qr3 QuJ QdB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc9x QeK QH0 Qau.
Lemma Yhc2 {F}(s:state 64 F)bs tx msg fence first packet bytes X:Y7 s bs tx msg fence first X ->X packet bytes ->96<=bytes ->Y7 s bs tx msg fence first(fun p k=>(p=packet/\k=96) \/False).
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds)Part Size.
exists h,os,fs,ws;do 13(split;[assumption|]).
specialize(Bounds packet bytes Part).
split;[split;[|exact Pairs]|split;[exact ND|intros b k[(-> & ->)|[]];lia]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|].
intros b k c l[(-> & ->)|[]]P.
specialize(Ap packet bytes c l Part P);unfold YU in*;lia.
Qed.
Theorem Yhc3 {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(extra:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X s dir packet) ->Yc3 s bs tx buf arr msg owns X ->YX4 s bs tx sources ->Yll s bs bo buf(Yc9 sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ye3 s bs arr ->Yb7 s tx ->Yhu s tx hp0 outer sources ->Yhf s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) -> (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) -> (forall bw,Yl s bs 32=panSem.Word bw ->YeB s bw) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Y7 s bs tx msg fence first extra -> (forall r,List.In r sources ->Yaw r=32 ->Yau extra r) ->96<=bytes ->(forall r,List.In r sources ->Yaw r=32 ->w2n packet+96<=w2n(Yo r)) ->exists h rows peers oldOwn,Yh7 z h oldOwn bs tx arr rows peers/\ oldOwn(n2w 88:word 64)(w2n bs+80-88) /\oldOwn packet 96/\ (forall b k,extra b k ->oldOwn b k) /\ (exists bound,YhaT z bs dir bound/\w2n bound<=w2n h/\ forall start,Yn s start ->w2n start<=w2n bound) /\ Yhac z bs arr/\(forall later:word 64,w2n h<=w2n later ->YtT z h bs later rows peers).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Extra Sep Size Late.
pose proof(Yhc2 s bs tx msg fence first packet bytes owns(proj1 Reg) (or_intror(conj eq_refl eq_refl))Size)as Packet.
pose proof(YHp s bs tx msg fence first(fun p k=>p=packet/\k=96) (fun _ _=>False)extra Packet Extra)as Together.
destruct(Yhc1 initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X _ Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Together)as(h&rows' &peers&oldOwn&Top&Prefix&All&Ready).
{ intros r I Width b len c k[(-> & ->)|[[]|Part]]Piece.
- left;pose proof(Late r I Width).
pose proof(Ymk s hp0 r c k(proj1(R r I Width))Piece);lia.
- exact(Sep r I Width b len c k Part Piece). }
exists h,rows',peers,oldOwn;split;[exact Top|split;[exact Prefix|split;[|split;[|exact Ready]]]].
- apply All;left;auto.
- intros b k J;apply All;right;now right.
Qed.
End Qc9y.
Module QlT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QavY QvB Qb5 QacX QacZ Qacr QacP Qig Qch Qap Qaa Q2D ProtectedGlobal Qa4 QZ Qdw QaD Qas Qae Qab Qai QaQ Qac QN QT QJ Qaf QQ QG.
Import Qaw1 Qla Qe9 QeB Qau Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxT QeB Qat.
Definition Yc0(area:word 64->N->Prop) (tx b:word 64)len:=w2n b+len<=w2n tx/\area b len.
Lemma Yhc4 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:YpG s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n tx).
Proof.
intros(h&ps&rs&zs&D&Snap&Ix&L&B&Regions&Pieces&Index&_).
exists h,ps,rs,zs;do 6(split;[assumption|]);split.
- intros b len P;exact(proj1(Pieces b len P)).
- intros item I R b len P;exact(proj1(Index item I R b len P)).
Qed.
Section RegionStores.
Variable area:word 64->N->Prop.
Local Lemma Yhc5 {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaV s bs tx msg fence first owns ->YpG s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->Yn s hp ->Yn t hp ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->YpG t bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Keep.
pose proof Tables as(h&old&fresh&warm&H&_&_&_&TxFit&Low&High&First&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct C as(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads).
pose proof(proj1 Dir)as H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Weak:YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exists hp,parts,records,zones;split;[exact Dir|split;[exact Snap|split;[exact Ix|split;[exact Floor|split;[exact Bound|split;[exact Regions|]]]]]].
split;[intros b len P;pose proof(proj1(proj1 Reads b len P));lia|].
intros item I R b len S;pose proof(proj1(proj1(proj2 Reads)item I R b len S));lia. }
pose proof(YeE3 s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover M Tables Weak Ptr Top D B Names Index Keep)as After.
apply(history_scan_region t bs pl rows n bo arr tx log buf cell directory floor _(YU4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ After)).
destruct Snap as(os&fs&Bl&Tr&Group&_).
destruct(Ix hp os fs Ptr Bl Tr Group)as(item&Name&_&_&Ready&_).
assert(Seed:Yr9 s directory(w2n tx)parts records zones item).
{ exists hp;split;[exact Dir|split;[|auto]];split.
- intros b len P;exact(proj1(proj1 Reads b len P)).
- intros i I R b len P;exact(proj1(proj1(proj2 Reads)i I R b len P)). }
assert(Frame:forall b len,YeW s hp directory parts records zones b len \/YV item b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len[P|P]a(L&R).
- pose proof(proj1(proj1 Reads b len P));apply Keep;[lia|left;lia].
- pose proof(proj1(proj1(proj2 Reads)item Name Ready b len P));apply Keep;[lia|left;lia]. }
destruct(YPL s t directory _ _ _ _ _ hp hp Seed M Ptr Top(N.le_refl _)D B Names Index Frame)as(final&Last&_&_&New).
exists final,parts,records,zones;split;[exact Last|].
exact(YhZr s t hp final directory parts parts records zones _ item Dir Reads(fun b len P=>Frame b len(or_introl P))Name Index Ready New).
Qed.
Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";Yag false].
Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context(owns:word 64->N->Prop).
Hypothesis Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:Yer child.
Hypothesis Fr:YH child.
Hypothesis Link:Yl en child 112=Word msg.
Local Lemma dispatch_catalog_message_frame(s t:state 64 F)p res depth:forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->reached YaN en p s ->YaV s bs tx msg fence first owns ->YpG s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->evaluate(p,s)=(res,t) -> (forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) -> (forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->YpG t bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp&old&fresh&warm&Ptr&A&Hi&_&_&_&MsgEnd&End&_).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(YbU k _(YbM k depth)p(Check k In)s t _(YN _ _(proj1 M)_ _ At)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(Yhc5 s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover(path_mapped _ _ _ _ M At)G Bound Ptr Top Domain Byte(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.
Theorem Yhc6(s t:state 64 F):reached YaN en YpI s ->YaV s bs tx msg fence first owns ->YpG s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->evaluate(YpI,s)=(None,t) ->YaV t bs tx msg fence first owns/\ YpG t bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(Yd7a en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.
Theorem Yhc7(start s t:state 64 F)lower rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaN en ->reached YaN en Ygq s ->YaV s bs tx msg fence first owns ->YpG s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->evaluate(Ygq,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YaV t bs tx msg fence first owns/\ YpG t bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx).
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(Yd7d start en s t lower child bs tx msg fence first owns rv Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Region G Run Time).
- refine(dispatch_catalog_message_frame s t _ _ 6 final_catalog_globals At G Bound Run _).
intros a Low Outside _.
exact(YVG start en s t lower child msg rv a Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia))Run Time).
Qed.
End DispatchCatalog.
End RegionStores.
End QlT.
Module QmO.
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
Import alignment.
Import QdO QcD QlO QcF Qab QN Qau Qat Qae QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcr.
Import QmH Qla QlT QoW QxT Qe9.
Import QJK QsY QDx QCf.
Definition YhD(s:S)(b:word 64)len:=forall w item,Yay s w item ->forall c k,YV item c k ->YU b len c k.
Lemma Yhc8(s:S)dir:YMW s dir ->YhbW s dir ->Yin s(Yc0(YhD s)).
Proof.
intros(h&ps&rs&zs&ix&D&Name&Ready&Gap) (h0&more&others&extras&Alt&Away)hp tab H A.
pose proof(proj1 D)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
rewrite(proj1(proj2 D))in A;injection A as<-.
destruct(YeDm s hp dir ps rs zs(w2n hp)D(N.le_refl _))as(B&I).
pose proof(proj1 Alt)as Ptr0;unfold Yn in Ptr0;rewrite H in Ptr0;injection Ptr0 as<-.
exists hp,more,(Yud s hp dir),extras.
refine(conj(YNb s hp dir more others extras Alt)(conj _(conj _ _))).
- intros b len J;pose proof(YHR s hp dir more ps rs extras zs b len D J)as P;split;[exact(B b len P)|].
intros w item Live;exact(Gap w item Live b len(or_introl P)).
- intros q N R b len P;split;[exact(I q N R b len P)|].
assert(q=ix).
{ refine(Yba s hp hp q ix(YaQ _ _ _ R) (YaQ _ _ _ Ready)_);rewrite Name in N;now injection N. }
subst q;intros w item Live;exact(Gap w item Live b len(or_intror P)).
- intros ad R k;pose proof(R _ _ _ Alt)as A0.
destruct Alt as(_&_&_&_&_& [Lists _ _ _ _ Limit]).
refine(YEL s(extras ad k)_ ad _ _ _(Lists ad A0 k)).
intros b len Z;split;[exact(Limit ad k b len A0 Z)|].
intros w item Live c n Q;exact(Away w item Live c n Q ad k b len A0 Z).
Qed.
  Lemma Yhc9(s t:S)dir tx parts records zones ix w item:Ydp t dir(Yc0(YhD s)tx) ->Yr9 t dir(w2n tx)parts records zones ix ->Yay s w item ->YbY t tx w item ->YMW t dir.
Proof.
intros(h&ps&rs&zs&D&B&I&_)(hp&Dir&_&Name&Ready)Prior(World& (_&Slot) &_&_&R).
pose proof(proj1 D)as H;pose proof(proj1 Dir)as A;unfold Yn in H,A;rewrite H in A;injection A as<-.
exists h,ps,rs,zs,ix;refine(conj D(conj Name(conj Ready _))).
intros v q(top&_&_&_&_&W& (_&SlotQ) &_&_&Rq)b len Read.
rewrite World in W;injection W as<-.
assert(q=item).
{ refine(Yba t top tx q item(YaQ _ _ _ Rq) (YaQ _ _ _ R)_);rewrite Slot in SlotQ;now injection SlotQ. }
subst q;destruct Read as[P|P].
- exact(proj2(B b len P)w item Prior).
- exact(proj2(I ix Name Ready b len P)w item Prior).
Qed.
Lemma YhcA {F}(s:state 64 F)hp dir ps rs zs area:YcW s hp dir ps rs zs ->YhZo s rs area ->YcW s hp dir ps rs(YI5 zs(fun _ _=>area)).
Proof.
intros(H&Name&Minimum&Bounds&Index& [L R C A P B])Lists.
refine(conj H(conj Name(conj Minimum(conj Bounds(conj Index _)))));constructor.
- intros ad Known k;exact(Yey3 s zs(fun _ _=>area)ad k(L ad Known k)(Lists ad Known k)).
- exact R.
- intros ad k b len Known[(v&n&Z&Low&High)_].
destruct(C ad k v n Known Z)as(x&size&Own&Start&End);exists x,size;split;[exact Own|lia].
- intros ad peer k b len Known Other[(v&n&Z&Low&High)_].
destruct(A ad peer k v n Known Other Z);unfold YU;lia.
- intros ad peer k j Known Other Ne b len q size[(v&n&Z&Low&High)_] [(w&m&Q&Start&End)_].
destruct(P ad peer k j Known Other Ne v n w m Z Q);unfold YU;lia.
- intros ad k b len Known[(v&n&Z&Low&High)_];specialize(B ad k v n Known Z);lia.
Qed.
Lemma YhcB(s t:S)dir tx w item:Ydp t dir(Yc0(YhD s)tx) ->Yay s w item ->YbY t tx w item ->YhbW t dir.
Proof.
intros(h&ps&rs&zs&D&_&_&Lists)Prior(World& (_&Slot) &_&_&R).
exists h,ps,rs,(YI5 zs(fun _ _=>Yc0(YhD s)tx)).
split;[exact(YhcA t h dir ps rs zs _ D Lists)|].
intros v q(top&_&_&_&_&W& (_&SlotQ) &_&_&Rq)c k Seg ad j b n Known[_(p&len& (_&Gap) &Lo&Hi)].
rewrite World in W;injection W as<-.
assert(q=item).
{ refine(Yba t top tx q item(YaQ _ _ _ Rq) (YaQ _ _ _ R)_);rewrite Slot in SlotQ;now injection SlotQ. }
subst q;destruct(Gap w item Prior c k Seg);unfold YU;lia.
Qed.
End QmO.
Module Qc9z.
Import QmO.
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
Import alignment.
Import QdO QcD QlO Qab QN Qau Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QmH QlT.
Import QJK QDx QCf.
Import Qc9E Qe5.
  Lemma YhcC(s t:S)dir ws item:Y69 s t dir ->Yay s ws item ->Yay t ws item ->YhbW s dir ->YhbW t dir.
Proof.
intros Pass Old New(hp&ps&rs&zs&D&Gap).
set(area:=fun b len=>forall c k,YV item c k ->YU b len c k).
assert(Seed:YhZt s dir area).
{ exists hp,ps,rs,zs;split;[exact D|].
destruct D as(_&_&_&_&_& [Lists _ _ _ _ _]).
intros ad A k;refine(YEL s(zs ad k)area ad _ _ _(Lists ad A k)).
intros b len Z c n I;exact(Gap ws item Old c n I ad k b len A Z). }
destruct(Pass area Seed)as(h&a&r&z&Dir&L).
exists h,a,r,(YI5 z(fun _ _=>area));split.
- exact(YhcA t h dir a r z _ Dir L).
- intros w q Q c k J ad i b n A[_(u&m&Safe&Lo&Hi)].
destruct(live_cache_unique t ws item w q New Q)as(-> & ->).
destruct(Safe c k J);unfold YU;lia.
Qed.
End Qc9z.
Module QcA0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhe QqW Qzj QqB Qaa Qwm QbR Qab QcF QqA QN Qau Qat QlC QuJ Qae QcC Qcr.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Definition YhcD(start t:state 64 HostMemory.HostMemory) (bs arr packet:word 64):= (exists hp world item,Yn t hp/\Ya1 start world/\ YbY t hp world item/\Ycm t world bs/\ forall b len,YV item b len ->w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b/\ YvE t bs(fun old=>forall r,List.In r old ->forall c k,YV r c k ->YU b len c k))) /\ forall h world q,Yn t h ->YbY t h world q ->forall b len,YV q b len ->~YD b len(packet+n2w 40)%w.
  Lemma YhcE(start s t w:state 64 HostMemory.HostMemory)bs pl msg tx arr hp old others(owns:word 64->N->Prop)ws item(packet:word 64):88<=w2n pl ->w2n arr+128<=w2n msg+176 ->w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->Ya1 start ws ->FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->YhF s ws bs pl msg(YdL msg item)item -> (forall b len,YdL msg item b len ->YU b len packet 96) ->owns(n2w 88:word 64)(w2n bs+80-88) -> (forall b len,YdL msg item b len ->owns b len) ->memaddrs t=memaddrs s ->be t=be s ->Ycf owns s t ->Yj w=Yj t ->Yh7 w hp owns bs tx arr old others ->YhcD start t bs arr packet.
Proof.
intros Low Floor Before End Work W Data Gap Early High Dom Byte Keep Frame Top.
destruct Top as(Hw&A&Cap&Bs&Ts&Bl&Tr&Rd&Gr&ND&Ap&Bounds&_&_&_&OB&OT).
assert(H:Yn t hp).
{ change(Yn(Yj t)hp);rewrite<-Frame;exact Hw. }
assert(New:YhF t ws bs pl msg(YdL msg item)item).
{ refine(Yh29 s t ws bs pl msg _ item Low Dom Byte _ _ Data).
- intros p k a J;exact(Keep p k a(High p k J)).
- intros a L U;apply(Keep _ _ a Early);unfold YD;change(w2n(n2w 88:word 64))with 88;lia. }
pose proof(YWp t ws bs pl msg _ item hp New W ltac:(pose proof(Bounds bs 80 OB);lia) (fun p k J=>proj2(proj2(Bounds p k(High p k J)))))as Cache.
destruct New as(_&Placed&_&_&_&_&Loc&_).
split.
- exists hp,ws,item;refine(conj H(conj Work(conj Cache(conj Placed _)))).
intros b len Seg;destruct(Loc b len Seg)as[(_&L)|Late];[now left|right;split;[lia|]].
apply(YqR w t bs _(eq_sym Frame)).
intros top xs Bind Ready r I c k Sg.
assert(E:xs=old).
{ refine(Yif w top hp bs _ xs old Bind Bl _ _).
- intros q Iq;exact(YaQ w top q(Ready q Iq)).
- intros q Iq;exact(YaQ w hp q(Rd q Iq)). }
subst xs;exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len c k(High b len(conj Seg Late))Sg).
- intros h world q P(Name& (_&Slot0) &_&_&R0)b len Seg Cell.
destruct Cache as(_& (_&Slot) &_&_&R).
rewrite W in Name;injection Name as<-.
rewrite Slot in Slot0;injection Slot0 as Addr.
assert(E:item=q)by exact(Yba t hp h item q(YaQ _ _ _ R)(YaQ _ _ _ R0)Addr).
subst q;unfold YD in Cell;rewrite Yq in Cell by lia.
destruct(Loc b len Seg)as[(_&L)|Late];[lia|].
specialize(Gap b len(conj Seg Late));unfold YU in Gap;lia.
Qed.
End QcA0.
Module QcA1.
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
Import alignment.
Import QdO QcD QlO QcF Qab QN Qat Qae QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QqW QeH QbV.
Import QsY QmH QLc QeX Qzj.
  Lemma YhcF(s:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes ws item c k:YAv s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YMW s dir ->Yay s ws item ->YV item c k ->YAv s bs pl rows n bo arr tx log buf cell dir floor c k.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&_) (top&ps&rs&zs&ix&D&N&R&Gap)Live Seg.
assert(top=hp)by(pose proof(proj1 D)as A;unfold Yn in A,H;rewrite H in A;now injection A);subst top.
assert(ix=index).
{ refine(Yba s hp hp ix index(YaQ _ _ _ R) (YaQ _ _ _ Ready)_);rewrite Name in N;now injection N. }
subst ix.
assert(Sub:forall v,Yud s hp dir v ->records v)by(intros v V;exact(V _ _ _ Dir)).
assert(Shrink:forall p len,YcP parts records zones p len ->YcP parts(Yud s hp dir)zones p len).
{ intros p len(C&A&Z);split;[exact C|split].
- intros v V;exact(A v(Sub v V)).
- intros v j q l V;exact(Z v j q l(Sub v V)). }
exists hp,parts,(Yud s hp dir),zones,old,fresh,index.
split;[exact H|split;[exact(YNb _ _ _ _ _ _ Dir)|]].
split;[exact B|split;[exact T|split;[exact Group|split;[exact Strong|split]]]].
- intros r I b len P;exact(Shrink b len(Sep r I b len P)).
- split;[exact Name|split;[exact Width|split;[exact Start|split;[exact Ready|split;[exact Apart|split;[exact Scratch|split]]]]]].
+intros b len P;exact(Shrink b len(Safe b len P)).
+split.
*destruct Floor as(L&A&Z);split;[exact L|split].
-- intros ad V;exact(A ad(Sub ad V)).
-- intros ad j b len V;exact(Z ad j b len(Sub ad V)).
*split;[exact Bound|split].
-- destruct Regions as(C&A&E&G&I).
exact(conj(Shrink _ _ C)(conj(Shrink _ _ A)(conj(Shrink _ _ E)(conj(Shrink _ _ G)(Shrink _ _ I))))).
-- split;intros b len P;refine(Gap ws item Live b len _ c k Seg).
++left;exact(YHR _ _ _ _ _ _ _ _ _ _ D P).
++now right.
Qed.
Lemma YhcG(s:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes ws msg X item:YAv s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->YhF s ws bs pl msg X item -> (forall c k,YdL msg item c k ->YAv s bs pl rows n bo arr tx log buf cell dir floor c k) ->YMW s dir.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&_&_&_&_&_&Name&_&Start&Ready&_&_&_&Floor&_)Low Above W Data Frames.
exists hp,parts,(Yud s hp dir),zones,index.
refine(conj(YNb _ _ _ _ _ _ Dir)(conj Name(conj Ready _))).
intros w q Live b len Read c k Seg.
pose proof(Yhar s ws bs pl msg X item W Data w q Live)as ->.
pose proof Data as(_&_&_&_&_&_&Loc&_).
destruct(Loc c k Seg)as[(_&Small)|High].
- right;destruct Read as[P|I].
+pose proof Dir as(_&_&_&_&_&Lists).
pose proof(Ywb s hp dir parts records zones floor Lists Floor b len(YHR _ _ _ _ _ _ _ _ _ _ Dir P));lia.
+pose proof(Ydw s hp index b len Ready I);lia.
- destruct(Frames c k(conj Seg High))as(top&ps&rs&zs&_&_&ix&Ptr&D&_&_&_&_&_&N&_&_&R&_&_&_&_&_&_&Gap&GapI).
assert(top=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
destruct Read as[P|I].
+exact(Gap b len(YHR _ _ _ _ _ _ _ _ _ _ D P)).
+assert(ix=index).
{ refine(Yba s hp hp ix index(YaQ _ _ _ R) (YaQ _ _ _ Ready)_);rewrite Name in N;now injection N. }
subst ix;exact(GapI b len I).
Qed.
End QcA1.
Module QcA2.
Import QZv Q2B Qc9y Qti Qc9E QpH Qc9z Qe5.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau Qat QZ Qae QJ Qaf QQ QbY Qab Qh5 Qaz QhN QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk Qaj QuJ Qau Qbm Qaz Qaa QaT Qat QhN QJ Qef.
Import alignment.
Import Q2U QuJ.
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
Import QN QT QQ Qaj QaQ Qaa QiF Qef QJ Qaf Qnj QG Qha QgV Qdr Qae Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj QZ.
Import QrA Qau QZ4 QZI QaNF Qok Qkb QNJ QpZ Qa0 Qag Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qwm QdB QhN Qaz.
Import Qr3 Qc63 QuJ.
Import QJG Qb9j Qc64 Qtz Qdr.
Import Qc65 Qyq Qpl Qae.
Import Qc5p QB8 QvS Qa9 Qc6A Qc4w Qya QuN Qab Qaa QH9.
  Import QlC Qawn QaD Qb3 Qas QfA Qlq Qc9i Qgo QcA0 Qc9u Qbq7 Qzj Qbpj QLj Qag Qo3 QbR QfO Qan QcA1 QmH QcD QqW Q2N Qc9j Q4x QF5 QSi.
Theorem YhcH(initial b next en z t:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)en ->Yj en=Yj next ->evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->Yj t=Yj z -> (exists Z,Yj9 next bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\ Yh2t next bs pl tx msg fence first(Yhbr Z sources) /\ Yhf next hp0 sources Z/\Yhu next tx hp0 outer sources/\ Yc3 next bs tx buf arr msg owns Z/\YX4 next bs tx sources/\ Yll next bs bo buf(Yc9 sources)) ->YnK b bs bo arr tx buf lo next -> (forall a,YD tx 72 a ->memory next a=memory b a) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yb7 b tx -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) -> (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) -> (forall r,List.In r sources ->Yaw r=32 ->w2n packet+96<=w2n(Yo r)) ->96<=w2n stop-w2n packet -> (forall bw,Yl next bs 32=panSem.Word bw ->YeB next bw) ->w2n packet+96<=dimword 64 ->w2n buf+64<=w2n tx ->YkY next dir/\YlA next msg/\Yhat next bs -> ((forall ws,FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->Ya1 initial ws) ->YhcD initial t bs arr packet/\exists directory,YkY t directory/\YGk t bs/\(YhbO t bs arr packet/\YhbI t bs arr packet buf) /\(forall world q,Yay t world q ->YhB bs buf q)) /\ Ye3 t bs arr/\Ycf(YEz bs arr)next t/\ (YcB en bs ->YcB z bs) /\ YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)z/\ forall a,(88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a ->memory z a=memory en a.
Proof.
intros owns Room M At E Run Exit(X&Loop& (Lpl&ws0&item&W0&Data&Runtime) &R&D&W&St&Peer) (Protected&Rows&_)Tx Order Front Low Before Fit K L T Fields Floor Pair Late SizePacket Empty Limit BufEnd((Layout&Zones) &Headers&Storage).
pose proof(YYZ next en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as En.
pose proof(proj1(proj1 En))as(hp&os&fs&ws&_&_&_&_&TF&_&_&_&_&Ts&_).
assert(FieldsE:Yb7 en tx).
{ apply(Yic b en tx Fields).
intros spec I;pose proof(YDh spec I).
transitivity(Yl next tx(record_offset spec));[exact(f_equal(fun x=>Yl x tx(record_offset spec))E)|].
unfold Yl;apply Tx;unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
assert(EmptyEn:forall bw,Yl en bs 32=panSem.Word bw ->YeB en bw).
{ change(forall bw,Yl(Yj en)bs 32=panSem.Word bw ->YeB(Yj en)bw);now rewrite E. }
pose proof(Yhbp next bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X Loop)as Pkt.
pose proof Data as(_&_&_&_&_&_&_&High).
assert(Away:forall r,List.In r sources ->Yaw r=32 ->Yau(YdL msg item)r).
{ intros r I Wd p k c l J Seg.
destruct(proj2(High p k J)c l(ex_intro _ r(conj I(conj Wd Seg))))as[AwayL|AwayR];[now right|now left]. }
destruct(Yhaq initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YdL msg item)Room M At(proj1 En) (Yvh next en bs tx buf arr msg owns X E W) (YhUe next en bs tx sources E St)(YWN next en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YqR next en bs _ E Rows)FieldsE(YME next en tx hp0 outer sources D(YER next next en tx E(YQ7 next tx))Ts) (YTC next en hp0 sources X E R)Floor Pair EmptyEn Run(Ywg next en bs tx msg fence first _ E Runtime)Away)as(Intervals& (region&Inc&Keep&End) &Final&Words&IndexResult&CatalogResult&Carry&IxTrace&Early).
assert(Extended:forall a,(88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a ->memory z a=memory en a).
{ intros a[Lo|Old];[|exact(Early a Old)].
refine(Keep(n2w 88)(w2n bs+80-88)a(Inc _ _(or_intror(or_introl(conj eq_refl eq_refl))))_).
unfold YD;change(w2n(n2w 88:word 64))with 88;lia. }
pose proof(conj IndexResult(conj CatalogResult Extended))as Route.
split.
{ intros Work.
destruct End as(w&h&old&others&Fw&Top).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Wt:FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws0)).
{ rewrite(f_equal(@globals 64 HostMemory.HostMemory)Exit:globals t=globals z).
rewrite(Yao _ _(proj1 decoder_keeps_ws)(Yh guestFn_merge_tx_into_block,en) (YN _ _(proj1 M)_ _ At)ltac:(vm_compute;reflexivity)_ _ Run).
cbn[snd];rewrite(f_equal(@globals 64 HostMemory.HostMemory)E:globals en=globals next);exact W0. }
pose proof(proj1(proj1 En))as(h0&os0&fs0&ws1&_&_&_&BT0&TF0&FM0&_).
split.
2:{ exists dir;pose proof(YZg en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YdV en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 En)))as Begin.
pose proof(Yxv next ws0 bs pl msg _ _ item Data(fun p k J _=>J))as Small.
pose proof Runtime as(hCache&os1&fs1&warm&Ptr&A&Cap&Bl&Tl&Fm&Mf&Fh&_&_&_&_&_&_&_&Bounds).
assert(Live:Yay next ws0 item).
{ exists hCache;split;[exact Ptr|split;[exact A|split;[exact Cap|split]]].
- pose proof(proj1(Work _ Wt))as Bound;change(w2n YG)with 2701132496 in Bound;unfold sourceBase;lia.
- exact(YWp next ws0 bs pl msg _ item hCache Small W0 ltac:(lia) (fun p k J=>proj2(proj2(Bounds p k J)))). }
assert(Wz:FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws0)).
{ rewrite<-(f_equal(@globals 64 HostMemory.HostMemory)Exit:globals t=globals z);exact Wt. }
assert(DataZ:YhF z ws0 bs pl msg(YdL msg item)item).
{ refine(Yh29 next z ws0 bs pl msg _ item Lpl(eq_trans Dom(f_equal(@memaddrs 64 HostMemory.HostMemory)E)) (eq_trans Byte(f_equal(@be 64 HostMemory.HostMemory)E))_ _ Small).
+intros p k a J C;exact(eq_trans(Keep p k a(Inc _ _(or_intror(or_intror J)))C)(f_equal(fun x=>memory x a)E)).
+intros a L0 U;transitivity(memory en a);[|exact(f_equal(fun x=>memory x a)E)].
apply(Keep _ _ a(Inc _ _(or_intror(or_introl(conj eq_refl eq_refl))))).
unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
}
assert(LiveZ:Yay z ws0 item).
{ pose proof Top as(Hz&AlignZ&CapZ&_&_&_&_&_&_&_&_&BoundsZ&_&_&_&OBz&_).
exists h;split;[change(Yn(Yj z)h);rewrite<-Fw;exact Hz|].
refine(conj AlignZ(conj CapZ(conj _ _))).
- pose proof(proj1(Work _ Wt))as Bound;change(w2n YG)with 2701132496 in Bound;unfold sourceBase;lia.
- exact(YWp z ws0 bs pl msg _ item h DataZ Wz ltac:(pose proof(BoundsZ bs 80 OBz);lia) (fun p k J=>proj2(proj2(BoundsZ p k(Inc _ _(or_intror(or_intror J))))))). }
split;[|split;[|split]].
3:{ destruct(Yhc3 initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YdL msg item)Room M At(proj1 En) (Yvh next en bs tx buf arr msg owns X E W) (YhUe next en bs tx sources E St)(YWN next en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YqR next en bs _ E Rows)FieldsE(YME next en tx hp0 outer sources D(YER next next en tx E(YQ7 next tx))Ts) (YTC next en hp0 sources X E R)Floor Pair EmptyEn Run(Ywg next en bs tx msg fence first _ E Runtime)Away SizePacket Late)as(regHp&regRows&regPeers&regOwn&RegTop&RegLow&RegPacket&RegMore&Frontier&Registry).
split.
2:{ intros sys top Htop Mark MarkIx NameSys Grow DomSys ByteSys Write world q Q.
pose proof(Ypm z t ws0 item LiveZ(f_equal(@Yx HostMemory.HostMemory)Exit) (f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)(f_equal(@be 64 HostMemory.HostMemory)Exit))as LiveT.
destruct(live_cache_unique t ws0 item world q LiveT Q)as(-> & ->).
assert(Hreg:Yn t regHp).
{ change(Yn(Yj t)regHp);rewrite Exit;exact(proj1 RegTop). }
unfold Yn in Hreg,Htop;rewrite Hreg in Htop;injection Htop as<-.
pose proof(YhbA initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X Room M At(proj1 En) (Yvh next en bs tx buf arr msg owns X E W) (YhUe next en bs tx sources E St)(YWN next en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YqR next en bs _ E Rows)FieldsE(YME next en tx hp0 outer sources D(YER next next en tx E(YQ7 next tx))Ts) (YTC next en hp0 sources X E R)Floor Pair EmptyEn Run(YKS next en bs tx buf arr E Protected) (Yh4f next en msg E Headers))as Identity.
pose proof(Yxv next ws0 bs pl msg _ X item Data(fun p k J _=>proj1(High p k J)))as CacheX.
destruct(YhbG next en z t sys bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X ws0 item regHp regOwn regRows regPeers Loop W CacheX Storage E Identity Exit Mark RegTop RegPacket ltac:(lia)Frontier Grow(eq_trans DomSys(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)) (fun a Bound Ne=>eq_trans(Write a Bound Ne)(f_equal(fun x=>memory x a)Exit)))as(Floors&registry&regions&hpA&_&_&Archive).
split;[exists pl,registry,regions;exact Archive|].
exists initial,next,en,z,sys,ret,pl,rows,n,bo,tx,log,cell,dir,floor,packet,stop,msg,fence,first,hp0,outer,sources,X,ws0,regHp.
cbv zeta.
do 28(split;[assumption|]).
split;[reflexivity|split;[exact(proj1 RegTop)|]].
split.
{ exact(Yyw next en sys(YAG next en E) (Yyw en z sys IxTrace(Yyw z t sys(YAG z t Exit)MarkIx))). }
split;[exact Storage|split;[exact Headers|split]].
{ exact(Yhb9 next en sys(YhbF next en E) (Yhb9 en z sys Identity(Yhb9 z t sys(YhbF z t Exit)Mark))). }
split.
{ rewrite NameSys.
change(FLOOKUP(globals(Yj t))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite Exit.
pose proof CatalogResult as(_&_&_&_&_&_&_&_&_& (_&NameAfter&_) &_).
exact NameAfter. }
split.
- intros p HeapOld;split;[exact(Floors p HeapOld)|].
destruct Frontier as(bound&_&MaxOld&Age).
refine(N.le_trans _ _ _ _ MaxOld);apply Age.
change(Yn(Yj en)p);now rewrite E.
- refine(conj Grow(conj(eq_trans DomSys(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)) (conj(eq_trans ByteSys(f_equal(@be 64 HostMemory.HostMemory)Exit))_))).
intros a Bound Ne;exact(eq_trans(Write a Bound Ne)(f_equal(fun x=>memory x a)Exit)). }
refine(YhbP t z regHp regRows regPeers regOwn tx ws0 item bs pl arr msg packet Exit _ _ RegTop RegLow RegPacket RegMore Registry).
- exact(Ypm z t ws0 item LiveZ(f_equal(@Yx HostMemory.HostMemory)Exit) (f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)(f_equal(@be 64 HostMemory.HostMemory)Exit)).
- destruct DataZ as(_&_&_&_&_&_&Loc&_);exact Loc. }
3:{ intros world q Q.
pose proof(Ypm z t ws0 item LiveZ(f_equal(@Yx HostMemory.HostMemory)Exit) (f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)(f_equal(@be 64 HostMemory.HostMemory)Exit))as LiveT.
destruct(live_cache_unique t ws0 item world q LiveT Q)as(-> & ->).
exact(Yhbc z ws0 bs pl msg _ item buf ltac:(lia)DataZ). }
2:{ apply(Yhaw z t bs Exit).
refine(YhbB initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X Room M At(proj1 En) (Yvh next en bs tx buf arr msg owns X E W) (YhUe next en bs tx sources E St)(YWN next en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YqR next en bs _ E Rows)FieldsE(YME next en tx hp0 outer sources D(YER next next en tx E(YQ7 next tx))Ts) (YTC next en hp0 sources X E R)Floor Pair EmptyEn Run(YKS next en bs tx buf arr E Protected) (Yh4f next en msg E Headers) (Yhav next en bs E Storage)ws0 item _ LiveZ).
exact(Ypm next en ws0 item Live(f_equal(@Yx HostMemory.HostMemory)E) (f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)). }
apply(Yhbb z t dir Exit);split.
2:{ exact(YhcC next z dir ws0 item(fun area R0=>Carry area(YhZu next en dir E area R0))Live LiveZ Zones). }
destruct Route as(_& (_&FinalCatalog) &_).
refine(YhcG z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)ws0 msg(YdL msg item)item FinalCatalog Order Front Wz DataZ _).
intros c k J;apply(Intervals c k J(proj2 J)).
exact(YhcF en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)ws0 item c k(proj2 Begin)(layout_same next en dir E Layout) (Ypm next en ws0 item Live(f_equal(@Yx HostMemory.HostMemory)E) (f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)) (proj1 J)). }
refine(YhcE initial next t w bs pl msg tx arr h old others region ws0 item packet Lpl ltac:(lia)ltac:(lia)Limit(Work _ Wt)Wt(Yxv next ws0 bs pl msg _ _ item Data(fun p k J _=>J)) (fun p k J=>Pkt p k(proj1(High p k J))) (Inc _ _(or_intror(or_introl(conj eq_refl eq_refl)))) (fun p k J=>Inc p k(or_intror(or_intror J)))_ _ _(eq_trans Fw(eq_sym Exit))Top).
- exact(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)(eq_trans Dom(f_equal(@memaddrs 64 HostMemory.HostMemory)E))).
- exact(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Exit)(eq_trans Byte(f_equal(@be 64 HostMemory.HostMemory)E))).
- intros p k a J C;exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(Keep p k a J C)(f_equal(fun x=>memory x a)E))). }
split;[exact(YqR z t bs _ Exit Final)|split;[|exact Route]].
intros base len a G C.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(Words base len a G C)(f_equal(fun x=>memory x a)E))).
Qed.
End QcA2.
Module QcA3.
Import Q2B Qti QpH QcD Qbq7 Qb7s Qboq Qev QU QF5 QnJ Qawn QvS QVC Qb7v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QQ QG QY Qab QT Qaf QJ Qr5 Qb9 Qaz Qef Qba Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4W Qb7k QaD QZ Qas Qb3 QU QbU QeN Qcv QfA Qaf SiteTracker QJ.
Import alignment.
Import Qc4X QzC Qht Qb6r Qboj QTG QauY Qev Qc1 Qan Qai QaU.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4Y Qc4Z.
Import panLang.
Import Qc4a Qf0 QzC QaT.
Local Abbreviation scan_loop:=(While outer_guard YbX).
Import QBZ QKV Qat Qae.
Import Qc4s Qc4t Qyq QCP QvS Qb6r QaR.
  Import Qboq QB8 QuN Qt5 Qah Qev Qai Qya.
Import list.
Import pan_commonProps.
Import Qaz Qan Qe2 Qat QfS Qae QBX QaD QaT Qa9 QU QY QQ QT Qaf QJ QZ QaQ QaR QiN QdO Qas.
Import Base.
Import words alignment.
Import QT QU QiN QQ Qab QJ Qae Qa9 Qayi.
Import Qb3 QaD ProtectedGlobal.
Import QaQ QG Qb6r Qht QeN Qas QvS QbpG QaU Qb7s Qyq QbpC QaR.
Import QH9 QuJ Qaz Qya QzC QuN Qtz Qr3.
Import Qc5o QB8 Qat QZ.
  Import Qc5p Qc5s Qc40 Qc61 QVt Qwv Qlx QnJ QMz Qb7v QBX QdB Qyg Qc99 QMu QbqN QbqM Qc6C Qc9v QcA2 Qgo QcA0 QbR Q2N.
Definition mark_cache_ready(start sys t:state 64 HostMemory.HostMemory)bs arr packet:= (forall ws,FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->Ya1 start ws) ->YhcD start t bs arr packet/\exists dir,YkY t dir/\YGk t bs/\YhbO t bs arr packet/\ forall buf,FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->YhbI t bs arr packet buf/\forall w q,Yay t w q ->YhB bs buf q.
Theorem YhcI input ctxt s0 k out(sys en t tailfin:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address(wanted:word 64->Prop):let seed:=YSQ en dir buf packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a) ->sourceBase<=w2n msg ->Tables en ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA en msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->Yjp en bs tx buf arr ->Ye3 en bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaY en ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->w2n bs+80<=w2n(YE bs) ->w2n bo+72<=floor ->let P:=fun t=>Yh3Q bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)t(w2n packet+96)in((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoO,ep)=(None,fin) /\Yj tailfin=Yj fin) ->let bytes:=w2n stop-w2n packet in Y7 tailfin bs tx msg fence first owns ->96<=bytes ->w2n msg+176<=w2n packet ->memaddrs en=memaddrs tailfin ->be en=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory en a=memory tailfin a) -> (forall k,List.In k Ysi ->FLOOKUP(globals en)k=FLOOKUP(globals tailfin)k) ->YFP en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yl en dir 24=Word(n2w 0) ->YbF tailfin msg ->Yb7 tailfin tx ->YvI tailfin bs ->evaluate(YaY,en)=(None,t) ->exists b final hp0 outer sources,reached YaY en Ybb b/\ evaluate(Ybb,b)=(None,final) /\Yj b=Yj en/\ Yhu b tx hp0 outer sources/\ ((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) ->sources=nil) /\ (forall r,List.In r sources ->Yaw r=32 ->cache_safe_row tailfin r) /\ ( (wanted(pl+n2w 48)%w/\ Yh2t b bs pl tx msg fence first seed/\ forall(_:exists v,YgF sources v),YhZZ b bs pl msg sources/\ forall mid,reached Ybb b Ybf mid ->let Loop:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\Yjp u bs tx buf arr) /\YbA u msg) /\Ymf b u tx wanted/\YjN mid u tx in(forall s X,reached Ybf mid(Yh guestFn_idx_start_storage)s ->Done s ->YlA s msg ->Loop X s ->Yc3 s bs tx buf arr msg owns X ->YOa mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->Ynr s tx addr) ->YP5 start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Loop(Ygb s t X)t ->Yc3 t bs tx buf arr msg owns(Ygb s t X) ->Yhf t hp0 sources(Ygb s t X) ->YOa mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygb s t X)sources)) ->mark_cache_ready start sys t bs arr packet/\(YcB en bs ->YcB t bs) /\ Ye3 t bs arr/\YhVH en t bs bo/\YnK b bs bo arr tx buf lo final/\Ymf b final tx wanted/\ ((forall a,Yf6 pl bo a ->wanted a) ->YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)t/\ (forall a,wanted a ->memory t a=memory en a))).
Proof.
intros seed owns Reg Tables D start Base Root Sys KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg(X&Ext&RegE&Work)KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor Live Ret bytes Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Run.
destruct(YhUi tailfin en bs tx msg fence first owns packet bytes Rt(or_intror(conj eq_refl eq_refl))Len Packet Keep Fields0 Em0)as(Fields&Em).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Sys)as At.
destruct(YXM en t(YN _ _(proj1 M)_ _ At)Run)as(b&final&x&z&rv&Build&BRun&Frame&Merge&Ex&Eval&Exit&Time).
destruct(YhUu tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address(cache_safe_row tailfin)Ret Rt Len Packet Hi Dom Byte Keep Keys Cat Zero Warm Frame)as(hp0&outer&sources&HeapB&WarmB&FitB&Nil&SafeRows&Floor&Pair&Dir&Rows&Inside&Seed).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Frame|split;[exact Dir|split;[exact Nil|split;[exact(fun r I B=>proj1(SafeRows r I B))|]]]]]].
intros Sites.
pose proof(YaP _ _ _ _ Build)as Ct;rewrite Run,BRun in Ct;cbn[snd]in Ct.
assert(Init:Tables b).
{ exists X;split;[exact Ext|split;[exact(Yf02 en b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Frame RegE)|exact(Yvh en b bs tx buf arr msg owns X Frame Work)]]. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
destruct(Yhbu input ctxt s0 k out sys en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed hp0 outer sources(w2n hp0-w2n fence)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align(YmU en b msg Frame Stable)Words U P(N.le_trans _ _ _ Cut Ct) (YKS en b bs tx buf arr Frame Cb)(YqR en b bs _ Frame Rb)BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor(YhSE en b bs Frame Em)Dir Rows Inside WarmB FitB Seed(Yh2x en b bs pl rows n bo arr tx log buf cell dir floor fence Frame Cat)ltac:(intros q Q;unfold Yn in Q,HeapB;rewrite HeapB in Q;injection Q as<-;lia)Sites BRun)as(Post&Link&Carry&Tx&Obs&ScanLayout).
assert(Empty:YvI final bs).
{ destruct Post as(Z&_&_&_&_&_&St&_);exact(YhUa final bs tx sources St). }
assert(FB:Yb7 b tx).
{ change(Yb7(Yj b)tx);now rewrite Frame. }
unfold lo in L;change(w2n YG)with 2701132496 in L.
destruct(YhcH start b final x z t rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo Packet M(reached_trans _ _ _ _ _ _ At Merge)Ex Eval Exit Post Carry Tx ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)BOend ltac:(lia)ltac:(lia)ltac:(lia)FB Floor Pair(fun r I B=>proj2(SafeRows r I B))Len Empty ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia)Hi ScanLayout)as(Cache&Result&Gap&MergeIndex&End&Rest).
split;[|split].
{ intros WorkAt;destruct(Cache WorkAt)as(Back&tab&LayoutEnd&HeaderEnd& (Saved&Pending) &BoundEnd).
split;[exact Back|exists tab;split;[exact LayoutEnd|split;[exact HeaderEnd|split;[exact Saved|]]]].
intros other NameOther;rewrite BufKey in NameOther;injection NameOther as<-;exact(conj Pending BoundEnd). }
{ intro Index.
exact(Yov z t bs Exit(MergeIndex(Yov final x bs Ex(Link(Yov en b bs Frame Index))))). }
split;[exact Result|split;[exact(YhVI en b final t bs bo arr tx buf lo Frame Carry Gap L BsKey BO BoArr88)|split;[exact Carry|split;[exact Obs|]]]].
intros All.
split;[exact(Y7J z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit End)|].
intros a W;change(memory(Yj t)a=memory(Yj en)a);rewrite Exit,<-Frame.
exact(eq_trans(Rest a(Selected a W))(eq_trans(f_equal(fun st=>memory st a)Ex)(proj2 Obs a W))).
Qed.
End QcA3.
Module QcA4.
Import Qan.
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
Import Qau Qae Qaa Qat QG QQ QJ QU.
Open Scope N_scope.
Import QaR QbE Qbm.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qan Qat Qau Qae Qa9 QU QQ QJ Qbh QaR Qbm QbE.
Import Base.
Import words alignment.
Import QU Qaa QQ QJ Qau Qae Qbh Qbm QbE Qa9 QaR.
Import Qc39 QaCw Qex Qai.
  Import QcF Qgo QlN QaT Qfu QZ.
Theorem YhcJ {F}(start s t:state 64 F)lower rv bs tx packet(stop:word 64)msg fence first(owns:word 64->N->Prop):w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yn5 s ->Ya s(strlit "out")packet ->evaluate(Yn5,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y7 s bs tx msg fence first owns ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->YcB s bs ->YcB t bs.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Msg Ext Own R.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&Block&_&_&Group&_&Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:Yt2 hp).
{ unfold Yt2;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhQO start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
destruct R as(h&item&P0& (D&Cell) &R&W).
unfold Yn in H,P0;rewrite H in P0;injection P0 as<-.
assert(In:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ _ Block In)as(pre&q&post&ListEq&Sq&_).
assert(I:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite ListEq;apply in_elt).
destruct(proj1 Group q I)as(Ready&Apart).
assert(E:item=q).
{ apply(Yba s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaL record_offset]in Q;congruence. }
subst item.
assert(Off:w2n(packet+n2w 40)%w=w2n packet+40)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
exists top,q;split;[exact Top|split;[split;[now rewrite Dom|]|split;[|exact W]]].
- assert(Slot:w2n(bs+n2w 72)%w=w2n bs+72)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
unfold Yl in*;rewrite Write;[exact Cell|lia|intros Eq;rewrite Eq in Slot;lia].
- apply(YrR t hp top q(proj1 Span));apply(Yfc s t hp q R Dom Byte).
intros b len x Seg[L End].
pose proof Ready as(Base0&Width&Wide&Live).
destruct(YcE s hp _ _ _ _ Live Base0 Wide b len Seg)as(_&_&Roof).
pose proof(Apart packet _ b len Own Seg)as A.
unfold YU in A;apply Write;[lia|intros ->;lia].
Qed.
End QcA4.
Module QcA5.
Import Q3C QnM QzC Qbq7 Qaa Qb7s Qboq Qev QU QF5 QnJ QN Qaf Qbr9 QbrA Qb5X Qaw9 QfF Qb8 QvS Qb7v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QQ QG QY Qab QT QJ Qb9 Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import QaD QZ Qas Qb3 QU QbU QeN Qcv QfA Qaa QJ.
Import alignment.
Import QzC Qht Qev Qan Qai QaU.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import panLang.
Import QzC.
Local Abbreviation scan_loop:=(While outer_guard YbX).
Import QKV Qat Qau Qae.
Import Qyq QCP QvS QaR.
  Import QB8 QuN Qt5 Qah Qev Qaw Qai Qya.
Import list.
Import pan_commonProps.
Import Qan Qat Qau Qae QBX QaD QU QY QQ QT QJ QZ QaR Qas.
Import Base.
Import words alignment.
Import QT QU QQ Qab QJ Qau Qae.
Import Qb3 QaD QG Qht QeN Qas QvS QbpG.
Import Qyq QaR QuJ Qya QzC QuN Qtz Qr3 QB8 Qat QZ Qc40 QzU Qlx QnJ Qb7v QBX QdB Qyg Qaa Qc6W Qc6C QKn QaCw QbU Qt5 QaU Qah.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qbq9 Qc99 QMu QbqN QbqM QcA3 QaY QcA4 Qgo QaU Qah QawB QZ.
Definition linked_beacon_return {F}(en returned:state 64 F)bs:=w2n YG<=w2n bs ->YcB en bs ->YcB returned bs.
Theorem YhcK input ctxt s0 k out beacon(sys en t tailfin last returned after:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower livefloor kbuf address target rv child:let wanted:=scan_words(set_clock k s0)pl bo in let seed:=YSQ en dir buf packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->reached YaM beacon sys_body sys ->Yj sys=Yj beacon ->Ya sys(strlit "target")target ->Y8v sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->system_builder_geometry sys bs tx arr buf floor ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->evaluate(sys_body,sys)=(Some(panSem.Return rv),returned) ->lower<=clock returned ->reached sys_body sys Yec en ->Ya en(strlit "out")packet ->evaluate(YaY,en)=(None,t) ->evaluate(Yn5,t)=(Some(panSem.Return rv),last) ->Yj returned=Yj last ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables en ->Yjp en bs tx buf arr ->Ye3 en bs arr ->reached sys_body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->let P:=fun t=>Yh3Q bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)t(w2n packet+96)in((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoO,ep)=(None,fin) /\Yj tailfin=Yj fin) ->let bytes:=w2n stop-w2n packet in 96<=bytes ->w2n msg+176<=w2n packet ->YFP en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yl en dir 24=Word(n2w 0) ->YbF tailfin msg ->Yb7 tailfin tx ->YvI tailfin bs ->exists b final hp0 outer sources,reached YaY en Ybb b/\ evaluate(Ybb,b)=(None,final) /\Yj b=Yj en/\ Yhu b tx hp0 outer sources/\ ((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) ->sources=nil) /\ (forall r,List.In r sources ->Yaw r=32 ->cache_safe_row tailfin r) /\ ((wanted(pl+n2w 48)%w/\ Yh2t b bs pl tx msg fence first seed/\ forall(_:exists v,YgF sources v),YhZZ b bs pl msg sources/\ forall mid,reached Ybb b Ybf mid ->let Loop:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\Yjp u bs tx buf arr) /\YbA u msg) /\Ymf b u tx wanted/\YjN mid u tx in(forall s X,reached Ybf mid(Yh guestFn_idx_start_storage)s ->Done s ->YlA s msg ->Loop X s ->Yc3 s bs tx buf arr msg owns X ->YOa mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->Ynr s tx addr) ->YP5 start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Loop(Ygb s t X)t ->Yc3 t bs tx buf arr msg owns(Ygb s t X) ->Yhf t hp0 sources(Ygb s t X) ->YOa mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygb s t X)sources)) ->mark_cache_ready start sys t bs arr packet/\YNZ sys returned rv bs pl rows n bo arr cell/\linked_beacon_return en returned bs/\(forall a,wanted a ->memory t a=memory en a)).
Proof.
intros wanted seed owns Reg Tables D start Out Site Beacon Local First Frame Target Pair Cell Geo Journal Run Cut Tail Name Inc Mark Last U P Init Cb Rb After Child Live Ret bytes Len Packet Cat Zero Warm Fields0 Em0.
pose proof(YetH sys bo arr pl rows n bs cell Pair)as Prior.
destruct(YeFG input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv en packet D Out Site U P Cut Run Prior Cell Tail Name)as(Early&_).
destruct(Yh4U input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv D Out Site U P Cut Run Pair Cell)as(a2&f2&c2&b2&p2&A2&T2&B2&O2&D2&E2&K2&G2).
destruct(Yh4X sys after tailfin en a2 f2 b2 child c2 packet p2(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Out Site))After Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom&Byte&Keep&Keys).
  assert(Rt:Y7 tailfin bs tx msg fence first owns).
{ destruct Init as(X&_& ((TablesE&_) &_) &_).
pose proof TablesE as(_&_&_&_&_&_&_&BL0&TL0&MF0&_).
refine(Yh31 en tailfin bs tx msg fence first owns packet bytes TablesE(or_intror(conj eq_refl eq_refl))Len ltac:(lia)ltac:(lia)Packet ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia)_ _ _(eq_sym Dom) (eq_sym Byte) (fun a Outside=>eq_sym(Keep a Outside))).
all:symmetry;apply Keys;cbn;tauto. }
assert(Stable:YbA en msg/\w2n dir<=w2n buf).
{ destruct Init as(X&_& ((TablesE&Catalog) &Span&_) &_).
split.
- assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(W:YbF en msg).
{ refine(Ysb tailfin en msg ltac:(lia)_ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold YD in Within;rewrite Yq in Within by lia;lia. }
exact(YenZ en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns Cat TablesE(proj1 W)(proj2 W)).
- destruct Catalog as(h&parts&records&zones&old&fresh&index&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&_&ix&Nix&_&Ready&_) &_).
pose proof(Span h ix H Nix Ready(Yo ix)88(or_introl(conj eq_refl eq_refl)));lia. }
destruct Stable as(Stable&DirBuf).
assert(Here:reached sys_body sys YaY en).
{ eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Run)as FirstTime.
pose proof(YaP _ _ _ _ Here)as Time;rewrite Run,Inc in Time;cbn[snd]in Time.
destruct(YhVr input ctxt s0 k beacon sys en lower bs pl rows n bo arr tx log buf cell floor fence first packet stop target D Beacon Local First Frame ltac:(lia)U P Target Here Prior Geo)as(nib&Ni&PL&BO&BOend&Fields).
assert(KB:FLOOKUP(globals en)Ybm=Some(ValWord buf)).
{ rewrite(YNy sys en _(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Out Site))Here).
exact(system_builder_key _ _ _ _ _ _ Geo). }
destruct Geo as[BufKey Ord Bound Buf Align Bend Floor].
pose proof(proj1 Ord)as O.
pose proof Prior as((BsG&_) & (idx&hp&key&j&bl&tab&_&_&_&_&_&_&_&Arr&_&BG&_&Sp&_) &_).
rewrite BsG in BG;injection BG as<-.
assert(DirLow:floor<=w2n dir).
{ destruct Cat as(hc&pts&rs&zs&os0&fs0&ix&Hc&Dir&Blocks&Trans&GroupC&StrongC&Apart&N0&Width0&Low0&Ready0&Area&Scratch0&Spec&Floors&_);exact(proj1 Floors). }
assert(Ms:sourceBase<=w2n msg).
{ pose proof Rt as(_&_&_&_&_&_&_&BL&TL&MF&_).
assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
pose proof(proj1(proj2(Fields(pl+n2w 48)%w(or_introl eq_refl))))as Low.
rewrite Yq in Low by(pose proof(w2n_lt bs);lia).
assert(Wide:forall a,wanted a ->(104<=w2n a/\w2n a+8<=floor) /\ Yew owns(N.max(w2n nib+64)(w2n YG))bs arr buf a).
{ intros a[Old|(L&S&Nib)];[exact(Fields a Old)|].
specialize(Nib nib).
rewrite<-(YjX input ctxt s0 k sys YaY en D(reached_trans _ _ _ _ _ _ Out Site)Here)in Nib.
specialize(Nib Ni).
assert(104<=w2n YG)by(vm_compute;discriminate).
unfold Yew;split;[lia|].
split;[lia|split;[lia|split;[left;lia|split;[left;lia|]]]].
exists(n2w 88:word 64),(w2n bs+80-88);split.
- left;left;left;right;right;right;right;right;split;reflexivity.
- unfold YD;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Selected:forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a).
{ intros a W;pose proof(proj1(Wide a W));destruct W as[H0|[H0 _]];[right;exact H0|left;lia]. }
destruct(YhcI input ctxt s0 k out sys en t tailfin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address wanted D(Yaa _ _ _ D)Out(reached_trans _ _ _ _ _ _ Site Here)ltac:(lia)DirBuf Ord ltac:(lia)PL BO BOend(fun a W=>proj1(Wide a W))Selected Ms Init KB Ni ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Bend Align Stable(fun a W=>proj2(Wide a W))U P ltac:(lia)Cb Rb Arr Buf Floor(reached_trans _ _ _ _ _ _ Out Site)Here BufKey O ltac:(lia)Ret Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Inc)as(b&final&hp0&outer&sources&Build&BRun&Fr&Dir&Nil&SafeRows&End).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Fr|split;[exact Dir|split;[exact Nil|split;[exact SafeRows|]]]]]].
intros Sites;destruct(End Sites)as(CacheMark&Index&Rows&Output&_&_&Post).
destruct(Post(fun _ W=>or_introl W))as(Catalog&Words).
split;[exact CacheMark|split].
{ exists en,t,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
refine(conj Tail(conj Name(conj Inc(conj Mark(conj Last(conj _(conj Journal(conj Early(conj Packet(conj _(conj Rows(conj Output(conj(fun a H=>Words a(or_introl H))Catalog))))))))))))).
- constructor;assumption.
- unfold bytes in Len;lia. }
split;[|exact Words].
intros Sponge Next.
assert(Visit:reached sys_body sys Yn5 t)by(eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya t(strlit "out")packet)by(unfold Ya;rewrite(Yil _ _ _ _ Inc);exact Name).
pose proof(YaP _ _ _ _ Visit)as VisitTime;rewrite Run,Mark in VisitTime;cbn[snd]in VisitTime.
assert(EntryMap:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
apply(Yov last returned bs Last).
exact(YhcJ start t last lower rv bs tx packet stop msg fence first _ Sponge EntryMap(Yaa _ _ _ D)U P(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Visit))OutM Mark ltac:(lia) (proj1 Catalog)Packet ltac:(unfold bytes in Len;lia) (or_intror(conj eq_refl eq_refl))(Index Next)).
Qed.
End QcA5.
Module QcA6.
Import Qb8r Qb8q Qan Q3C QzC Qbq7 Qaa Qb7s Qb7v Qboq QU QF5 QnJ Qee Q8h Qj5 QbD Qb6B QbSH QbRL Qno Qc30 Qb8k QEj QHk Qag Qev Qb5 Q1J Qc98 Qb8m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb3 Qdw Qas Qd8 Qck Qai QbU QfF QZ QaH QU QaG Qab QN QT QJ QG Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbqw QaH Qck Q80 Q6E.
Import Qc30 QzU FrameIterationWork QaF Qlx Qb63.
Import QN Qb5X QfF Qb8 QvS Qb7v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qab QT QJ.
Open Scope N_scope.
Import QaD QZ Qas Qb3 QU QbU QeN Qcv QJ.
Import alignment.
Import QzC Qht Qai.
Import panLang.
Import QzC Qae.
Import Qyq QCP QvS.
  Import QB8 QuN Qt5 Qai Qya.
Import list.
Import pan_commonProps.
Import Qae QaD QU QT QJ QZ Qas.
Import Base.
Import words alignment.
Import QT QU Qab QJ Qae.
Import Qb3 QaD QG Qht QeN Qas QvS QbpG.
Import Qyq QuJ Qya QzC QuN Qtz Qr3 QB8 QZ Qc40 QzU Qlx QnJ Qb7v QdB Qyg QKn QaCw QbU Qt5.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qc6U Qc6Y.
  Import Qc43 Qaf QSa Qd5 Qaid Q5P Qcb Qan QG QY Qac Qah Qb4 QoP QaU Qc6a Qayo Qbr9 QbrA Qwm QaT Qaa Qau Qc6b QHk Qb8Y Qc6P Qc99 QMu QbqN QbqM Qat QcA5 Qlx QQ Qab.
Theorem YhcL input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->Yvc Yk2 beacon sys ->reached QG.entry_call start sys_body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbR beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->exists after tailfin child msg before mark last packet tx log buf dir floor fence first target stop address,YNN after tx log address/\fresh_keep_h sys after tx/\ Ya after(strlit "msg")msg/\YbF after msg/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached sys_body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached sys_body sys Yec before/\Ya before(strlit "out")packet/\ evaluate(YaY,before)=(None,mark) /\evaluate(Yn5,mark)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ Ya sys(strlit "target")target/\system_builder_geometry sys bs tx arr buf floor/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let wanted:=scan_words start pl bo in let FrameOK:=slab_kept dir buf sys before \/Yezo start sys lower dir buf in let Shared:=(FrameOK \/slab_kept dir buf sys tailfin) /\Ye3 tailfin bs arr/\YvI tailfin bs in let Common:=Shared/\YbF tailfin msg in let Inv:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in let Goal:=QcA3.mark_cache_ready start sys mark bs arr packet/\YNZ sys fin rv bs pl rows n bo arr cell/\linked_beacon_return before fin bs/\(forall a,wanted a ->memory mark a=memory before a)in(exists launch launched head endrun ret,reached YaA after Ycj launch/\ evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) /\ YkC launch child/\YF launch child/\YaV launch bs tx msg fence first owns/\ reached Ycj launch driver head/\evaluate(driver,head)=(Some(panSem.Return ret),endrun) /\ Yj tailfin=Yj endrun/\YHc head tx log address/\ YaV head bs tx msg fence first owns/\Inv head/\(Ycs head/\(forall ev,YF head ev ->Yad head ev) /\Y4h head/\((forall ev,YF head ev ->YdU head ev) /\YJF head) /\(forall ev,YF head ev ->Yl head ev 112=panSem.Word msg)) /\Ysm msg tx head/\YhVg head tx/\lower<=clock endrun/\ (forall parent,packet_live head head parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)) /\ let Live:=Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in((forall x y,reached driver head Ybo x ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybo,x)=(None,y) ->lower<=clock y ->Yeum head x y ->~Yev3 x ->Inv x ->Ycs x ->driver_orders bs pl bo msg tx head x ->Live x ->((Inv y/\driver_orders bs pl bo msg tx head y) /\Yeuf bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)y) /\(Ya y(strlit "go")(n2w 0) \/Ycs y/\Live y)) -> (forall x y(op:word 8),reached driver head Yz x ->eval x Yar=Some(ValWord(w2w op)) ->~Ye6 x op ->evaluate(Yz,x)=(None,y) ->lower<=clock y ->Inv x ->Ycs x ->driver_orders bs pl bo msg tx head x ->Live x ->(Inv y/\driver_orders bs pl bo msg tx head y) /\Ycs y/\(~YeuU x ->Live y)) ->Inv tailfin/\Inv before/\Ysm msg tx tailfin/\Yf0S sys lower pl bo/\ (forall a,Yf0k head bs pl bo a ->memory endrun a=memory head a) /\ Yeuf bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)tailfin) /\ ((exists ep fin0,mapped ep/\Yh3Q bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)ep(w2n packet+96) /\evaluate(YoO,ep)=(None,fin0) /\Yj tailfin=Yj fin0) ->Inv tailfin ->Inv before ->Common ->Yb7 tailfin tx ->exists b final hp0 outer sources,reached YaY before Ybb b/\ evaluate(Ybb,b)=(None,final) /\Yj b=Yj before/\ Yhu b tx hp0 outer sources/\ ((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) ->sources=nil) /\ (forall r,List.In r sources ->Yaw r=32 ->cache_safe_row tailfin r) /\ ((wanted(pl+n2w 48)%w/\ Yh2t b bs pl tx msg fence first(YSQ before dir buf packet) /\ forall(_:exists v,YgF sources v),YhZZ b bs pl msg sources/\ forall mid,reached Ybb b Ybf mid ->let Loop:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\Yjp u bs tx buf arr) /\YbA u msg) /\Ymf b u tx wanted/\YjN mid u tx in(forall s X,reached Ybf mid(Yh guestFn_idx_start_storage)s ->Done s ->YlA s msg ->Loop X s ->Yc3 s bs tx buf arr msg owns X ->YOa mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->Ynr s tx addr) ->YP5 start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Loop(Ygb s t X)t ->Yc3 t bs tx buf arr msg owns(Ygb s t X) ->Yhf t hp0 sources(Ygb s t X) ->YOa mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygb s t X)sources)) ->Goal))).
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell.
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YhSN input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)as(First&Frame&Pair).
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YTr sys fin rv(YN _ _ C0 _ _ Root)Run)as(ptr&Operand).
destruct(YdZZ input ctxt s0 k sys lower ptr D Root Operand Cut U P)as(out&si&pl' &bs' &hp&_&_&Out&Site&_).
destruct(YhVp input ctxt s0 k out beacon sys fin lower bs pl rows n bo arr cell rv D Beacon First Frame Out Site U P Time Run Pair Cell)as(after&tailfin&child&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&MsgA&WarmA&Journal&At&Child&Tail&Name&Both&End&Clock&Target&Geo&Packet&Span96&Publish&TxKeep&Branch).
assert(Len:96<=w2n stop-w2n packet)by lia.
rewrite system_incorporate_shape in Both.
destruct(YaG YaY Yn5 _ _ _ eq_refl Both)as(mark&Inc&Mark).
exists after,tailfin,child,msg,before,mark,last,packet,tx,log,buf,dir,floor,fence,first,target,stop,address.
split;[exact AF|];split;[exact TA|];split;[exact MsgA|];split;[exact WarmA|].
split;[exact Journal|split;[exact At|split;[exact Child|]]].
split;[exact Tail|split;[exact Name|split;[exact Inc|split;[exact Mark|]]]].
split;[exact End|split;[exact Clock|split;[exact Target|split;[exact Geo|]]]].
split;[exact Packet|split;[exact Span96|]].
intros owns wanted FrameOK Shared Common Inv Goal.
destruct(Yh4U input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Time Run Pair Cell)as(a2&f2&c2&b2&p2&A2&T2&B2&O2&D2&E2&K2&G2).
destruct(Yh4X sys after tailfin before a2 f2 b2 child c2 packet p2(YN _ _ C0 _ _ Root)At Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom&Byte&Keep&Keys).
assert(Build:Inv before ->FrameOK ->Yl before dir 24=Word(n2w 0) /\YeNb(fun _ _=>False)buf dir buf before/\YzB before).
{ intros(_& (hpB&parts&recs&zones&os&fs&ix&_& (_&Acc&_) &_) &_)Ok.
exact(YhVw input ctxt s0 k beacon sys before fin rv lower dir buf D Beacon Entry Root U P Time Run Tail(system_builder_key _ _ _ _ _ _ Geo)Acc Ok). }
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(InitScan:Inv before ->Yb7 tailfin tx ->YbF tailfin msg ->Yl before dir 24=Word(n2w 0) ->YeNb(fun _ _=>False)buf dir buf before ->YzB before ->let X:=YSQ before dir buf packet in YNV before bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ Yc3 before bs tx buf arr msg owns X).
{ intros Published Fields Warm Zero Slab Pairs.
pose proof(proj1 Published)as(_&_&_&_&_&_&_&_&TF&_).
assert(Bs:88<=w2n bs)by(pose proof Prior as((_&PlLow&Lo&_) &_);lia).
apply(YhVv sys before bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Published Pairs Geo Bs(or_intror(conj eq_refl eq_refl))Len Packet);[| |exact Zero|exact Slab].
- apply(Yic tailfin before tx Fields).
intros spec I;pose proof(YDh spec I).
unfold Yl;apply TxKeep;unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
- pose proof(w2n_lt stop).
refine(Ysb tailfin before msg ltac:(lia)_ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold YD in Within;rewrite Yq in Within by lia;lia. }
destruct Branch as(launch&launched&head&endrun&ret&Visit&Launch&Quiet&Active&Group&Head&Drive&E&Seed&Joint&Placed&Orders&Marks&_).
pose proof(Yf0L head bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Joint)as Initial.
exists launch,launched,head,endrun,ret.
split;[exact Visit|split;[exact Launch|split;[exact Quiet|split;[exact Active|split;[exact Group|]]]]].
split;[exact Head|split;[exact Drive|split;[exact E|split;[exact Seed|split;[exact(proj1 Joint)|split;[exact Initial|]]]]]].
assert(EndTime:lower<=clock endrun).
{ pose proof(YaP _ _ _ _ At)as T;rewrite Run,Child in T;cbn[snd]in T.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Visit Head))as R.
rewrite Child,Drive in R;cbn[snd]in R;lia. }
split;[exact Placed|split;[exact Orders|split;[exact Marks|split;[exact EndTime|]]]].
assert(Low:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Sp;lia).
pose proof(Yg9X bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head owns(proj1 Joint)(fun _ _ W=>or_introl W)Low Seed)as Packets.
split;[exact Packets|].
intros Live;split.
{ intros Done Step.
assert(B80:w2n bs+80<=w2n log)by exact(YhQ8 input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log D Out Site Cut U P Pair Geo Journal).
pose proof Seed as(_&Addr&AfterLog&_).
assert(LS:Live head).
{ destruct(Packets child)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as Seen.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yf0P head endrun ret lower bs pl rows n bo arr tx log buf cell dir floor msg fence first owns address(w2n packet+96) (driver_orders bs pl bo msg tx head)Low B80 AfterLog Addr LS(fun _ _ W=>or_introl W) (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Seen))Initial(conj Orders(fun _ _=>eq_refl)) (proj1 Placed) (Yf0n bs pl bo msg tx head) (fun x y hp _ _ H Keep G=>Yf0o head x y bs pl rows n bo arr tx log buf msg fence first packet stop hp H Keep(proj1 G))Done Step Drive EndTime)as((EndInv&EndOrders&Early) &Returned).
pose proof(Yf0N endrun tailfin bs pl rows n bo arr tx log buf cell dir msg fence first floor owns E EndInv)as Final.
assert(Cs:code sys=Yi)by exact(YN _ _ C0 _ _ Root).
assert(Kt:keeps_key(Yag true)Yht YaA=true)by(vm_compute;reflexivity).
assert(St:FLOOKUP(globals before)(Yag true)=FLOOKUP(globals tailfin)(Yag true)).
{ rewrite(proj1(YeNf sys before _ Cs Tail)).
rewrite(Yao _ _(proj1 system_keeps_builder_globals)(YaA,after)(YN _ _ Cs _ _ At)Kt _ _ Child).
symmetry;exact(proj1(YeNf sys after _ Cs At)). }
assert(Mt:mapped tailfin)by exact(YI _ _ _ _ Child(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)At)).
pose proof(YhZX tailfin before bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Mt Final Packet(or_intror(conj eq_refl eq_refl))Len Dom Byte Keep Keys St)as Published.
split;[exact Final|split;[exact Published|split;[exact(Y8f msg tx endrun tailfin(f_equal(@memory _ _)E)EndOrders)|]]].
split;[|split;[exact Early|];exact(Yeug bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)endrun tailfin E Returned)].
exact(Yf0U input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell rv head endrun ret D Beacon First Frame Out Site U P Time Run(YetH sys bo arr pl rows n bs cell Pair)Cell Seen Drive(fun a W=>Early a(or_introl W))). }
intros Result Final Pub((SlabCase&Rows&Em) &Warm)Fields.
pose proof(YhZW tailfin before bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(proj1 Final)(proj1(proj2 Final))Packet(or_intror(conj eq_refl eq_refl))Dom Byte ltac:(intros h H a _ Ap;apply Keep;intros i I E0;subst a;pose proof(w2n_lt stop);rewrite Yq in Ap by lia;lia)Rows)as Rb.
assert(Ok:FrameOK).
{ destruct SlabCase as[Ok|Old];[exact Ok|left].
pose proof(proj1 Final)as(_&_&_&_&_&_&_&_&TxEnd&Fence&_).
pose proof(w2n_lt stop);pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo).
intros a Lo Hi;rewrite Keep;[exact(Old a Lo Hi)|].
intros i I E0;subst a;rewrite Yq in Hi by lia;lia. }
destruct(Build Pub Ok)as(Zero&Slab&Pairs).
pose proof(InitScan Pub Fields Warm Zero Slab Pairs)as Scan.
destruct Pub as(_&Cat& (Cb&_)).
exact(YhcK input ctxt s0 k out beacon sys before mark tailfin last fin after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower first(n2w 0)address target rv child D Out Site Beacon Local First Frame Target Pair Cell Geo Journal Run Time Tail Name Inc Mark End U P(ex_intro _ _(conj(fun _ _ I=>I)Scan))Cb Rb At Child(or_intror(or_intror Result))Len Packet Cat Zero Warm Fields Em).
Qed.
End QcA6.
Module QcA7.
Import Qef.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QaB Q3o Qasc Qev QT Qb7s QU Qvg QaM QQ QHT Qac QJ Qab Qfv QN Qa1 QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YqM:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Qbpj ProtectedGlobal.
Section Completed.
Context {F:Type}(en:state 64 F)(addr buf:word 64).
Hypothesis M:mapped en.
Hypothesis Fit:w2n buf+64<=dimword 64.
Local Definition complete p:=forall s t rv,reached index_body en p s ->Ya s(strlit "addr")addr ->Ya s(strlit "kb")buf ->evaluate(p,s)=(Some(panSem.Return rv),t) ->(globals t=globals s/\Yh2D buf s t) \/Yh2E en buf t rv.
Local Lemma complete_key p q:YvZ p ->falls_through p=true ->complete q ->complete(Seq p q).
Proof.
intros Piece Fall Next s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaG _ _ _ _ _ Fall Run)as(u&Put&Tail).
destruct(YKo s u buf p Piece(proj1 Ms)K Fit Put)as(Loc&Around).
destruct(Next u t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))ltac:(unfold Ya;rewrite Loc;exact A)ltac:(unfold Ya;rewrite Loc;exact K)Tail)as[(Global&D&B&Keep)|Done];[left|now right].
destruct(evaluate_invariants _ _ _ _ Put)as(Dom&_&Byte&_).
split.
- rewrite Global;apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yuj k 5)p _ s u _(proj1 Ms)Put).
destruct Piece as[->|[->| ->]];reflexivity.
- split;[now rewrite D|split;[now rewrite B|intros a J;rewrite(Keep a J);exact(Around a J)]].
Qed.
Local Lemma complete_lookup retshape args g e:complete(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yq7 true))).
Proof.
intros s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(proj1 Ms)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(Ysl(set_locals ls(dec_clock s))mid val(proj1 Ms)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yj pre=Yj s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
destruct(Ye5d _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit&Body)].
- left;pose proof(eq_trans Exit(eq_trans Hit Fr))as E.
split;[exact(f_equal(@globals 64 F)E)|].
exact(conj(f_equal(@memaddrs 64 F)E)(conj(f_equal(@be 64 F)E)(fun z _=>f_equal(fun a=>memory a z)E))).
- right.
assert(Loc:forall n,n<>strlit "m" ->FLOOKUP(locals pre)n=FLOOKUP(locals s)n).
{ intros n Ne;unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
destruct(Ye5b true index_body en pre last addr buf rv(proj1 M)Visit ltac:(unfold Ya;rewrite Loc by discriminate;exact A)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Body)as(g0&mid0&u&z&val0&_&_&_&_&AtU&_&KB&Alloc&Ez&Cz&_).
exists u,z;exact(conj AtU(conj KB(conj Alloc(conj(eq_trans Exit Ez)(eq_trans Cl Cz))))).
Qed.
Theorem YhcM t rv:Ya en(strlit "addr")addr ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->evaluate(index_body,en)=(Some(panSem.Return rv),t) -> (globals t=globals en/\Yh2D buf en t) \/Yh2E en buf t rv.
Proof.
intros Addr Key Run.
pose proof(reached_root index_body en)as At.
destruct(YDA _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
change(FLOOKUP(globals en)Ybm=Some x)in Read;rewrite Key in Read;injection Read as<-.
assert(Ex:Yj t=Yj last)by(rewrite Final;reflexivity).
assert(Cl:clock t=clock last)by(rewrite Final;reflexivity).
lazymatch type of Tail with evaluate(?q,?st)=_=>assert(P:complete q); [|destruct(P st last rv Visit ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr])ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity])Tail)as[(Global&D&B&Keep)|(u&z&Au&Ku&Ev&Ez&Cz)]]end.
- repeat first[solve[apply complete_lookup]|apply complete_key;[unfold YvZ;auto 6|reflexivity|]].
- left;rewrite Final;exact(conj Global(conj D(conj B Keep))).
- right;exists u,z;exact(conj Au(conj Ku(conj Ev(conj(eq_trans Ex Ez)(eq_trans Cl Cz))))).
Qed.
End Completed.
End QcA7.
Module QcA8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QdO QeX Qld QEf QiL Qau QQ Qae QeB.
Open Scope N_scope.
  Lemma YhcN {F}(s t:state 64 F)h top dir parts records zones(old next:word 64->N->Prop):YcW s h dir parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yn t top ->w2n h<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall b len,YeW s h dir parts records zones b len ->forall a,YD b len a ->memory t a=memory s a) -> (forall p k,old p k ->YcP parts records zones p k) -> (forall p k,next p k ->old p k \/ (w2n h<=w2n p/\24<=k/\w2n p+k<=w2n top)) ->exists more,YpJ h parts records zones more records zones/\ YcW t top dir more records zones/\ forall p k,next p k ->YcP more records zones p k.
Proof.
intros Cat M D B Pt Grow Name Keep Prev Origin.
destruct(N.le_gt_cases(w2n h+24)(w2n top))as[Large|Small].
- exists(YqW parts h top);split.
+split;[intros b l P;now left|split;[intros ad R;now left|intros b l R;now left]].
+split;[exact(YqC s t h top dir parts _ records zones Cat M D B Pt Grow(or_intror(conj eq_refl Large))Name Keep)|].
intros p k J;destruct(Origin p k J)as[Old|(Low&Wide&End)].
*destruct(Prev p k Old)as((b&l&P&A) &Rest).
split;[exists b,l;split;[now left|exact A]|exact Rest].
*destruct Cat as(_&_&_&Fit&_&Lists).
destruct Lists as[_ Rows _ _ _ Limit].
split;[exists h,(w2n top-w2n h);split;[right;auto|lia]|split].
-- intros ad R;destruct(Rows ad R)as(b&l&S&U&V).
pose proof(Fit b l S);left;lia.
-- intros ad j b l R Z;pose proof(Limit ad j b l R Z);left;lia.
- exists parts;split;[apply Y7t|split].
+exact(YqC s t h top dir parts _ records zones Cat M D B Pt Grow(or_introl eq_refl)Name Keep).
+intros p k J;destruct(Origin p k J)as[Old|(Low&Wide&End)];[exact(Prev p k Old)|lia].
Qed.
End QcA8.
Module QcA9.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN QeR Qab QJ QaJ Qae Qad.
Open Scope N_scope.
Import Qbh Qbm QbE Qdq Qa0 Qa9 QaR QaT.
Import QMF QlC.
Lemma YhcO {F}(s t:state 64 F)bs tx msg fence first hp stop(owns X:word 64->N->Prop) (oldParts next:word 64->N->Prop):Y7 s bs tx msg fence first(fun b n=>owns b n \/oldParts b n) ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Yj7 s bs tx msg owns X ->Ycf X s t -> (forall p k,next p k ->oldParts p k \/ (88<=w2n p/\24<=k/\w2n hp<=w2n p/\w2n p+k<=w2n stop)) ->Y7 t bs tx msg fence first(fun b n=>owns b n \/next b n).
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
intros Stop Al Span BG TG Dom Byte Cover Kept Origin.
assert(Small:Ydn s hp owns((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Rd&Gap).
split;[exact Rd|intros u k b n J;exact(Gap u k b n(or_introl J))]. }
assert(Keep:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp old fresh warm Ptr Block Tx Warm Small a C)as(p&l&J&W);exact(Kept p l a J W). }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|]].
-- pose proof(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byte(fun r b len a I Seg W=>Keep a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ b(ex_intro _ len(conj I(conj Seg W))))))))))as After.
split;[|exact(proj2 After)];intros r I;destruct(proj1 After r I)as(Rd&Gap).
split;[exact Rd|intros p k q l[J|J]S].
++exact(Gap p k q l(or_introl J)S).
++destruct(Origin p k J)as[Prev|(_&_&Low&_)].
**exact(Gap p k q l(or_intror Prev)S).
**destruct(proj1(proj1 Gr r I))as(Base&_&Wide&Live).
pose proof(YcE s hp _ _ _ _ Live Base Wide q l S).
right;lia.
-- intros b len[J|J].
++pose proof(Bounds b len(or_introl J));lia.
++destruct(Origin b len J)as[Old|New];[pose proof(Bounds b len(or_intror Old))|];lia.
Qed.
End QcA9.
Module QcAA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qb5 Qas QeX Qb3 Qlq Qat Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import QeK.
Import QcA8 QcA9 Qb7F QeB QlC QMF Qad QQ Qb5C Qa9 QcC QcF.
Import list.
Definition YhcP {F}(s:state 64 F)dir(X Y:word 64->N->Prop)h parts records zones:= (forall b n,YeW s h dir parts records zones b n ->X b n) /\ (forall p k,Y p k ->YcP parts records zones p k) /\ forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s h ix ->Yau Y ix.
Lemma YhcQ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)h top(X old next:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u(Y:word 64->N->Prop)extra=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun b k=>owns b k \/Y b k)extra in mapped s ->Reg s old(YhcP s dir X old) ->Yn s h ->Yn t top ->aligned 3 top ->w2n h<=w2n top<=w2n Yy ->Yj7 s bs tx msg owns X -> (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s h ix ->forall b n,YV ix b n ->X b n) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->Ycf X s t -> (forall p k,next p k ->old p k \/ (88<=w2n p/\24<=k/\w2n h<=w2n p/\w2n p+k<=w2n top)) ->Reg t next(fun hp ps rs zs=>(forall p k,next p k ->YcP ps rs zs p k) /\ forall ix,FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo ix)) ->YaB t hp ix ->Yau next ix).
Proof.
intros owns Reg M(Rt&Catalog)H P Al Span Cover Ic Names D B Keep Origin.
split.
- exact(YhcO s t bs tx msg fence first h top owns X old next Rt H P Al Span(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))D B Cover Keep Origin).
- assert(Pre:Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YhcP s dir X old)).
{ split;[exact(YeA s bs tx msg fence first _ _ Rt(fun _ _ J=>or_introl J))|exact Catalog]. }
destruct Catalog as(hp&a&r&z&os&fs&index&Ptr&_&_&_&_&_&_&Name&_&_&Rd&_).
assert(hp=h)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
refine(proj2(Yexg s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first h top X _(fun hp ps rs zs=>(forall p k,next p k ->YcP ps rs zs p k) /\ forall ix,FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo ix)) ->YaB t hp ix ->Yau next ix)M Pre H P Al Span Cover _ Ic Names D B Keep)).
intros parts records zones o f(Read&Prot&Gap)Dir _ _ _ _.
destruct(YhcN s t h top dir parts records zones old next Dir M D B P(proj1 Span) (Names _(or_intror(or_intror(or_introl eq_refl)))) (fun p l J a=>Keep p l a(Read p l J))Prot ltac:(intros p k J;destruct(Origin p k J)as[O|N0];[now left|right;lia]))as(more&Growth&Cat&Safe).
exists more,records,zones;split;[exact Growth|split;[exact Cat|split;[exact Safe|]]].
intros ix N0 R.
rewrite Names,Name in N0 by(cbn;tauto);injection N0 as Eq.
assert(After:YaB t top index).
{ pose proof Rd as(Base&W&Wide&Live).
refine(conj Base(conj W(conj Wide _))).
refine(Ygu s t h top _ _ _(table_lanes index)_ Live(proj1 Span)W eq_refl D B _).
intros b len x J;exact(Keep b len x(Ic index Name Rd b len J)). }
assert(index=ix)by(exact(Yba t top top index ix(YaQ t top index After)(YaQ t top ix R)Eq)).
subst ix;intros p k q l J S;destruct(Origin p k J)as[Old|(_&_&Low&_)].
+exact(Gap index Name Rd p k q l Old S).
+right;exact(N.le_trans _ _ _(YesS s h index Rd q l S)Low).
Qed.
End QcAA.
Module QcAB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD QbpJ Qb5 Qas QeH QeB Qb3 QcF Qlq QkM QqA Qbh Qau Qat QlC QayT Qae QcC.
Open Scope N_scope.
Import alignment.
Import QbpV QcAA QMF.
Theorem YhcR {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s h ->Yh1b s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Yh1a msg st item in Y4n s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun X=>Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun p k=>owns p k \/Y p k)(YhcP s dir X Y) /\Yz7 s h buf X/\Yau X item/\Yau(YV st)item).
Proof.
intros L PL B O A K F0 H(Named&Size&Live&Loc&Gap&Order&Runtime&hp&parts&records&zones&old&fresh&index&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Shield&Clear) &Last).
assert(hp=h)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
intros owns Y.
pose proof(Yen s bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)Runtime)as Base.
split;[exact Base|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R.
pose proof Runtime as(top&os&fs&ws&P&_&_&Bt&Tf&Fm&_&_&_&_&Block&Tx&Warm&Gr&_).
assert(top=h)by(unfold Yn in P,H;rewrite H in P;now injection P);subst top.
set(X:=Yh1C s h bs tx msg pl bo owns dir parts records zones ix).
split.
{ split;[exact Runtime|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
split;[intros b len C;do 5 right;left;exact C|exact(conj Shield Clear)]. }
assert(Disjoint:forall b len p k,X b len ->Y p k ->YU b len p k).
{ intros b len p k C J;destruct(Order p k J)as(Low&Tx0&Msg&Buf).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YU in*;lia.
- destruct(Shield p k J)as(Cov&Rec&Lists).
pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(YDN s h dir parts records zones p k Cat Cov Rec Lists b len D);unfold YU in*;lia.
- pose proof(Clear ix N R p k b len J I);unfold YU in*;lia.
- assert(oo=os)by(apply(Yif s h h bs _ _ _ B0 Block);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(Yif s h h tx _ _ _ T0 Tx);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws)by(apply(Yif s h h msg _ _ _ W0 Warm);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(proj2(proj1 Gr q InQ)p k b len(or_intror J)S);unfold YU in*;lia. }
split;[|split;[|exact Gap]].
- exists st;refine(conj Named(conj Size(conj(Live h H)_))).
intros b len p k[C|(-> & ->)]Seg;[exact(Disjoint b len p k C(or_introl Seg))|exact(proj2(proj2(proj2(Order p k(or_introl Seg))))) ].
- intros b len p k C Seg;destruct(Loc p k Seg)as[(StartP&EndP)|High].
+assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
assert(index=ix)by(apply(Yba s h h index ix(YaQ s h index Ready)(YaQ s h ix R));rewrite N in Name;now injection Name).
subst ix.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YU;lia.
*pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(Ywb s h dir parts records zones floor Cat Floor b len D);right;lia.
*pose proof(ready_segments_above s h index R b len I);right;lia.
*pose proof(proj2(proj1 Gr0 q InQ)_ _ b len Q S)as Away.
destruct(proj1(proj1 Gr0 q InQ))as(Bq&_&Wq&Rq).
pose proof(YcE s h _ _ _ _ Rq Bq Wq b len S).
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Away;lia.
+exact(Disjoint b len p k C(or_intror(conj Seg High))).
Qed.
Lemma YhcS {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Yh1a msg st item in 88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s h ->Yh1b s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->exists X,Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun p k=>owns p k \/Y p k)(YhcP s dir X Y) /\ Yz7 s h buf X/\Yau X item/\ (forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\w2n pl<=w2n b/\YU b len buf 64) /\ Yj7 s bs tx msg owns X/\ (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s h ix ->forall b n,YV ix b n ->X b n).
Proof.
intros owns Y L PL B O A K F0 H R.
destruct(Yh1G s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K F0 H(YhcR s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K F0 H R))as(X& (Reg&Live&Gap&_) &Bounds&Cover&_&Ic&_).
exists X;exact(conj Reg(conj Live(conj Gap(conj Bounds(conj Cover Ic))))).
Qed.
End QcAB.
Module QcAC.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qas QT Qag Qan Qah QQ Qc1 Qac Qai Q6S QJ Qab QY Qau Qat QG Qb9y Qae Qad.
Open Scope N_scope.
Import QbOX QbR QqW Qzj Qb7s Qa9 Qcr.
Import QcAB QcAA QbpV Qbpj QbrD Qbpa.
Theorem YhcT input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret ws item X st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya1 start ws ->YbY s hp ws item ->YhF s ws bs pl msg X item ->Yh1b s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yh1b t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next/\ YbY t top ws next/\YhF t ws bs pl msg(Ygb s t X)next.
Proof.
intros Decl start Sys At U Pair H Al Low Limit Nib NB SB PL B O A K F0 Bs Work Ready Data Res Run Time.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in SB;lia).
destruct(YhcS s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K F0 H Res)as(Y&Reg&_&Away&Bounds&Cover&Ic).
destruct Res as(Named&Size&Live&Loc&Gap&Order&_).
pose proof(proj1 Reg)as(h&_&_&_&Ptr&_&_&_&Tx&FM&MF&FH&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(Yxv s ws bs pl msg X(YdL msg item)item Data(fun p l J _=>J))as Exact.
destruct(Yh4c input ctxt s0 k sys s t bs pl msg hp nib lower ret ws item _ st Decl Sys At U Pair H Al Low Limit Nib ltac:(lia)ltac:(lia)Bs ltac:(lia)ltac:(lia)Named(Live hp H)ltac:(intros p l J;pose proof(proj1(Order p l(or_introl J)));lia)Work Ready Exact Gap Run Time)as(top&next&P&Al' &Span&Name' &Live' &Gap' &WC&DM).
exists top,next;split;[exact P|split;[exact Al'|split;[exact Span|split]]].
2:{ split;[exact WC|].
pose proof Data as(_&_&_&_&_&_&_&InX).
refine(Yxv t ws bs pl msg _ _ next DM _).
intros p l _[J|J];[left;exact(InX p l J)|now right]. }
destruct DM as(_&_&_&_&_&_&Loc' &Origin).
split;[exact Name'|split;[exact Size|split]].
- intros x Pt;unfold Yn in Pt,P;rewrite P in Pt;injection Pt as<-;exact Live'.
- split;[exact Loc'|split;[exact Gap'|split]].
+intros p l[J|J];[exact(Order p l(or_introl J))|].
destruct(Origin p l J)as[Old|(_&_&From&_)].
*exact(Order p l(or_intror Old)).
*pose proof(From hp H);unfold YU;lia.
+assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(YhcQ s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top Y(Yh1a msg st item)(Yh1a msg st next)Ms Reg H P Al' Span Cover Ic _ D Byte _ _).
*intros key In;pose proof ProofBatch0104.Qbpa.storage_witness_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|cbn in In|-*;tauto].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
*pose proof(YEZ input ctxt s0 k sys s hp ws item lower Y Decl Sys At U Pair H Limit Work Ready Away ltac:(rewrite Run;exact Time))as Sites.
intros p l a J C;pose proof C as(Q&E);destruct(Bounds p l J)as(F&W&End&Front&_).
apply(Yf46 input ctxt s0 k sys s t ret nib hp a lower Y Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists p,l;auto|exact Sites|exact Run|exact Time].
*intros p l[J|J];[left;now left|].
destruct(Origin p l J)as[Old|(Q&W&From&To)];[left;now right|].
right;exact(conj Q(conj W(conj(From hp H)(To top P)))).
Qed.
End QcAC.
Module QcAD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas Qau Qat Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import QbpV QQ Qb5C Qa9 QcC QcF.
Import list.
Import QcAA QcAB Qb5B QzS Qac QU QG QJ Qag Qb6v Qb7s Qcr.
Import SourceSemantics.
Open Scope N_scope.
Theorem YhcU {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)h ws st item ret:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhT true)s ->88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s h ->sourceBase<=w2n h ->aligned 3 buf ->Ya s(strlit "kb")buf ->Yh1b s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->YbY s h ws item ->evaluate(YhT true,s)=(Some(panSem.Return ret),t) ->exists next,Yh1b t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop next item.
Proof.
intros M Base Root L PL B O A K F0 H Low Align KB Res Cache Run.
destruct(YhcS s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K F0 H Res)as(X&Reg& (ix&Name&Width&R&Gap) &_&Bounds&Cover&Ic).
destruct Res as(Nst&Size&Live&Loc&Apart&Order&_).
assert(ix=st)by(apply(Yba s h h ix st(YaQ s h ix R)(YaQ s h st(Live h H)));rewrite Name in Nst;now injection Nst).
subst ix.
pose proof(proj1 Reg)as(hp&_&_&_&H0&Al&Max&_&Tx&FM&MF&FH&_).
assert(hp=h)by(unfold Yn in H0,H;rewrite H in H0;now injection H0);subst hp.
assert(Entry:YesO st h buf X s).
{ exists h,st;exact(conj H(conj Al(conj(conj(N.le_refl _)Max)(conj Name(conj Width(conj R(conj Gap(conj eq_refl(or_introl eq_refl))))))))). }
destruct(YesQ initial(YhT true)s h buf X M Base Root ltac:(intros p k J;pose proof(Bounds p k J);lia) (fun p k J=>proj2(proj2(proj2(proj2(Bounds p k J)))))ltac:(lia)ltac:(lia)Align Low st s t ret(reached_root _ _)KB Entry Run)as((top&next&Ptr&Atop&Span&Named&SizeN&Ready&_&Addr&Orig) &Kept).
assert(Origin:forall p k,YV next p k ->YV st p k \/ (88<=w2n p/\24<=k/\w2n h<=w2n p/\w2n p+k<=w2n top)).
{ intros p k Seg.
destruct(Yeyb s t h top(YV st)st next H Ptr Ready Addr Orig(fun _ _ S=>S)p k Seg)as[J|(J&Wide&From&To)].
- now left.
- right;exact(conj J(conj Wide(conj(From h H)(To top Ptr)))). }
exists next;split;[exact Named|split;[exact SizeN|split]].
- intros x P;unfold Yn in P,Ptr;rewrite Ptr in P;injection P as<-;exact Ready.
- split;[exact Loc|split].
+intros p k q l Seg S;destruct(Origin p k Seg)as[J|(_&_&Fresh&_)].
*exact(Apart p k q l J S).
*destruct Cache as(_&_&_&_&Rd);right;exact(N.le_trans _ _ _(YesS s h item Rd q l S)Fresh).
+split.
*intros p k[Seg|J];[|exact(Order p k(or_intror J))].
destruct(Origin p k Seg)as[J|(_&_&Fresh&_)].
-- exact(Order p k(or_introl J)).
-- unfold YU;lia.
*destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YhcQ s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h top X(Yh1a msg st item)(Yh1a msg next item)Ms Reg H Ptr Atop Span Cover Ic _ D Byte Kept _).
-- intros key In;pose proof Qb6v.storage_allocation_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
-- intros p k[Seg|J];[|left;now right].
destruct(Origin p k Seg)as[S|S];[left;now left|now right].
Qed.
End QcAD.
Module QcAE.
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
Import QqW Qbpj QbrB QbrC QbpV QbpY QbpW Qev QT Qag Qb7s QU Qaw Qan Qah Qboq QnM QQ Qac Qai Q6S QJ QaU QbR Qab QY QN Qau Qat QG Qo3 Qaya QayT Qae QdZ Qcr.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Import Qc99 QcA7 QcAC QcAD.
Theorem YhcV input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->aligned 3 buf ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ynr en tx addr ->Yh1b en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->YhF en ws bs pl msg X item ->Yn en hp ->YbY en hp ws item ->w2n ws+40<=w2n bs ->Ya1 start ws ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->forall Y q,YhF t ws bs pl msg Y q ->exists st',Yh1b t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' q.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K F0 Align KB Key ArgIx R Data Ptr Cache End Work Run Y q Q.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(Yaa _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(BM:w2n buf+64<=w2n msg).
{ destruct R as(_&_&_&_&_&_& (_&_&_&_&_&_&_&_&Tf&Fm&_) &_);lia. }
destruct(YhcM en addr buf Me ltac:(pose proof(w2n_lt msg);lia)t rv Key KB Run)as[(Gl&Scratch)|(u&last&Hit&LocalK&Ev&E&Cl)].
- pose proof(Yh2G en t ws bs pl msg X item buf L ltac:(lia)BM Data Scratch)as AtT.
pose proof(YhZY t ws bs pl msg _ _ item q AtT Q)as Eq;subst q.
destruct Scratch as(Dom&Byte&Keep).
exists st;exact(Yh1d en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Me R ltac:(lia)K Gl Dom Byte Keep).
- pose proof(YQ0 t last ws bs pl msg Y q L(eq_sym E)Q)as LastData.
pose proof(reached_trans _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->Yn z h ->scan_words en z bs msg item ->YhF z ws bs pl msg X item/\YbY z h ws item).
{ intros p z h Site H Words.
refine(Yh4b en z ws bs pl msg X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)index_body en p z(proj1 Me)ltac:(vm_compute;reflexivity)Site)). }
destruct(Yh1l en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx R Hit)as[(R1&Words)|(before&mid&val&Seen& (R1&Words) &Mark&Exit)];pose proof R1 as(Named&Size&Live&Loc&Gap&Order& (h&os&fs&ws0&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&Bs&_) &_);assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia);assert(Floor:forall b len,YV st b len ->w2n bs<=w2n b/\YU buf 64 b len)by(intros b len J;destruct(Order b len(or_introl J))as(A0&_&_&Away);split;[lia|exact Away]).
+destruct(Prefix _ _ _ Hit H Words)as(DataU&CacheU).
destruct(Yh4a start u last h buf rv bs msg st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia)BM ltac:(lia)Align LocalK DataU CacheU Named Size(Live h H)Floor Gap Ev)as(Final&_).
pose proof(YhZY last ws bs pl msg _ _ item q Final LastData)as Eq;subst q.
destruct(YhcU start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h ws st item rv M Base Root L PL B O A K F0 H Low Align LocalK R1 CacheU Ev)as(st' &New).
exists st';exact(Yh1d last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' item(YI _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E) (f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
+destruct(Prefix _ _ _ Seen H Words)as(DataB&CacheB).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(YjX input ctxt s0 k sys Ycy before D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
pose proof(YaP _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd]in Clock.
destruct(YhcT input ctxt s0 k sys before mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h nib lower val ws item X st D Sys Site U Pair H Al Low Lim ltac:(now rewrite Eq)ltac:(lia)Front PL B O A K F0 Bs Work CacheB DataB R1 Mark ltac:(lia))as(top&next&P&Al' &Grow&Rmid&WC&DM).
pose proof Rmid as(Name' &_&Ready' &_&Gap' &_).
pose proof(Ready' top P)as Live'.
pose proof(Yh1d mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next(YI _ _ _ _ Mark(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site)))Rmid ltac:(lia)K(f_equal(@globals 64 _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit) (fun a _=>f_equal(fun z=>memory z a)Exit))as Ru.
assert(Pu:Yn u top)by(change(Yn(Yj u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal(@globals 64 _)Exit);rewrite<-Gu in Name'.
destruct(Yh4a start u last top buf rv bs msg st ws pl(Ygb before mid X)next M Base Root Pu Al' (proj2 Grow)ltac:(lia)L PL ltac:(lia)BM ltac:(lia)Align LocalK(YQ0 mid u ws bs pl msg _ next L Exit DM)(Yyt mid u top ws next Exit WC)Name' Size(QayT.ready_frame mid u top st Exit Live')Floor Gap' Ev)as(Final&G).
pose proof(YhZY last ws bs pl msg _ _ next q Final LastData)as Equal;subst q.
destruct(YhcU start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top ws st next rv M Base Root L PL B O A K F0 Pu ltac:(lia)Align LocalK Ru(Yyt mid u top ws next Exit WC)Ev)as(st' &New).
exists st';exact(Yh1d last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next(YI _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E) (f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
Qed.
End QcAE.
Module QcAF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qzj Qas Qb3 Qya Qau Qat Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import Qc9C QNk QeK Qr3.
Import QbpV QcF QcC.
  Lemma YhcW {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item st:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Yj9 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yh1b s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item -> (forall p k,YdL msg item p k ->forall q l,Yc9 sources q l ->YU q l p k) ->Yh4Y s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Proof.
intros owns(Reg&_) (Name&_&Ready&_&Apart&_&Rt&hp&parts&records&zones&old&fresh&index&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect&Ix) &IX)Peer.
split.
- intros p k High;split.
+intros q l[S|(h&r&Ptr&N0&Rd&Seg)];[exact(Peer p k High q l S)|].
rewrite Name in N0;injection N0 as Eq.
assert(r=st)by(exact(Yba s h h r st(YaQ s h r Rd) (YaQ s h st(Ready h Ptr))(eq_sym Eq))).
subst r;exact(Apart q l p k Seg(proj1 High)).
+intros h r Ptr N0 Rd q l S.
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ix r N0 Rd p k q l(or_intror High)S);[now right|now left].
- split.
+exact(YeA s bs tx msg fence first _ _ Rt(fun _ _ A=>or_intror(or_intror A))).
+apply(YhZl s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _ Reg).
split;[exact(proj1 Reg)|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact IX].
intros p k High;exact(Protect p k(or_intror High)).
Qed.
End QcAF.
Module QcAG.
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
Import QaD QqW QbrE QbpM Q3C QF5 Qbpe Qbpf Qev Qas QB8 QT Qb7s QU Qb3 Qan QbpE Qya Qboq Qba Qai QJ QN QG QvS Qyq Qr3 QdZ.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Import QcAE QcAF QbrF QNk Qzj Qbpj QMu.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Theorem YhcX input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item rv t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->Yaj bs tx ->aligned 3 buf ->Yc3 en bs tx buf arr msg(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->FLOOKUP(globals en)Ybm=Some(ValWord buf) -> (exists addr,Ya en(strlit "addr")addr/\Ynr en tx addr) ->Yjp en bs tx buf arr ->Yll en bs bo buf(Yc9 sources) ->Yj9 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->YlA en msg ->YhF en ws bs pl msg X item ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yh26 en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->Yh4Y en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->Yj9 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (Ygb en t X) ->forall mid:state 64 HostMemory.HostMemory,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->YOa mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygb en t X)sources.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Ord Align Workspace KB(addr&Key&ArgIx)Prot Peers LoopU Heads Data World Body Run Old Post mid Wmid.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
destruct(YVS en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X(proj1 LoopU)Workspace ltac:(lia)ArrFloor ltac:(lia)B ltac:(pose proof(w2n_lt arr);lia))as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hp&r&ix&Named&Width& (Ix&_) &H&_&_&_&_&_&_&_&_&_&_&_&_&Ret&_).
pose proof(Yh4e en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item World Data Body)as Geometry.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yh1w input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End&Work).
assert(LowWs:sourceBase<=w2n ws)by(pose proof(proj1 Work)as StartWs;change(w2n YG)with 2701132496 in StartWs;unfold sourceBase;lia).
pose proof(Yh1N en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item hp r LowWs End Ord ltac:(lia)Prot Peers H Ret Geometry)as Route.
destruct(Yh1u en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Route)as(st&Res).
pose proof(Yh2B en ws bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X item hp LoopU Data World H)as Cache.
pose proof(Yxv en ws bs pl msg X(YdL msg item)item Data(fun p k J _=>J))as Exact.
destruct(Yh4d input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YdL msg item)ws item st addr hp rv t D Sys At Time U Pair Nib Front PL B O A K Align KB Key ArgIx Res Exact H Cache End Work Run)as(next&Result).
destruct(YhcV input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t D Sys At Time U Pair Nib Front PL B O A K ltac:(lia)Align KB Key ArgIx Res Data H Cache End Work Run _ next Result)as(st' &New).
split;[exact L|exists ws,next;split;[exact Wmid|split]].
- pose proof Data as(_&_&_&_&_&_&_&Owned).
refine(Yxv t ws bs pl msg _ _ next Result _).
intros p len _[J|J];[left;exact(Owned p len J)|now right].
- apply(YhcW t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ sources next st' Post New).
destruct Result as(_&_&_&_&_&_&_&Origin).
intros p len High q l S;destruct(Origin p len High)as[J|(_&_&Fresh&_)].
+exact(proj1(proj1 Old p len J)q l(or_introl S)).
+pose proof(proj1(Peers hp r ix H Ret Named Width Ix)q l S)as(_&_&Bound&_).
left;exact(N.le_trans _ _ _ Bound(Fresh hp H)).
Qed.
End QcAG.
Module QcAH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaT Qc40 QuJ QZ Qaz Qaa QaE QHk Qc41 Qau QhN.
Open Scope N_scope.
  Definition YhcY(bs tab log buf a:word 64):Prop:= (w2n log+YP<=w2n a/\w2n a+8<=w2n buf) \/a=(bs+n2w 32)%w \/a=(tab+n2w 56)%w.
Definition YpH {F}(s t:state 64 F)bs tab log buf:=forall a,YhcY bs tab log buf a ->memory t a=memory s a.
Lemma YJE {F}(s t u:state 64 F)bs tab log buf:YpH s t bs tab log buf ->YpH t u bs tab log buf ->YpH s u bs tab log buf.
Proof. intros A B a P;rewrite(B a P);exact(A a P). Qed.
Lemma YhcZ {F}(sys after t:state 64 F)bs tab log buf env bo dir:w2n log+YP<=w2n env ->w2n env+8<=w2n bo ->w2n bo+88<=w2n dir ->w2n bo+88<=w2n buf ->slab_kept dir buf sys after ->YgA after bs tab ->YpH after t bs tab log buf ->Yl t bo 24=Yl after bo 24/\memory t env=memory after env/\ slab_kept dir buf sys t/\YvI t bs.
Proof.
intros L E B D Slab Root Keep.
split;[unfold Yl;apply Keep;left;rewrite Yq by(pose proof(w2n_lt buf);lia);lia|].
split;[apply Keep;left;lia|].
split.
- intros a Lo Hi;rewrite(Keep a);[exact(Slab a Lo Hi)|left;lia].
- exact(YhSI after t bs tab Root(Keep _(or_intror(or_introl eq_refl))) (Keep _(or_intror(or_intror eq_refl)))).
Qed.
  Definition YCW(buf:word 64):word 64:=n2w(w2n buf-128).
Lemma Yhca(buf:word 64):128<=w2n buf ->w2n(YCW buf)+128=w2n buf.
Proof.
intros B;unfold YCW;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt buf);lia);lia.
Qed.
Lemma Yhcb {F}(s:state 64 F)bs arr buf:w2n(YE bs)<=w2n arr+128 ->w2n arr+128<=w2n buf ->Ye3 s bs(YCW buf) ->Ye3 s bs arr.
Proof.
intros L H Rows hp items B R q I b n Seg.
pose proof(Rows hp items B R q I b n Seg)as A.
unfold YU,Yds in*;rewrite Yhca in A by lia;lia.
Qed.
End QcAH.
Module QcAI.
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
Import Qb8m QcAH QQf Qbi QTr QhN Qdw QN Qau Qat Qaz QuJ QdB Qa0 QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yhcc {F}(s:state 64 F)tx specs fresh:Yb7 s tx ->List.Forall2(YaU s tx)specs fresh -> (forall spec,List.In spec specs ->List.In spec tx_rows) ->forall q,List.In q fresh ->w2n tx+72<=w2n(Yo q).
Proof.
intros O B;induction B as[|spec r rest rs Bind More IH];intros Sub q I;[contradiction|].
destruct I as[<-|I].
- exact(O spec _(Sub spec(or_introl eq_refl))(proj2(proj1 Bind))).
- apply IH;[intros i J;apply Sub;right;exact J|exact I].
Qed.
Definition band_owns owns bs buf:=YOr owns(YE bs)(YCW buf).
Theorem Yhcd {F}(s:state 64 F)bs tx msg fence first owns buf:YaV s bs tx msg fence first owns ->Ysm msg tx s ->88<=w2n(YE bs) ->w2n(YE bs)+64<=w2n buf ->w2n buf<=w2n tx ->Ye3 s bs(YCW buf) ->YaV s bs tx msg fence first(band_owns owns bs buf).
Proof.
intros(h&os&fs&ws&Ptr&A&Max&B&T&Fm&M&H&Bs&Ts&O&R&W&Group&ND&Bounds) ((WA&WK) &Tx)Low Fit End Rows.
pose proof(Yhca buf ltac:(lia))as Eq.
exists h,os,fs,ws;repeat match goal with|- _/\ _=>split;[assumption|]end.
split;[|split;[exact ND|intros b len[I|[-> ->]];[exact(Bounds b len I)|unfold Yds;lia]]].
apply Yei2;[exact Group|].
assert(Warm:Yfnx s msg fence)by(intros i[->| ->];lia).
intros q I b len Seg.
pose proof(YtX s h q b len(YaQ s h q(proj1(proj1 Group q I)))Seg)as L.
apply in_app_or in I as[J|J].
- apply in_app_or in J as[K|K].
+assert(Go:forall r,List.In r os ->YaB s h r).
{ intros r Ir;assert(Ir0:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
exact(proj1(proj1 Group r Ir0)). }
exact(Rows h os O Go q K b len Seg).
+pose proof(Yhcc s tx _ fs Tx R(fun _ i=>i)q K).
unfold YU,Yds;lia.
- pose proof(Yfnz s msg fence ws Warm W q J).
unfold YU,Yds;lia.
Qed.
End QcAI.
Module QcAJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qt4 QJ QcAI Qc41 QcAH QbZ QU QaF Qaa FrameIterationWork QbS QQ Qb4 QDv Qab QaR QN Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Definition band_state {F}(head:state 64 F)bs tx msg fence first owns tab log buf(x:state 64 F):=Y7 x bs tx msg fence first(band_owns owns bs buf) /\YpH head x bs tab log buf.
Lemma band_state_frame {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:Yj y=Yj x ->band_state head bs tx msg fence first owns tab log buf x ->band_state head bs tx msg fence first owns tab log buf y.
Proof.
intros E(R&W);split;[exact(Ya0 x y bs tx msg fence first E _ R)|].
intros a A;rewrite(f_equal(@memory _ _)E:memory y=memory x);exact(W a A).
Qed.
Section Step.
Context {F:Type}(head:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop)(tab log buf:word 64).
Let I:=band_state head bs tx msg fence first owns tab log buf.
Theorem Yhce(x y:state 64 F):mapped x ->Ycs x ->YgA head bs tab ->w2n(YE bs)<=w2n buf ->w2n buf<=w2n tx ->evaluate(YR,dec_clock x)=(None,y) ->I x -> (forall mid fin,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,fin) ->Yj y=Yj fin ->I mid ->I fin) -> (forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in reached YR(dec_clock x)Yz a ->eval a Yar=Some(ValWord(w2w op)) ->~Ye6 a op ->evaluate(Yz,a)=(None,u) ->Yj y=Yj u ->I a ->I u) ->I y.
Proof.
intros M Pl Seed Key End Run Ix Finish Dispatch.
destruct(YbN6 _ _(dec_clock x)y(proj1 M)(reached_root _ _)Run)as[(mid&fin&Visit&_&Done&Frame&Call&Y)|(pc&u&Visit&Call&Y)].
- assert(E:Yj y=Yj fin)by(now rewrite Y).
exact(band_state_frame head fin y _ _ _ _ _ _ _ _ _ E(Finish mid fin Visit Frame Done Call E(band_state_frame head x mid _ _ _ _ _ _ _ _ _ Frame Ix))).
- set(a:=Ybp(YaZ(dec_clock x))pc)in*.
assert(Ia:I a)by exact(band_state_frame head x a _ _ _ _ _ _ _ _ _ eq_refl Ix).
assert(E:Yj y=Yj u)by(now rewrite Y).
apply(band_state_frame head u y bs tx msg fence first owns tab log buf E).
destruct(YVI a u Call)as(op&Fetch).
destruct(classic(Ye6 a op))as[Test|Other];[|exact(Dispatch pc u op Visit Fetch Other Call E Ia)].
destruct Pl as(ev&rec&Fr&Low&Gap&St).
destruct Ia as(Rt&W).
split;[exact(proj1(YfLE a u ev rec op bs tx msg fence first _ Test Fetch M Fr Low Gap St Call Rt))|].
destruct Rt as(hp&os&fs&ws&H&_&Max&_&Tx&Fm&Msg&Top&_).
destruct(YH0 a u ev rec hp op Test Fetch M Fr Low Gap St H Max Call)as(_&_&Keep).
destruct Seed as(_&_&Bt&Tk).
intros p A;rewrite Keep;[exact(W p A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Step.
End QcAJ.
Module QcAK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaT Qc40 Qdr QuJ QZ QaE QHk Qc41 QcAH Qb8k Qt5 QBX.
Open Scope N_scope.
Lemma YyX {F}(s t:state 64 F)bs tab log buf:YgA s bs tab ->YpH s t bs tab log buf ->YgA t bs tab.
Proof.
intros(Slot&Root&H)Keep;split;[|split;[|exact H]].
- unfold Yl;rewrite(Keep _(or_intror(or_introl eq_refl)));exact Slot.
- unfold YeB,Yl;rewrite(Keep _(or_intror(or_intror eq_refl)));exact Root.
Qed.
Lemma Yhcf {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling:YFP s bs pl rows n bo arr tx log buf cell dir floor ceiling ->floor<=w2n dir.
Proof.
intros(h&parts&records&zones&old&fresh&ix&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (Lo&_) &_);exact Lo.
Qed.
Theorem Yhcg {F}(sys after t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns env tab:system_builder_geometry sys bs tx arr buf floor ->w2n bo+88<=w2n arr ->w2n log+YP<=w2n env ->w2n env+8<=w2n bo ->YgA sys bs tab ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t ->YpH sys after bs tab log buf ->YpH after t bs tab log buf ->Ye3 t bs(YCW buf) ->Yl t bo 24=Yl after bo 24/\memory t env=memory after env/\ slab_kept dir buf sys t/\Ye3 t bs arr/\YvI t bs.
Proof.
intros Geo BA Low Room Seed(_&Cat&_)Init Keep Rows.
pose proof(Yhcf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cat)as D.
destruct Geo as[_ _ Key Buf _ _ Floor].
assert(Slab:slab_kept dir buf sys after)by(intros a A B;apply Init;left;lia).
destruct(YhcZ sys after t bs tab log buf env bo dir Low Room ltac:(lia)ltac:(lia)Slab(YyX _ _ _ _ _ _ Seed Init)Keep)as(O&E&S&R).
exact(conj O(conj E(conj S(conj(Yhcb t bs arr buf ltac:(lia)Buf Rows)R)))).
Qed.
End QcAK.
Module QcAL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qbm Q0I Qdq QZ QT QU QQ QBC Qbi QaR Qau Qat QhP QaT QbE Qa0 QbNg QbNf.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qc41 Qaa Qaz.
Lemma Yhch {F}(s:state 64 F)bs tx dst old fresh tab:List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yfw6 s bs tx dst ->YgA s bs tab ->exists front item post,old++fresh=front++item::post/\Yo item=dst/\ exists q,List.In q front/\Yo q=tab.
Proof.
intros Block Tx Mark(Slot&_).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre&tail&Pre&Last&Eold).
destruct(Ybv s bs block_rows pre(Build_record_table 32 20 24 32)Pre ltac:(right;right;right;left;reflexivity))as(l&q&u&Eq& ((_&Q) &_)).
change(Yl s bs 32=Word(Yo q))in Q.
assert(Addr:Yo q=tab)by congruence.
assert(InQ:List.In q pre)by(rewrite Eq;apply in_elt).
destruct Mark as[D|(spec&Tin&Mut&D)].
- inversion Last as[|spec r sl ol Br Bnil];subst.
inversion Bnil;subst.
pose proof(proj2(proj1 Br))as Hit.
change(Yl s bs 72=Word(Yo r))in Hit.
exists(l++q::u),r,fresh;split;[rewrite<-app_assoc;reflexivity|split;[congruence|exists q;auto]].
- destruct(Ybv s tx _ _ spec Tx Tin)as(prefix&item&rest&E& ((_&W) &_)).
exists(old++prefix),item,rest;split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|]].
exists q;split;[apply in_or_app;left;rewrite Eold;apply in_or_app;now left|exact Addr].
Qed.
Theorem Yhci {F}(s t:state 64 F)bs tx msg fence first dst key value ret tab(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->Yfw6 s bs tx dst ->Yfw1 s owns dst key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YgA s bs tab -> (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ Yl t tab 56=Yl s tab 56.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Supported ArgD Key Val Run Seed.
destruct(Yhch s bs tx dst old fresh tab Block Tx Slot Seed)as(front&target&post&Rows&Di&q0&Iq&Aq).
set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold tail;rewrite Rows,<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
pose proof(Supported hp target Ptr ltac:(congruence)Rt)as Rq.
assert(Ne:forall q,List.In q(front++tail) ->Yo target<>Yo q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yo front)(map Yo tail)(Yo target)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YDc s hp owns _(target::front++tail) (fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(Yfw4 s t hp owns target(front++tail)key value ret Rq Group Ne Bounds Ptr A Max M ltac:(congruence)Key Val Run)as(top&arrays&P&Al&Span&Origin&Members&Keep).
split;[intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)|].
unfold Yl;apply(Keep tab 88).
- right;exists q0;split;[apply in_or_app;now left|left;auto].
- destruct Seed as(_&_&_&End).
unfold YD;rewrite Yq by(pose proof(w2n_lt(YE bs));lia);lia.
Qed.
End QcAL.
Module QcAM.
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
Import lemmas.
Import alignment.
Import asm.
Import QeO QA1 QbNf Qup Qas QZ QT QU Qaa QQ Qnz Qab QN Qau Qat QaT Qae QcU QbNg Qrz QtJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QcAL QbNj Qc41 Qdr QaR Qbbe.
Lemma Yhcj {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop)outer:owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->Yfw6 s bs tx dst ->mark_key s dst key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YgA s bs outer ->YgA t bs outer.
Proof.
intros B T F0 M R Slot Target D K V Run Seed.
destruct(Yhci s t bs tx msg fence first dst key value ret outer owns B T F0 M R Slot(Yfw2 s owns dst key Target)D K V Run Seed)as(W&E).
destruct Seed as(Name&Root&Low&High).
split;[unfold Yl;rewrite(W bs 80 _ B);[exact Name|unfold YD;rewrite Yq by(pose proof(w2n_lt outer);lia);lia]|].
unfold YeB in*;rewrite E;auto.
Qed.
Lemma Yhck {F}phase(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)outer name key:Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YgA s bs outer ->mapped s ->account_key_phase phase s tx key ->Ya s(strlit name)key ->evaluate(Yep 8 name,s)=(None,t) ->YgA t bs outer.
Proof.
intros Before B Tx F0 Seed M Ready K Run.
pose proof Before as(hp&os&fs&ws&H&A&_&_&_&_&_&_&_&Ts&_).
destruct(YfwC phase s tx key hp H A Ready)as(tab&Slot&Target).
destruct(Ymj s t 8 name tx tab key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx 8=Word tab)by(change(Yl(Yj en)tx 8=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&R&Row&Q);exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj R(conj(YiZ s en h r Entry Row)Q)). }
change(YgA(Yj t)bs outer);rewrite Exit.
exact(Yhcj en fin bs tx msg fence first tab key(n2w 1)ret owns outer B Tx F0 Me(YVh s en _ _ _ _ _ _ Entry Before) (or_intror(ex_intro _(Build_record_table 8 20 24 32)(conj(or_introl eq_refl)(conj(or_introl eq_refl)SlotE))))TargetE T Key V Body ltac:(change(YgA(Yj en)bs outer);rewrite Entry;exact Seed)).
Qed.
Lemma Yhcl {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)outer key result:Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YgA s bs outer ->mapped s ->Yfv s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->YgA t bs outer.
Proof.
intros Before B Tx F0 Seed M Ready K Run.
pose proof Before as(hp&os&fs&ws&H&A&_&_&_&_&_&_&Bs&_).
destruct(YfwE s bs key hp H A Ready)as(tab&Slot&Target).
destruct(Yp7 s t bs tab result(proj1 M)Bs Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en bs 72=Word tab)by(change(Yl(Yj en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&R&Row&Q);exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj R(conj(YiZ s en h r Entry Row)Q)). }
change(YgA(Yj t)bs outer);rewrite Exit.
exact(Yhcj en fin bs tx msg fence first tab key(n2w 1)ret owns outer B Tx F0 Me(YVh s en _ _ _ _ _ _ Entry Before) (or_introl SlotE)TargetE T Key V Body ltac:(change(YgA(Yj en)bs outer);rewrite Entry;exact Seed)).
Qed.
End QcAM.
Module QcAN.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import Qjr QeO QaD QaB QcAM QcAI Qc41 QcAH QeK Qc7 Qas QZ QT Q9Y QU Qdr Qan Qaa Qah Q1v Qgo QS3 QQ QbF Q6t QtJ Qnz QO5 Qx7 QbA4 QYW Q2b Qac Qai Qkt QJ QgY Qab QhN QY Qbh QaJ QaR QQ6 QN Qau QG Qaz Qae Qby QzD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yhcm {F} bs outer(s t:state 64 F):Yj t=Yj s ->YgA s bs outer ->YgA t bs outer.
Proof. intros E Z;change(YgA(Yj t)bs outer);rewrite E;exact Z. Qed.
Lemma Yhcn {F}(s t:state 64 F)bs outer tx msg fence first hp owns:Y7 s bs tx msg fence first owns ->Yn s hp ->w2n(YE bs)+64<=w2n tx -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YgA s bs outer ->YgA t bs outer.
Proof.
intros(h&os&fs&ws&H&_&_&L&T&F1&F2&F3&_)P Key Words(Handle&Root&B&E).
unfold Yn in H,P;rewrite P in H;injection H as<-.
unfold YgA,YeB,Yl in*;pose proof(w2n_lt hp).
rewrite !Words by(rewrite Yq by lia;lia);auto.
Qed.
Theorem Yhco {F} root(start s t:state 64 F)outer key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in mapped start ->reached root start block_lookup_tail s ->RM s ->RO s ->YgA s bs outer ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yfv s bs key ->Ya s(strlit "addr")key ->YIM root start(fun u=>RM u/\RO u/\YgA u bs outer) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\YgA t bs outer.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YqK _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(conj(Ycu s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(conj(YhE s t _ _ _ _ _ _ Frame TablesO)(Yhcm bs outer s t Frame Fz))).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Ycu s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(YhE s mark _ _ _ _ _ _ Entry TablesO)as TmO.
pose proof(Yhcm bs outer s mark Entry Fz)as Fm.
assert(Tz:RM marked/\RO marked).
{ destruct(Yi7 s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- split;[exact(proj1(YdaK mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(Yf4W mark marked bs pl rows n bo arr tx log builder msg fence first owns key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(Ydav mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write)|].
exact(Yf4X mark marked bs pl rows n bo arr tx log builder msg fence first owns key value TmO BsR TxR MsgR Heap Mm Key Write). }
pose proof(Yhcl mark marked bs tx msg fence first owns outer key value TmO BsR TxR MsgR Fm Mm(Yi7 s mark bs key Entry Phase)Key Write)as Fz2.
destruct Tz as(Tz&TzO).
pose proof(Ycu marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(YhE marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb(conj TbO(Yhcm bs outer marked before Next Fz2)))Read)as(Wd&WdO&WdF).
exact(conj(Ycu done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(conj(YhE done_ t _ _ _ _ _ _ Exit WdO)(Yhcm bs outer done_ t Exit WdF))).
Qed.
Local Definition optional_tail_t:=Yoe(Yh guestFn_get_account_optional).
Theorem Yhcp {F} root(start s t:state 64 F)outer key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in mapped start ->reached root start(Yh guestFn_get_account_optional)s ->RM s ->RO s ->YgA s bs outer ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->YIM root start(fun u=>RM u/\RO u/\YgA u bs outer) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\YgA t bs outer.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaG(Yep 8 "addr")optional_tail_t s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
destruct(Yf4N true s u bs pl rows n bo arr tx log builder msg fence first owns key TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO&_).
pose proof(Yhck true s u bs tx msg fence first owns outer "addr" key TablesO BsR TxR MsgR Fz Ms Phase Addr Mark)as Fu.
pose proof(Y3F s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail_t u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YFZ s u key Addr Mark)as Au.
destruct(YzX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(conj(Ycu u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(conj(YhE u t _ _ _ _ _ _ Same RuO)(Yhcm bs outer u t Same Fu))).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycu u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(YhE u mark _ _ _ _ _ _ Entry RuO)as RmO.
pose proof(Yhcm bs outer u mark Entry Fu)as Fm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
destruct(Yf4N false mark marked bs pl rows n bo arr tx log builder msg fence first owns key RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(RmarkO&_).
pose proof(Yhck false mark marked bs tx msg fence first owns outer "addr" key RmO BsR TxR MsgR Fm Mm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))AddrM MarkM)as Fmk.
pose proof(Y3F mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(Yi7 u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
destruct(Yhco root start marked last outer key value bs pl rows n bo arr tx log builder msg fence first owns Map AtBlock Rmark RmarkO Fmk BsR TxR MsgR BlockZ(YFZ mark marked key AddrM MarkM)Witness Read)as(Lm&Lo&Lf).
exact(conj(Ycu last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(conj(YhE last t _ _ _ _ _ _ Exit Lo)(Yhcm bs outer last t Exit Lf))).
Qed.
Lemma Yhcq input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)outer:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->w2n(YE bs)+64<=w2n tx ->YIM(Yh guestFn_get_account)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns/\YgA u bs outer).
Proof.
intros D start Root U P Run Low Sponge P88 KeyGap en last v AtW(Rm&Ro&Fz)Read.
destruct(Yf4d input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl&Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(Yhcn en last bs outer tx msg fence first hp owns Ro H KeyGap Keep Fz).
Qed.
Theorem Yhcr input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first outer(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in reached QG.entry_call start root scope ->reached root scope(Yh guestFn_get_account)s ->RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->YgA s bs outer ->w2n(YE bs)+64<=w2n tx ->YIM root scope(fun u=>RM u/\RO u/\YgA u bs outer) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\YgA t bs outer.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Kp Kb Ka Seed KeyGap Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YMw input ctxt initial k root scope s t ret(fun u=>RM u/\RO u/\YgA u bs outer)D Root Visit(conj Tables(conj TablesO Seed))_ _ _ _ Run).
- intros u v E(A&B&C);exact(conj(Ycu u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(YhE u v bs tx msg fence first owns E B)(Yhcm bs outer u v E C))).
- intros u(Live&_);destruct Live as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A&B&C)Fr;split;[exact(YIP u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(YuI u v bs tx msg fence first owns hp next B Fr)|]].
exact(Yhcn u v bs outer tx msg fence first hp owns B(table_heap_before _ _ _ _ Fr)KeyGap(fun a _ H=>table_older_words _ _ _ _ Fr a H)C).
- intros en last v At Fr Ad(A&B&C)Opt.
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(Yi7 s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(Yhcp root scope en last outer key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.
Theorem Yhcs input ctxt initial k en z ret lower outer buf baseLog region bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->Yak en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfv en bs key ->Ya en(strlit "addr")key ->Y7 en bs tx msg fence first(band_owns region bs buf) ->YgA en bs outer ->w2n(YE bs)+64<=w2n baseLog ->w2n baseLog<=w2n buf ->w2n buf<=w2n tx ->Y7 z bs tx msg fence first(band_owns region bs buf) /\ YpH en z bs outer baseLog buf.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka Rt Seed Gap L B.
set(owns:=band_owns region bs buf)in*.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(YrV en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)as(RMz&ROz&Fz).
split;[exact(YeA z bs tx msg fence first owns O ROz(fun b len Own=>or_introl Own))|].
pose proof Seed as(Name&Root&Bt&Tk).
intros a[Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(YE bs),(Yds(YE bs)(YCW buf)).
split;[left;right;auto|unfold YD,Yds;rewrite Yhca by lia;lia].
- apply Fz;split;[rewrite Yq by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold YD;rewrite Yq by(pose proof(w2n_lt outer);lia);lia].
- destruct(Yhcr input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first outer O D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka Seed ltac:(lia) (Yhcq input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O outer D At U P Run Low Sponge P88 ltac:(lia))Run)as(_&_&_&Final&_).
exact(eq_trans Final(eq_sym Root)).
Qed.
End QcAN.
Module QcAO.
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
Import QeO QbNf QbNg QbNh Qbcd Qc7 Qas QZ QT QU Qrz QaL QQ QJ Qab Qnu QaJ QaR QN Qau Qat QLj QaT Qae QcU.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qjr QeO QaD QcAI Qc41 QcAH QeK Qc7 Qas QZ QT Q9Y QU Qan Qaa Qah QQ QbF Qx7 QYW Qac Qai QJ QgY Qab QhN Qbh QaJ QaR QN Qau QG Qaz Qae Qby QzD.
Import QcAN QcAM Qnu.
Section Owner.
Variable outer:word 64.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>Y7 x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:S.
Local Abbreviation P:=(fun x:S=>YgA x bs outer/\frozen O bs origin x).
Lemma Yhct(s t en fin:S)base off key ret:mapped s ->Yj en=Yj s ->Yj t=Yj fin ->Yfp s base off 20 key -> (forall tab,Yan s base off tab ->Yfw6 en bs tx tab/\Ya en(strlit "t")tab) ->Ya en(strlit "key")key ->Ya en(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->Own s/\P s ->Own t/\P t.
Proof.
intros M Entry Exit(hp&r&H&Slot&R&W&Q)Pick Key V Body(Tables&Seed&I).
destruct(Pick _ Slot)as(A&T).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Target:mark_key en(Yo r)key).
{ exists hp,r;split;[change(Yn(Yj en)hp);now rewrite Entry|].
exact(conj eq_refl(conj(YiZ s en hp r Entry R)(or_intror Q))). }
destruct(Yfw8 en fin bs tx msg fence first _ key(n2w 1)ret O BsR TxR MsgR Me(Ywg s en bs tx msg fence first O Entry Tables)A(Yfw2 en O _ key Target)T Key V Body)as(Final&Protected&_).
split;[exact(Ywg fin t bs tx msg fence first O Exit Final)|].
split.
- apply(Yhcm bs outer fin t Exit).
exact(Yhcj en fin bs tx msg fence first _ key(n2w 1)ret O outer BsR TxR MsgR Me(Ywg s en bs tx msg fence first O Entry Tables)A Target T Key V Body(Yhcm bs outer s en Entry Seed)).
- refine(frozen_owned O bs origin s t _ I);intros b len a B C.
rewrite(f_equal memory Exit:memory t=memory fin), (Protected b len a B C), (f_equal memory Entry:memory en=memory s);reflexivity.
Qed.
Theorem Yhcu root(start s t:S)key ret:mapped start ->reached root start(Yh guestFn_get_account_optional)s ->RM s ->Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) -> (forall x y v,reached root start after_block_read x ->RM x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Own x/\P x ->RM y/\Own y/\P y) ->Own s/\P s ->RM t/\Own t/\P t.
Proof.
intros Map Visit R TxK BlK K Run W I.
refine(Y8D bs pl rows n bo arr tx log builder msg fence first root start Map(fun x=>Own x/\P x)_ _ _ W s t key ret Visit R TxK BlK K Run I).
- intros x y _ E(O0&I0);split;[exact(Ywg x y bs tx msg fence first O E O0)|].
exact(conj(Yhcm bs outer x y E(proj1 I0))(frozen_frame O bs origin x y E(proj2 I0))).
- intros x y addr(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_)_ M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(Ymj x y 8 "addr" tx(Yo row)addr(proj1 M)Ts Slot A Mark)as(en&fin&rv&T&Arg&V&Entry&Body&Exit).
refine(Yhct x y en fin tx 8 addr rv M Entry Exit Q _ Arg V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|]]|exact T].
change(Yl(Yj en)tx 8=Word(Yo row));rewrite Entry;exact(proj2 Slot).
- intros x y addr val(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_)_ M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(Yp7 x y bs(Yo row)val(proj1 M)Bs Slot Mark)as(en&fin&rv&arg&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as<-.
refine(Yhct x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[left|exact T].
change(Yl(Yj en)bs 72=Word(Yo row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.
Theorem Yhcv input ctxt initial k en z ret lower outer buf baseLog region bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->Yak en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,Yfp en tx 8 20 key ->Yfp en bs 72 20 key ->Ya en(strlit "addr")key ->Y7 en bs tx msg fence first(band_owns region bs buf) ->YgA en bs outer ->w2n(YE bs)+64<=w2n baseLog ->w2n baseLog<=w2n buf ->w2n buf<=w2n tx ->Y7 z bs tx msg fence first(band_owns region bs buf) /\ YpH en z bs outer baseLog buf.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka Rt Seed Gap L B.
set(owns:=band_owns region bs buf)in*.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(YrV en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
assert(G:w2n(YE bs)+64<=w2n tx)by lia.
set(R:=fun x=>Yak x bs pl rows n bo arr tx log builder msg fence first/\ Y7 x bs tx msg fence first O/\YgA x bs outer/\frozen O bs en x).
assert(Post:R z).
{ refine(YMw input ctxt initial k(Yh guestFn_get_account)en en z ret R D At(reached_root _ _) (conj RM(conj RO(conj Seed(fun a _=>eq_refl))))_ _ _ _ Run).
- intros u v E(A&X&C&Y);exact(conj(Ycu u v bs pl rows n bo arr tx log builder msg fence first E A) (conj(YhE u v bs tx msg fence first O E X)(conj(Yhcm bs outer u v E C)(frozen_frame O bs en u v E Y)))).
- intros u((hp&os&fs&ws&H&Al&Max&BL&TL&MF&Fst&Limit&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(A&X&C&Y)Fr;split;[exact(YIP u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(YuI u v bs tx msg fence first O hp next X Fr)|split]].
+exact(Yhcn u v bs outer tx msg fence first hp O X(table_heap_before _ _ _ _ Fr)G(fun a _ H=>table_older_words _ _ _ _ Fr a H)C).
+intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first O hp a X(table_heap_before _ _ _ _ Fr)T));exact(Y a T).
- intros u v rv Site Eq Ad(A&Rest)Opt.
refine(Yhcu outer bs pl rows n bo arr tx log builder msg fence first O BsR TxR MsgR en _ en u v key rv(path_mapped _ _ _ _ M At)Site A(YoZ en u tx 8 20 key Eq Kp) (YoZ en u bs 72 20 key Eq Kb) (Ad key Ka)Opt _ Rest).
intros x y val W Rx Read(X&C&Y).
destruct(Yhcq input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O outer D At U P Run Low Sponge P88 G x y val W(conj Rx(conj X C))Read)as(Ay&Xy&Cy).
exact(conj Ay(conj Xy(conj Cy(proj2(proj2(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88 x y val W(conj Rx(conj X Y))Read)))))). }
destruct Post as(_&ROz& (_&Final&_) &Fz).
split;[exact(YeA z bs tx msg fence first owns O ROz(fun b len Own=>or_introl Own))|].
pose proof Seed as(Name&Root&Bt&Tk).
intros a[Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(YE bs),(Yds(YE bs)(YCW buf)).
split;[left;right;auto|unfold YD,Yds;rewrite Yhca by lia;lia].
- apply Fz;split;[rewrite Yq by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold YD;rewrite Yq by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
End QcAO.
Module QcAP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import Qjr QVo QbFs Qlu Q7y QYN QfZ QbWG QEb QbhQ Qdl QbkP Qbgi Q2r QFa QZ QT Qkq Qan Qvo Qaa Qah QrX QaE Qf8 QaV QtB QdJ QdE QQ Qwm Qba Qbu QeU Qac Qai QJ QaU QY QN Qkc QG QMy QdB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QcAJ QcAK QcAO QcAN Qc41 QcAH QbNd Qab Qnc QtD Qaz.
Lemma Y9s {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yjt ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y.
Proof.
intros(_&_&Bt&Tk)Gap EndBuf Dom Byte Keys Words(R&W).
split;[exact(Yji x y bs tx msg fence first _ R Dom Byte Keys Words)|].
pose proof R as(h&_&_&_&_&_&Hi&_&Tx&Fm&M&Top&_).
change(w2n h<=scratchStart)in Hi.
intros a A;rewrite Words;[exact(W a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Theorem Yhcw input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Ycp bs tx msg fence first h target ->Yb7 h tx ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->let P:=fun s=>band_state head bs tx msg fence first region tab log buf s/\ YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\ Yfz h s bs tx msg fence first/\rj_inv h ev rec tail l bs tx msg fence first s/\ Yff s bs pl rows n bo arr tx log builder msg fence first/\ exists a b,Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Seed KeyGap LogBuf EndBuf P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(_&_&_&J0&Ix0&_).
refine(Ygm3 body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&_&_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Cc&Rows&Rec&J&Ix&a&b&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(band_state_frame head x y bs tx msg fence first region tab log buf F Cc)|].
split;[exact(Yc2 x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Rows)|].
split;[exact(YvD h x y _ _ _ _ _ F Rec)|].
exact(conj(Ykm x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkO x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (ex_intro _ a(ex_intro _ b(proj2(YgQ x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx(Cc&Rows&Rec&J&Ix&a&b&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
destruct(Yt0 stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split;[exact(Y9s head x y bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))Words Cc)|].
split;[exact(Yfex stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr St Call Flow Before After Rows)|].
split;[exact(YgMa stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(YuY x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(Ysa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (ex_intro _ a(ex_intro _ b(proj2(YtG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))))).
- intros en z v Site(mid&Fee&Eq)Key(Cc&Rows&Rec&J&Ix&a&b&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yft en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
destruct TK as[Sep|TK].
{ assert(Mode:Yet en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygo en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
destruct(Yhcs input ctxt s0 k en z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1 L)Floor target Kp Kb Key(proj1 Cc) (YyX head en bs tab log buf Seed(proj2 Cc))KeyGap LogBuf EndBuf)as(New&Frame).
split;[exact(conj New(YJE head en z bs tab log buf(proj2 Cc)Frame))|].
split;[exact(YgKd input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor Before After target Kp Kb Key Rows)|].
destruct(YgMW input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg&High).
split;[exact(Yrd h en z _ _ _ _ _ Rec Reg)|].
split;[exact(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)|].
destruct(YfZf input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get)as(I&Lz).
split;[exact I|now exists a,b]. }
assert(FieldsE:Yb7 en tx).
{ apply(Yic h en tx Fields).
intros spec I;pose proof(YDh spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp&_&_&_&_&_&Max&_&Tf&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max.
unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Yt0 YrS h mid ev rec 2%nat None eq_refl(path_mapped _ _ _ _ M Root)Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YTV h en bs tx msg fence first target Rec TK)as KeyE.
destruct(YlJ en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(YgjU input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)as(Iz&Linked&_&Protected&Pass&Marks&Words).
pose proof(Ygm2 en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
destruct(Yhcv input ctxt s0 k en z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1 L)Floor target Kp Kb Key(proj1 Cc) (YyX head en bs tab log buf Seed(proj2 Cc))KeyGap LogBuf EndBuf)as(New&Frame).
split;[exact(conj New(YJE head en z bs tab log buf(proj2 Cc)Frame))|].
split;[exact(Ygrd input ctxt s0 k lower sys en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items target v D M Sys Visit U V Rows Before After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(Yrd h en z _ _ _ _ _ Rec _);intros owns O;exists owns;exact(conj(Pass owns O)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End QcAP.
Module QcAQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qlu Q7y QbWg Qdl QbNd QFa QZ QT Qan Qvo QaF Qah QaE QaV QtB QdJ QQ Qba Qbu QeU Qac Qai Qct QJ Qab QY QN QG QdB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QcAP QcAJ Qc41 Qaz.
Theorem Yhcx input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->Ycp bs tx msg fence first s target ->Yb7 s tx ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Lo J Ix L Seed KeyGap LogBuf EndBuf Prefix Rows Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Both:forall h y r,reached main sys(Yh guestFn_op_selfbalance)h ->Yj h=Yj s ->evaluate(Yh guestFn_op_selfbalance,h)=(r,y) ->Yah r ->Ya9 y ev rec/\band_state head bs tx msg fence first region tab log buf y/\ YbN y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{
intros h y r Site Eq Run Good.
destruct(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) & (_&Lh) &Ih).
pose proof(Yc2 s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yl h ev 112=Word cm)by(unfold Yl;rewrite Mem;exact C).
assert(Th:Yl h cm 32=Word target)by(unfold Yl;rewrite Mem;exact Target).
assert(RegH:Yfz s h bs tx msg fence first).
{ refine(YvD s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:Yb7 h tx).
{ apply(Yic s h tx Fields);intros;unfold Yl;now rewrite Mem. }
pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Prefix)as Cache.
assert(Id:Yfz h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(Yhcw input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items head region tab buf D Sys Site U V Time Floor Order Before After N Lim Ch Th(Ymd bs tx msg fence first s h target RegH TK)FieldsH Seed KeyGap LogBuf EndBuf(conj Cache(conj Bh(conj Id(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh)))))))Run Good)as(Cy&By&_&Jy&_).
exact(conj(proj1(proj1(proj1 Jy)))(conj Cy By)). }
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y[F|(_&Dom&Byte&Keys&_)]Words Old.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Old).
- exact(Y9s head x y bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Dom Byte Keys Words Old). }
refine(proj1(proj2(Yfvr Q Keep main sys s t ev rec 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items(or_introl eq_refl)At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r S E R G;destruct(Both h y r S E R G)as(A&C0&B);exact(conj B(conj C0 A)).
Qed.
End QcAQ.
Module QcAR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbFw QbEY QbCW QcAJ Qc41 QU QaF Qaa FrameIterationWork QbS Qlh QQ Qb4 QJ Qab QtD QY QN QG Qaz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Definition Yhcy(op:word 64):Prop:=YfI4 op=true \/YfZp op=true.
Theorem Yhcz input ctxt s0 k(head a out:state 64 HostMemory.HostMemory)bs tx msg fence first(owns:word 64->N->Prop)tab log buf op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->Ycs a ->YgA head bs tab ->w2n(YE bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->Yhcy op ->eval a Yar=Some(ValWord op) ->evaluate(Yz,a)=(None,out) ->band_state head bs tx msg fence first owns tab log buf a ->band_state head bs tx msg fence first owns tab log buf out.
Proof.
intros D start Site(ev&rec&Fr&Low&Gap&St) (_&_&Bt&Tk)Key Before End Pfx Check Fetch Call(Rt&Old).
destruct(Y99 input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof Rt as(hp&_&_&_&H&_&Hi&_&Tx&Fm&M&Top&Bs&_).
rewrite Bs in B;injection B as<-.
change(w2n hp<=scratchStart)in Hi.
assert(Frame:(forall j,List.In j Yjt ->FLOOKUP(globals out)j=FLOOKUP(globals a)j) /\ forall p,w2n ws+640<=w2n p ->w2n p+8<=scratchStart ->memory out p=memory a p).
{ destruct Check as[C|C].
- exact(proj2(YfSs input ctxt s0 k a out ev rec op ws D Site C Fetch Fr Low Gap St W Call)).
- exact(proj2(YfZv input ctxt s0 k a out ev rec op ws D Site C Fetch Fr Low Gap St W Call)). }
destruct Frame as(Keys&Keep).
split.
- destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
apply(YfZx a out bs tx msg fence first _ _(w2n ws+640)Rt Rt(or_introl Pfx)Fit); [apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|].
intros h Hp x X Y;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Keep x X ltac:(lia)).
- intros p A;rewrite<-(Old p A);apply Keep;destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Definition Yhd0 {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:=let I:=band_state head bs tx msg fence first owns tab log buf in(forall mid fin,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,fin) ->Yj y=Yj fin ->I mid ->I fin) /\ (forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in reached YR(dec_clock x)Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Yhcy(w2w op) ->evaluate(Yz,a)=(None,u) ->Yj y=Yj u ->I a ->I u).
Theorem Yhd1 input ctxt s0 k(head x y:state 64 HostMemory.HostMemory)bs tx msg fence first(owns:word 64->N->Prop)tab log buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR(dec_clock x) ->mapped x ->Ycs x ->YgA head bs tab ->w2n(YE bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->evaluate(YR,dec_clock x)=(None,y) ->band_state head bs tx msg fence first owns tab log buf x ->Yhd0 head x y bs tx msg fence first owns tab log buf ->band_state head bs tx msg fence first owns tab log buf y.
Proof.
intros D start At M Pl Seed Key Before End Pfx Run Ix(Finish&Dispatch).
apply(Yhce head bs tx msg fence first owns tab log buf x y M Pl Seed ltac:(lia)End Run Ix Finish).
intros pc u op a Site Fetch NotPlaced Call E Ia.
destruct(classic(Yhcy(w2w op)))as[Check|Other].
- assert(Pa:Ycs a).
{ destruct Pl as(ev&rec&Fr&Lo&Gap&St);exists ev,rec;exact(conj Fr(conj Lo(conj Gap St))). }
exact(Yhcz input ctxt s0 k head a u bs tx msg fence first owns tab log buf(w2w op)D(reached_trans _ _ _ _ _ _ At Site)Pa Seed Key Before End Pfx Check Fetch Call Ia).
- exact(Dispatch pc u op Site Fetch NotPlaced Other Call E Ia).
Qed.
End QcAR.
Module QcAS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q1E QbW1 QcAR QcAJ QbW0 QbnE QbU8 Qc8R QfY Qc41 QeJ QzF Qf3 QbW7 Qbm Qdq QZ QT QU Qan QaF Qaa FrameIterationWork QbS QQ QaH Qba Qai Qb4 QJ Qab QtD QY QN Qgn QG Qaz QaT Qae QbEZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
  Lemma Yhd2 {F}(head s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)tab log buf:YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 -> (forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall hp a,Yn s hp ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->YgKD bs log a ->YR2 bs a ->memory t a=memory s a) ->band_state head bs tx msg fence first owns tab log buf s ->band_state head bs tx msg fence first owns tab log buf t.
Proof.
intros(_&_&Bt&Tk)Gap Hi End Pfx K Keys Dom Byte W(Rt&Old).
pose proof Rt as(h&_&_&_&Ptr&_&_&_&Tx&Fm&M&Top&_).
pose proof(w2n_lt h)as Cap.
split.
- apply(YfTC s t bs tx msg fence first _ _ Rt Rt(or_introl Pfx) (or_introl K)ltac:(unfold Yaj;split;lia)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte| |].
+intros row In;unfold Yl;apply(W h _ Ptr).
all:assert(Off:record_offset row+8<=56 \/record_offset row=72)by(apply in_app_or in In as[Orig|[<-|[]]];[left;pose proof(YjB 56 block_rows eq_refl row Orig);lia|right;reflexivity]).
all:unfold YgKD,YR2;rewrite Yq by lia;lia.
+intros hp H a L A Safe;apply(W hp _ H);[lia|exact A|intros _ _;exact Safe|right;lia].
- intros a P;rewrite<-(Old a P);apply(W h _ Ptr).
all:unfold YgKD,YR2;destruct P as[Inside|[-> | -> ]];try rewrite Yq by lia;lia.
Qed.
Definition Yhd3 {F}(s:state 64 F)(op:word 8):Prop:=w2n op=64 \/ (Ylf op \/w2n op=92) \/Ynd s(w2n op).
Theorem Yhd4 input ctxt s0 k sys head s t lower(op:word 8)bs pl rows n bo arr tx log buf address msg fence first lo(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yis start pl ->YOT start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n bs ->Ycs s ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->Yhd3 s op ->eval s Yar=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->band_state head bs tx msg fence first owns tab log buf s ->band_state head bs tx msg fence first owns tab log buf t.
Proof.
intros D start main M U P Root Path At Time Fund Digits KeyFloor PL Sp Pl Seed Key Hi End Pfx K Kind Fetch Run I.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(proj1 I)as(h&os&fs&ws&Ptr&_&Max&Bt&Tx&Gap&Mt&Top&Bs&_).
change(w2n h<=scratchStart)in Max.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
destruct Kind as[Hash|[Ar|MemOp]].
- unfold w2w in Fetch;rewrite Hash in Fetch.
destruct Pl as(ev&rec&Fr&Low&Ge&St).
destruct(YgKF start s t ev rec _ bs M(reached_trans _ _ _ _ _ _ Root Site)ancestor_byte_checked Fetch Fr Low Ge St Bs ltac:(lia)Run)as(_&Keys&Mem).
refine(Yhd2 head s t bs tx msg fence first owns tab log buf Seed Key Hi End Pfx K Keys Dom Byte _ I).
intros hp a H _ Bound _ Away;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;apply Mem;auto;lia.
- destruct(YgKR input ctxt s0 k sys s t op bs pl tx msg fence first _ log D M Root Site Ar Fetch Run Digits KeyFloor PL Key(proj1 I)Pl)as(_&Keys&_&_&Mem).
refine(Yhd2 head s t bs tx msg fence first owns tab log buf Seed Key Hi End Pfx K Keys Dom Byte _ I).
intros hp a H L Bound Safe _;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;apply Mem;auto;lia.
- destruct(YhYa input ctxt s0 k sys head s t lower(w2n op)h bs pl rows n bo arr tx log buf address msg fence first lo D M U P Root Path At Time Fund Ptr Max Pl MemOp Fetch Run)as(_&Keys&_&_&Mem).
refine(Yhd2 head s t bs tx msg fence first owns tab log buf Seed Key Hi End Pfx K Keys Dom Byte _ I).
intros hp a H L Bound _ _;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;apply Mem;lia.
Qed.
Definition Yhd5 {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:=let I:=band_state head bs tx msg fence first owns tab log buf in(forall mid fin,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,fin) ->Yj y=Yj fin ->I mid ->I fin) /\ (forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in reached YR(dec_clock x)Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Yhcy(w2w op) ->List.In(w2n op)Yf2 ->evaluate(Yz,a)=(None,u) ->Yj y=Yj u ->I a ->I u).
Theorem Yhd6 input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first lo(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yis start pl ->YOT start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n bs ->Ycs x ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->Yhd5 head x y bs tx msg fence first owns tab log buf ->Yhd0 head x y bs tx msg fence first owns tab log buf.
Proof.
intros D start main M U P Root Path At Time Fund Digits KeyFloor PL Sp Pl Seed Key Hi End Pfx K(Fin&Disp).
split;[exact Fin|].
intros pc u op a Site Fetch Unpriced NotArith Call E Ia.
assert(Fa:YvN start head a lower bs pl rows n bo arr tx log buf address msg fence first lo)by exact Fund.
destruct(classic(Yhd3 a op))as[Kind|Other].
- assert(Pa:Ycs a).
{ destruct Pl as(ev&rec&Fr&Low&Gap&St);exists ev,rec;exact(conj Fr(conj Low(conj Gap St))). }
exact(Yhd4 input ctxt s0 k sys head a u lower op bs pl rows n bo arr tx log buf address msg fence first lo owns tab D M U P Root Path(reached_trans _ _ _ _ _ _ At Site)Time Fa Digits KeyFloor PL Sp Pa Seed Key Hi End Pfx K Kind Fetch Call Ia).
- unfold Yhd3 in Other.
assert(Case:YIE(w2n op))by exact(YgBh a op ltac:(tauto)ltac:(tauto)ltac:(tauto)Unpriced).
destruct(YgEY a(w2n op)ltac:(tauto)Case)as[W|(_&Bad)].
+exact(Disp pc u op Site Fetch Unpriced NotArith W Call E Ia).
+destruct(YVW start head a lower bs pl rows n bo arr tx log buf address msg fence first lo Fa)as(_&_&Safe).
contradiction(Safe _ Bad).
Qed.
End QcAS.
Module QcAT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QbNs QZn Qas QZ QT QU Qwr Qvo QaE QiN QQ Qhl Qac QbO QJ Qab QbM8 QlH QN Qau Qat QG Qaz QaT Qae QcU Qad Qbbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb55 QQf QaJ QNc.
  Lemma Yhd7 {F}(s t:state 64 F)hp tab key rv r(base limit:word 64):mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->88<=w2n base ->w2n base+24<=w2n limit ->w2n limit<=w2n hp ->w2n limit<=w2n tab ->Yo r=tab ->YaT s hp r ->Y1C hp r key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key -> (evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t) \/ (exists value,Ya s(strlit "value")value/\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t))) ->forall a,w2n base<=w2n a ->w2n a+8<=w2n limit ->memory t a=memory s a.
Proof.
intros M H Al Hi Low Bt Bound Order A R Key T K Run.
set(X:=fun b len=>b=base/\len=w2n limit-w2n base).
assert(G:Ydn s hp X[r]).
{ split.
- intros q[<-|[]];split;[exact(proj1 R)|].
intros b len c n[-> ->]Seg;pose proof(YtX s hp r c n(proj1 R)Seg)as Le;rewrite A in Le.
unfold YU;lia.
- intros q u[<-|[]] [<-|[]]Ne;contradiction. }
assert(ND:List.NoDup(map Yo[r]))by(constructor;[simpl;tauto|constructor]).
destruct(YesF s t hp X[r]tab key rv r M H Al Hi G ND ltac:(intros b n[-> ->];lia) (or_introl A)A R Key T K Run)as(_&_&_&_&_&_&_&Keep&_).
intros a L U;apply(Keep base(w2n limit-w2n base)a(conj eq_refl eq_refl));unfold YD;lia.
Qed.
Theorem Yhd8 {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:mapped start ->YbN s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) -> ((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\ evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/ (reached QG.entry_call start(Yh guestFn_jdel)s/\ evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->88<=w2n bs ->w2n tx<=w2n tab ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n tx -> ~(w2n log<=w2n x<w2n log+YP) ->memory t x=memory s x.
Proof.
intros Ms Facts Before After Slot T K Cases Low Floor x X Lo Away.
destruct Facts as(prior& (rn&N&_&D&_&R&O&_) &_).
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log YP)by(left;left;unfold YbE;right;right;right;left;right;split;reflexivity).
assert(Buf:owns(YE bs)64)by(left;left;unfold YbE;right;right;right;left;left;left;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&MF&FH&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEM QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgWC s en bs tx log msg fence first hp next _ rn tab owns M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
pose proof(YfwV en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)as Un.
pose proof(proj2(Yf1O en tab _ next r Un Hen A(proj1 Tr)))as Reg.
rewrite(f_equal(@memory _ _)Ft:memory t=memory fin).
refine(eq_trans _(Jf x ltac:(left;lia)Away)).
exact(Yhd7 en fin next tab _ rv r bs tx(path_mapped _ _ _ _ Ms AtE)Hen Aln(proj2 Span)Low ltac:(lia)ltac:(lia)Floor A Tr Reg Te Ke(or_intror(ex_intro _ value(conj Ve Ev)))x X Lo).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YfrL QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+injection Same as Mem Glob.
now rewrite Mem.
+destruct(YgWC s en bs tx log msg fence first hp next _ rn tab owns M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
pose proof(YfwV en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)as Un.
pose proof(proj2(Yf1O en tab _ next r Un Hen A(proj1 Tr)))as Reg.
rewrite(f_equal(@memory _ _)Ft:memory t=memory fin).
refine(eq_trans _(Jf x ltac:(left;lia)Away)).
exact(Yhd7 en fin next tab _ rv r bs tx(path_mapped _ _ _ _ Ms AtE)Hen Aln(proj2 Span)Low ltac:(lia)ltac:(lia)Floor A Tr Reg Te Ke(or_introl Ev)x X Lo).
Qed.
End QcAT.
Module QcAU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QFa QbO3 Qas QU QME QwW Qvo QgJ QaE QQ Qk2 Qaf Qaq QbME QJ QN QG Qaz QaA QanS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Import QZ QcAT.
Theorem Yhd9 {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:let args:=Yfwr::Var Local(strlit "k")::rest in let site:=panLang.Call(Some(None,None))f args in let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya u(strlit "k")(YE bs) ->YbN u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->88<=w2n bs ->(forall tab,Yl u tx 64=Word tab ->w2n tx<=w2n tab) ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n tx ->~(w2n log<=w2n x<w2n log+YP) ->memory t x=memory u x.
Proof.
intros args site builder M At Kind Before After Key Rows Run.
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
intros Low Floor x X Lo Away.
refine(Yhd8 start en z bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo L tab v M Inp Before After Slot T K _ Low(Floor tab Slot)x X Lo Away).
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
End QcAU.
Module QcAV.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbt Qbf QaB QFa QbO5 QbIo QbFi QeS QZ QT QU Qyx Qeu Qwr Qvo Qaa QnC QC5 QgJ QaE QQ Qba Qax Qac QJV Qk2 QJ Qab QY QN SiteTracker QG Qaz Qbz QIJ Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import alignment.
Import QcAU.
Theorem YhdA {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:let builder:=BuilderKeyBuffer buf in let P:=fun s=>YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start YAC e ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) -> (forall tab,Yl e tx 64=Word tab ->w2n tx<=w2n tab) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YAC,e)=(Some(panSem.Return ret),t) ->88<=w2n bs ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n tx -> ~(w2n log<=w2n x<w2n log+YP) -> (w2n x+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n x) ->memory t x=memory e x.
Proof.
intros builder P M0 At(Early&_)KeyGap After Sk Floor So Rows Run BsLow x X Lo Away GapX.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Low:88<=w2n log)by lia.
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
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
assert(Adr:w2n(tx+n2w 64)%w=w2n tx+64)by(rewrite Yq by(pose proof(w2n_lt fence);lia);reflexivity).
assert(F2:forall tab,Yl x2 tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab S;apply Floor;unfold Yl in*;rewrite W in S by(right;lia);exact S. }
change(memory t2 x=memory e x).
destruct(YfhA _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- refine(eq_trans _(W x GapX)).
exact(Yhd9 start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey BsLow F2 x X Lo Away).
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
change(memory t4 x=memory e x).
assert(F5:forall tab,Yl x5 tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab S;apply F2;unfold Yl in*;rewrite Keep in S by lia;exact S. }
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(eq_trans _(eq_trans(Keep x ltac:(lia))(W x GapX))).
exact(Yhd9 start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest BsLow F5 x X Lo Away).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QcAV.
Module QcAW.
Import Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QlK Qfa Qbf QbO9 Qtq QMm QFa QbIn QbO6 QbIq QbIp QZ QT Qa4 QD2 Qvo Qaa Qap QgJ QaE QaV QsI QQ Qba Qzo Qf2 Qac QdF Qk2 Qct QJ Qaj Qfz Qb5m QY QN QzW SiteTracker QG QMy Qaz Qbz Qae Qad.
Import QbO7 Qb9Y QbO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbOa QcAV QcAH Qc41 Qas.
Theorem YhdB {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf0 msg fence first lo L ev rec kb r outer:let builder:=BuilderKeyBuffer buf0 in let Guard:=fun a=>YfyX bs pl rows n bo arr tx log builder fence first kb a \/YhcY bs outer log buf0 a in let Q:=fun x=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx -> (forall tab,Yl h tx 64=Word tab ->w2n tx<=w2n tab) ->YgA h bs outer ->w2n buf0<=w2n tx ->Ya9 h ev rec ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->Q t/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h t/\(forall a,Guard a ->memory t a=memory h a) /\Ya9 t ev rec.
Proof.
intros builder Guard Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor(_&_&Bt&Tk)EndBuf Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_& (hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YD tx 72(tx+n2w 64)%w)by(unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Guard a ->w2n a+8<=scratchStart)by(intros a G;change(w2n hp<=scratchStart)in Max;destruct G as[(_&_&_&b&len&Rg&Cell)|W]; [pose proof(Bnd b len Rg);unfold YD in Cell;lia|destruct W as[H|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia]).
set(P:=fun x=>Q x/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h x/\(forall a,Guard a ->memory x a=memory h a) /\Ya9 x ev rec).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ refine(Yfww h x y bs pl rows n bo arr tx log builder msg fence first PairX(Yfwv x y bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ _));intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(YiU x y ev rec E Current)]. }
refine(YzW x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(Y1j(Yh guestFn_op_tstore)h P Move YLJ _ M tstore_checked r t(conj Rows(conj(Yfwx h h bs pl rows n bo arr tx log builder msg fence first eq_refl)(conj(fun _ _=>eq_refl)Live)))Run _).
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
destruct(YDF _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(Yfww h x z bs pl rows n bo arr tx log builder msg fence first PairX(Yfwv x z bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ LowW)).
- intros k In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbM _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YCc f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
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
+refine(Yfww h x z bs pl rows n bo arr tx log builder msg fence first PairX _).
intros buf cell dir lower packet last Eq IdxLo FloorLo owns Inv Pair;unfold builder in Eq;injection Eq as<-.
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(Yf2z x z bs pl rows n bo arr tx log buf0 cell dir msg fence first lower owns kb 32(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))Pair RM ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_introl Kgap)_ G D B Words).
exists(n2w 88),(w2n bs+80-88);split;[left;left;unfold YbE;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
+split.
*intros i Hi;rewrite<-(Slot i Hi);apply Words;destruct Hi as[(A&_)|W];[exact A|].
right;destruct W as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*apply(YfyW x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeW8 h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
pose proof(YfyW x z ev rec Fr Current(Yfh8 x z args b ls rt o C En Body) (YfhC h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:YeU(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QzW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeW9)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ At))as Hit.
pose proof(reached_child _ _ _ _ _ _ Hit(Qk2.call_child _ _ _ _ _ _ _ Here En))as Reached.
assert(FloorEn:forall tab,Yl en tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab F0;apply Floor;exact(eq_trans(eq_sym(Slot(tx+n2w 64)%w(or_introl(YfyY bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr)))))F0). }
pose proof(Yc2 x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)as RowsEn.
destruct(Yfwu start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret M0 Reached Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>N.le_trans _ _ _ After(FloorEn tab F0))So RowsEn Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+exact(Yfww h x z bs pl rows n bo arr tx log builder msg fence first PairX(Yfww x en z bs pl rows n bo arr tx log builder msg fence first(Yfwx x en bs pl rows n bo arr tx log builder msg fence first eq_refl)PairEn)).
+split;[|exact End].
intros i Hi;rewrite<-(Slot i Hi).
destruct Hi as[(_&KeyAway&Away&b0&len&Rg&Cell)|Band].
*exact(Keep b0 len i Rg Cell Away KeyAway).
*apply(YhdA start en z bs pl rows n bo arr tx floor log kbuf address buf0 msg fence first lo L ret M0 Reached Order KeyGap After ltac:(rewrite G;exact Sk)FloorEn So RowsEn Body ltac:(lia)).
all:destruct Band as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcAW.
Module QcAX.
Import Qab.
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
Import QbNd QFa QZ QT Qag QZl QRA QKZ QazB QazA QD2 QKm Qvo QaF Qaa Qap QazD Qzs QaE Qaxd QQ Qbc Qac Qai Qct Qaf Qc4 QJ Qaj QY Qaxc QN QG QaT.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import QcAW Qc41 QcAH Qas.
Theorem YhdC input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower floor kbuf address lo items outer:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya9 s ev rec -> (forall tab,Yl s tx 64=Word tab ->w2n tx<=w2n tab) ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YgA s bs outer ->w2n buf<=w2n tx ->YpH s t bs outer log buf.
Proof.
intros builder D start main M Base Sys Path Time U P After Fr Gap Lim Live Floor Rows Fetch Run Seed EndBuf.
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
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YM5 input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
set(Q:=fun y:state 64 HostMemory.HostMemory=>YpH s y bs outer log buf).
assert(KeepTx:forall x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame LowWords Old i Offset;rewrite LowWords;[exact(Old i Offset)|].
destruct Seed as(_&_&Bt&Tk);change(w2n hp<=scratchStart)in Top.
destruct Offset as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Result:YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Q t/\Ya9 t ev rec).
2:{ exact(proj1(proj2 Result)). }
refine(Yfvr Q KeepTx main sys s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ltac:(cbn;auto 9)Path Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(Yc2 s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YiU s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yl h tx 64=Word tab ->w2n tx<=w2n tab).
{ unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(SeedH:YgA h bs outer)by(change(YgA(Yj h)bs outer);rewrite Eq;exact Seed).
destruct(YhdB start h y bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo items ev rec kb r outer M(reached_trans _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F SeedH EndBuf Stack H Body Good)as(Ry&Py&Fields&St).
split;[exact Ry|split;[|exact St]].
intros i Offset;exact(eq_trans(Fields i(or_intror Offset)) (f_equal(fun m=>m i) (f_equal(@memory 64 _)Eq:memory h=memory s))).
Qed.
End QcAX.
Module QcAY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qlu Qbl5 Qblb Qbis QbcG Qzk QbSK QmB QbiZ Qbif QbgI Qbiy Qbgs QbjC Qbj0 Qbj9 Qbe4 Qbj4 QbcC Qbj2 QbhN QE5 QbWs QbmU Qas QZ QT Qaw QZl Qgp QmM Qco QaF Qaa FrameIterationWork QaG Qah QaE QoL Qfp QQ Qbc Qai QJ Qab QN QG QdB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QcAJ QeK QcAX QcAK QcAH Qc41 QaT.
Theorem YhdD input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head owns outer:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YeD s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->w2n log+YP<=w2n tx ->Yb7 s tx ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YgA head bs outer ->w2n buf<=w2n tx ->band_state head bs tx msg fence first owns outer log buf s ->band_state head bs tx msg fence first owns outer log buf t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yaa guestAst _ s0 D)as Base.
assert(Align:Yiq s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold YzO in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybx s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->YdX s t ev rec/\Yfz s t bs tx msg fence first/\Yl t rec i=Yl s rec i).
{ intros i Choice;destruct(Yz5 ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YWn ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Ygly input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand(YJ7 s ev rec a _ Slot(conj Live eq_refl))). }
intros Seed EndBuf(Group&OldFrame).
destruct(Watch 72(or_introl eq_refl))as(_&Regions&_).
destruct(Regions _ Group)as(more&New&Sub).
split;[exact(YeA t bs tx msg fence first _ more New Sub)|].
destruct Layout as(ws&item&items&_&_&_&_&_&_&Rows).
assert(Floor:forall tab,Yl s tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
exact(YJE head s t bs outer log buf OldFrame(YhdC input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower first(n2w 0)address lo items outer D M Base Root Site Cut U P After Fr Gap Lo St Floor Rows Fetch Call(YyX head s bs outer log buf Seed OldFrame)EndBuf)).
Qed.
End QcAY.
Module QcAZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q1E QcAR QcAJ Qc41 QeJ QT QU QaF FrameIterationWork QbS QaH Qai Qb4 QJ Qab QY QN QG QaT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import BBCopy Qblb Qbis Qeb Qzk QbSK QmB QE5 QbWs QcE Qas QT QZl Qgp QaF FrameIterationWork QbS QaE QoL Qfp Qai QJ Qab QY QN QG QdB.
Import QcAS QcAY QaI.
Import ListNotations.
Definition YhdE(done:list N) {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:=let I:=band_state head bs tx msg fence first owns tab log buf in(forall mid fin,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,fin) ->Yj y=Yj fin ->I mid ->I fin) /\ (forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in reached YR(dec_clock x)Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Yhcy(w2w op) ->List.In(w2n op)Yf2 ->~List.In(w2n op)done ->evaluate(Yz,a)=(None,u) ->Yj y=Yj u ->I a ->I u).
Theorem YhdF input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first lo owns tab kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yb7 x tx ->FLOOKUP(globals x)YeE=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->YlF x ->YgA head bs tab ->w2n buf<=w2n tx ->YhdE[93]head x y bs tx msg fence first owns tab log buf ->Yhd5 head x y bs tx msg fence first owns tab log buf.
Proof.
intros D start main Sys At U P Cut Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Seed EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Call End Ia.
destruct(N.eq_dec(w2n op)93)as[Hit|Other].
2:{ exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn;intuition)Call End Ia). }
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Eq:Yj en=Yj x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(Yas _ _ _ _ Site)as H;change(clock en<=clock x-1)in H;lia).
refine(YhdD input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head owns tab D(proj1(Ysc x en Fuel Eq))Sys(reached_trans _ _ _ _ _ _ At Site)U P Cut After _ _ Kpl PL(Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YB0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Eq Live)Fetch Call Seed EndBuf Ia).
- change(Yb7(Yj en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals x);exact Key.
Qed.
End QcAZ.
Module QcAa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QeO QaD Qio Qbf QaB QT Q9Y QU Qbg QbIN Qeu Qbk QQJ QaE Qul QQ QcZ Qax QYW Qac QbX Qaj Qac6 Q7M QaJ QaR QN Qaz QaT Qae Qak Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import QeO QA1 Qb9M QbNf Qup QZ QU Qul QQ Qab QN Qat QaT Qae QcU.
Import QcAL QcAK QcAI Qc41 QcAH QEu QeK QcAJ QhN Qau Qaa.
Lemma YhdG {F}(s t:state 64 F)bs tx msg fence first key(O:word 64->N->Prop)outer log buf:mapped s ->Y7 s bs tx msg fence first O ->Ygz s tx key ->Ya s(strlit "k")key ->evaluate(Yep 40 "k",s)=(None,t) ->O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->O(YE bs)(Yds(YE bs)(YCW buf)) ->YgA s bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->YpH s t bs outer log buf.
Proof.
intros M Before(h&item&P&Slot&Tr&Width&Bound)K Run.
pose proof Before as(hp&os&fs&ws&H&A&_&_&_&_&_&_&_&Ts&_).
assert(h=hp)by(unfold Yn in H,P;rewrite H in P;now injection P);subst h.
set(tab:=Yo item)in*.
assert(Target:mark_key s tab key).
{ exists hp,item;split;[exact H|split;[reflexivity|split;[exact Tr|]]].
apply(Yf2M true s hp item key Tr A).
left;rewrite Width;fold tab;lia. }
destruct(Ymj s t 40 "k" tx tab key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx 40=Word tab)by(change(Yl(Yj en)tx 40=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&Ptr&R&Row&Q);exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj R(conj(YiZ s en h r Entry Row)Q)). }
intros B Tx Msg Band Seed Gap EndBuf.
assert(Se:YgA en bs outer)by(change(YgA(Yj en)bs outer);rewrite Entry;exact Seed).
destruct(Yhci en fin bs tx msg fence first tab key(n2w 1)ret outer O B Tx Msg Me(YhE s en bs tx msg fence first O Entry Before) (or_intror(ex_intro _(Build_record_table 40 52 56 8)(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))(conj(or_intror(or_intror(or_introl eq_refl)))SlotE)))) (Yfw2 en O _ key TargetE)T Key V Body Se)as(Keep&Root).
destruct Seed as(_&_&Bt&Tk).
intros x A0;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin),<-(f_equal(@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold YD,Yds;rewrite Yhca by lia;lia.
- apply(Keep _ _ _ B);unfold YD;rewrite Yq by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.
Theorem YhdH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret head region outer stop:let buf:=YE bs in Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YgA head bs outer ->w2n log<=w2n stop ->w2n stop<=w2n tx ->band_state head bs tx msg fence first region outer log stop s ->band_state head bs tx msg fence first region outer log stop t.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run Seed EndLog Stop(Rt&Old).
split.
{ destruct(YgQC s t bs pl rows n bo arr tx log builder msg fence first ret Prefix Cache Lo Hi After M Buf Run _ Rt)as(more&Final&Sub).
exact(YeA t bs tx msg fence first _ more Final Sub). }
apply(YJE head s t bs outer log stop Old).
set(owns:=band_owns region bs stop)in*.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YrV s bs tx msg fence first owns _ Rt Prefix).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
intros x _;exact(f_equal(fun m=>m x)(f_equal fst Data)).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YR3 s en _ _ _ _ _ _ RO Before De Be)as Pre.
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
pose proof(Yff7 entry z bs tx msg fence first O(YhE en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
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
assert(S0:YgA s bs outer)by exact(YyX head s bs outer log stop Seed Old).
assert(Band:YpH s u bs outer log stop).
{ intros a0 W;change(memory z a0=memory s a0);rewrite(Around a0).
- exact(f_equal(fun m=>m a0)(f_equal fst Before)).
- destruct S0 as(_&_&Bt&Tk);fold buf in Tk.
destruct W as[In|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
pose proof(YhdG u mid bs tx msg fence first buf O outer log stop Mu(YhE z u _ _ _ _ _ _ eq_refl Ck)Cu Key Write BsR TxR MsgR(or_introl(or_intror(conj eq_refl eq_refl))) (YyX s u bs outer log stop S0 Band)Hi EndLog)as Bmid.
intros a0 W;rewrite(f_equal fst All:memory t=memory mid);exact(eq_trans(Bmid a0 W)(Band a0 W)).
Qed.
End QcAa.
Module QcAb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qx1 QiD Qas QT QU QbIO QbIP Qan Qah QaE Qf8 Qul QQ QbF Qba Qac Qai QJ Qec QgY Qab QY QaJ QN QG Qaz Qak Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QiD QbIQ QT QU Qan Qaa QaE Qba Qbu Qai Qct QJ QaU QN QG Qaz Qar Qad.
Import QcAN QcAa QcAK QcAJ Qc41 QcAH.
Theorem YhdI input ctxt s0 k sys ex ef v lower head region tab buf bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YgA head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf ex ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->band_state head bs tx msg fence first region tab log buf ef.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Seed LogBuf EndBuf Prefix RM C Idx Order Addr High Fit Run.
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
assert(Move:forall x y,Yj y=Yj x ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y)by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
pose proof(Move ex en eq_refl Prefix)as Pre.
destruct(Yhcs input ctxt s0 k en z v1 lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr(proj1 Pre)(YyX head en bs tab log buf Seed(proj2 Pre))Gap LogBuf EndBuf)as(New&Frame).
assert(CacheZ:band_state head bs tx msg fence first region tab log buf z)by exact(conj New(YJE head en z bs tab log buf(proj2 Pre)Frame)).
destruct(YffF input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yj5 ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Ygz u1 tx(YE bs))by exact(Yj5 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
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
pose proof(YhdH en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 head region tab buf RM2 C2(proj1 Order)Gap After Me2 Sk Body2 Seed LogBuf EndBuf(Move z en2 eq_refl CacheZ))as Cache2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Move u2 last2 Final(Move z2 u2 eq_refl Cache2)).
Qed.
Theorem YhdJ input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->YZ en ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YgA head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf en ->Ya9 z ev rec/\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Gap After Seed LogBuf EndBuf Rows.
pose proof B as(N&_&_& (R&Cache&Idx) &_).
destruct(YaK _ _ _ N)as((Fr&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
split.
- destruct(YffO input ctxt s0 k sys en z(ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa&ak&_&_& (Stack&_) &_);exact Stack.
- pose proof(YaP _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(YhdI input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys Site U P(N.le_trans _ _ _ Time Ck)Sponge Gap After Seed LogBuf EndBuf Rows R Cache Idx Order Key Hi Fit Run).
Qed.
End QcAb.
Module QcAc.
Import Qad Qaa QaT.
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
Import QiD QbIM Qas QZ QT QU Qco Qap QQ Qbu Qab Qbj QaJ QN Qat QaT.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Import QbYo QbX8 QcAJ QeK Qc41 Qaz Qaa QcU Qs2 Qau QnJ QkB QQf Qae.
Lemma YhdK {F}(s t:state 64 F)hp item addr(base limit:word 64):mapped s ->Yn s hp ->w2n hp<=w2n Yy ->YaT s hp item ->88<=w2n base ->w2n base+24<=w2n limit ->w2n limit<=w2n hp ->w2n limit<=w2n(Yo item) ->YgQm s t(Yo item)addr ->forall a,w2n base<=w2n a ->w2n a+8<=w2n limit ->memory t a=memory s a.
Proof.
intros M H Hi R L Gap Cap Ord[E|(en&fin&ret&Start&End&T&K&V&SetCall)]a Lo Up.
- exact(f_equal(fun x:state 64 F=>memory x a)E).
- rewrite(f_equal(@memory 64 _)End:memory t=memory fin),<-(f_equal(@memory 64 _)Start:memory en=memory s).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Start;exact M).
assert(He:Yn en hp)by(change(Yn(Yj en)hp);rewrite Start;exact H).
assert(Re:Ybl en hp item)by exact(proj1(YiZ s en hp item Start R)).
set(X:=fun b len=>b=base/\len=w2n limit-w2n base).
assert(A:Yau X item).
{ intros b len c n[-> ->]Seg;pose proof(YtX s hp item c n(proj1 R)Seg).
unfold YU;lia. }
exact(Ylk en fin hp item addr(n2w 1)ret Re He Hi Me T K V SetCall base(w2n limit-w2n base)a L ltac:(lia)ltac:(lia) (proj1(YfV X item)A _ _(conj eq_refl eq_refl))ltac:(unfold YD;lia)).
Qed.
Lemma YhdL {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck head region tab buf:mapped s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(Yyb ck,s)=(None,t) ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n tx ->w2n buf<=w2n tx ->YbF s msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros M Bal Addr C E(_&_&Bt&Tk)Gap LogEnd EndBuf(Ord&_)Base(Rt&Old).
destruct(YgMZ s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c ck M Bal Addr C E _ Rt)as(more&R&Sub).
split;[exact(YeA t bs tx msg fence first _ more R Sub)|].
destruct Bal as(N&Ix&LF&LH).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) & (hp&old&fresh&warm&Lay) & (fl&Rows) &Links).
pose proof Rows as(TA&_).
assert(S168:Yl s ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
destruct(Ydh s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YgQn s t en z _ _ eq_refl Ft(YgQp en z ev a(ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))as Event.
pose proof Lay as(H&_&Max&BL&TL&MF&Fst&Limit&_).
pose proof(proj2(proj2 LF))as((fl0&Rows0) &Links0).
pose proof(YyC s bs tx hp msg fence first _ ev fl0 a b(proj1(proj2 LF))H Rows0(proj1 Links0)(proj2 Links0))as(_&_&_&_&Ra&_).
assert(Off:w2n tx<=w2n(Yo a))by(rewrite TA,(proj1 Links);lia).
pose proof(YhdK s t hp a _ bs tx M H Max Ra Base ltac:(lia)ltac:(lia)Off Event)as W.
intros x A;rewrite W;[exact(Old x A)| |].
all:destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcAc.
Module QcAd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qfa QiD QXh QbIR QMm QbIM Qas Qgu QT QU Qkq QoG Qaw Qan Qaa Qc0 Qah QrX QaE Qf8 QaV Qbo QtB QdE QQ QbF Qba Qbu Qfx Qac Qai Qct QJ Qec QY QN Qkc QG Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QcAJ QcAN QcAc QcAP QcAK QcAH Qc41 Qaz QnJ Qau QMy Qab.
Theorem YhdM input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YRe ext)(Yxh ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true -> (Yeo(effect_function YcN 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YbF h msg ->88<=w2n bs ->let Rows:=band_state head bs tx msg fence first region tab log buf in(ext=true ->forall en z v aa ak,reached main sys(YCV ext)en ->YZ en ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YCV ext,en)=(Some(panSem.Return v),z) ->Rows en ->Ya9 z ev rec/\Rows z) ->Rows h ->Rows t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Before After Seed Gap Bound Buf Warm Base Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Move:forall x y,Yj y=Yj x ->Rows x ->Rows y)by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
assert(Operand:forall x y,YlR x y ->Rows x ->Rows y).
{ intros x y(G&Dom&Byte&Words);exact(Y9s head x y bs tx msg fence first region tab log buf Seed(proj2 Order)Buf Dom Byte ltac:(now rewrite G)Words). }
assert(Stack:forall stmt x y fuel out,Yeo(effect_function YcN fuel)stmt=true ->mapped x ->Ya9 x ev rec ->evaluate(stmt,x)=(out,y) ->YaX out ->Rows x ->Rows y).
{ intros stmt x y fuel out Check Mx St RunX Flow.
destruct(Yt0 stmt x y ev rec fuel out Check Mx Fr St RunX Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ RunX)as(Dom&_&Byte&_).
exact(Y9s head x y bs tx msg fence first region tab log buf Seed(proj2 Order)Buf Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))Words). }
destruct(Yff1 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(Operand h t Done Init)|apply(Move l1 t F1)].
pose proof(Operand h u1 Keep1 Init)as Rows1.
destruct(Yff4 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(Move l2 l1 F2).
pose proof(Operand u1 u2 Keep2 Rows1)as Rows2.
destruct(Yff2 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(Operand u2 l2 Done Rows2)|apply(Move l3 l2 F3)].
pose proof(Operand u2 u3 Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Stack chg u3 l3 2%nat _ Cc M3(proj1 LF3)E Lf Rows3). }
pose proof(Stack chg u3 u4 2%nat _ Cc M3(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa chg u3 u4 ev rec 2%nat None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG chg u3 u4 ev rec 2%nat None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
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
assert(Warm4:YbF u4 msg).
{ pose proof(proj1 Init)as(hp&_&_&_&_&_&Hi&_&_&_&Mf&Fh&_).
change(w2n hp<=scratchStart)in Hi.
refine(Ysb h u4 msg ltac:(pose proof(w2n_lt hp);lia)_ Warm).
intros x Cell;unfold YD in Cell.
rewrite(proj2(proj2(Yt0 chg u3 u4 ev rec 2%nat None Cc M3 Fr(proj1 LF3)E Logic.I))x ltac:(lia)).
destruct Keep1 as(_&_&_&W1);destruct Keep2 as(_&_&_&W2);destruct Keep3 as(_&_&_&W3).
rewrite W3,W2,W1 by lia;reflexivity. }
pose proof(YhdL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")head region tab buf M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Seed Gap ltac:(lia)Buf Warm4 Base Rows4)as Rows5.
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
apply(Move last l3 Ft).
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
assert(RowsE:Rows en)by exact(Move u5 en eq_refl Rows5).
assert(HZ:Ya9 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:Yet en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
destruct(Yhcs input ctxt s0 k en z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia) (proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr(proj1 RowsE) (YyX head en bs tab log buf Seed(proj2 RowsE))Gap Bound Buf)as(New&Frame).
exact(conj New(YJE head en z bs tab log buf(proj2 RowsE)Frame)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(Stack T u6 last 3%nat r Ct(path_mapped _ _ _ _ Ms Next) (YiU z u6 ev rec eq_refl(proj1 HZ))Tail Lf(Move z u6 eq_refl(proj2 HZ))).
Qed.
End QcAd.
Module QcAe.
Import QcAb Qab QbWN QV9 Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbWP QbIR QbNd QbTN QFa QT Qan Qvo QaF Qah QaE QtB QdJ QQ Qba Qbu Qbc QeU Qac Qai QJ QaU QY QN QJ8 QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Import QcAd QcAJ QcAP Qc41 QnJ.
Theorem YhdN input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n log ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->YgA head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YbF s msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Before After KeyGap Init Fetch Call Seed LogBuf EndBuf Warm Base Old.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YDf)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y[F|(_&Dom&ByteEq&Keys&_)]Words Start.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Start).
- exact(Y9s head x y bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(Yfvr Q Keep main sys s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Byte At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
destruct(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) &LF&Ih).
pose proof(Yc2 s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(YffQ input ctxt s0 k _ YBD Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(YffQ input ctxt s0 k _ hash_tail Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(YffQ input ctxt s0 k _ size_tail YAy true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty). }
destruct Post as(aa&ak&_&Jy&Ly&Iy).
split;[|split;[|exact(proj1 Ly)]].
2:{ pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Old)as Ih0.
assert(Wh:YbF h msg)by(change(YbF(Yj h)msg);rewrite Eq;exact Warm).
destruct Kind as[->|[->| ->]].
- exact(YhdM input ctxt s0 k _ YBD Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf D op_balance_shape(proj1 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base ltac:(discriminate)Ih0).
- exact(YhdM input ctxt s0 k _ hash_tail Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf D op_extcodehash_shape(proj2 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base ltac:(discriminate)Ih0).
- refine(YhdM input ctxt s0 k _ size_tail YAy true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base _ Ih0).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(YhdJ input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' head region tab buf D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Seed LogBuf EndBuf Rows).
}
destruct Kind as[->|[->| ->]].
- exact(YgKn input ctxt s0 k _ YBD Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items D op_balance_shape(proj1 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After ltac:(discriminate)Bh).
- exact(YgKn input ctxt s0 k _ hash_tail Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items D op_extcodehash_shape(proj2 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After ltac:(discriminate)Bh).
- refine(YgKn input ctxt s0 k _ size_tail YAy true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(YgKk input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' floor kbuf address lo items D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Rows).
Qed.
End QcAe.
Module QcAf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbl5 Qblb Qbis QbcG Qzk QbSK QmB QbiZ Qbif QbgI Qbiy QbjC Qbj0 Qbj9 Qbj4 QbcC Qbj2 QE5 QbWs QbmU QcE Qas QT Qgp Qan QaF FrameIterationWork QaG Qzs QaE QoL Qfp QtB Qbc Qai QJ Qab QY QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QcAZ QcAJ Qc41 Qaz QaI.
Import ListNotations.
Import QcAe QnJ.
Theorem YhdO input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n log ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->YgA head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YbF s msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf) (ws&item&items&Work&_&Placed&Loc&Prefix&_&Rows)Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
exact(YhdN input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items head region tab buf D Kind Root Site U P Time Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call).
Qed.
Theorem YhdP input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YbF x msg ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->88<=w2n bs ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YhdE[49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YhdE[71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Warm Before After Layout Sep Bank Live Base Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=49 \/w2n op=63 \/w2n op=59))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|[E|[E|Bad]]];[apply Ne;left;auto|apply Ne;right;left;auto|apply Ne;right;right;auto|contradiction]. }
assert(Eq:Yj en=Yj x)by reflexivity.
pose proof(Yas _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhdO input ctxt s0 k sys en u(w2n op)lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab D Kind Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After KeyGap(YB0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live) (Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)Fetch Call Seed LogBuf EndBuf _ Base Ia).
change(YbF(Yj en)msg);rewrite Eq;exact Warm.
Qed.
End QcAf.
Module QcAg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR QXo QbIS Qtq QLt QMm QbIM Qs6 Qas Qgu QZ QU Qaw Qee Qc0 QbD Qah QrX QaE QaV Qbo QtB QdE QQ QbF Qbu Qfx Qac Qai QJ Qab Qaj Qbj QY QN QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qct QcAP QcAJ Qc41 QcAc Qaz QnJ Qba Qap QMy Qau Qgu.
Lemma YhdQ {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->YlR x y ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf(G&Dom&Byte&Words).
exact(Y9s head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Dom Byte ltac:(now rewrite G)Words).
Qed.
Lemma YhdR {F} stmt(x y:state 64 F)ev rec fuel out head bs tx msg fence first region tab log buf:YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->Yeo(effect_function YcN fuel)stmt=true ->mapped x ->YH ev ->Ya9 x ev rec ->evaluate(stmt,x)=(out,y) ->YaX out ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf Check Mx Fr St RunX Flow.
destruct(Yt0 stmt x y ev rec fuel out Check Mx Fr St RunX Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ RunX)as(Dom&_&Byte&_).
exact(Y9s head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))Words).
Qed.
Theorem YhdS input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YgA head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YbF h msg ->88<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->band_state head bs tx msg fence first region tab log buf h ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\band_state head bs tx msg fence first region tab log buf t/\(YdU h ev ->YiG h t ev rec) \/YA5(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\band_state head bs tx msg fence first region tab log buf u/\(YdU h ev ->YiG h u ev rec) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start Root Buf Bh U P Before After Seed LogBuf EndBuf Warm0 Base Ord KeyGap Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:YdU h ev ->YiG h h ev rec)by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(YffR h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact Done|];split;[exact(YhdQ head h t bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf H Rows)|intro Al;exact(Yrh h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
pose proof(YhdQ head h u3 bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf H3 Rows)as Rows3.
assert(G3:YdU h ev ->YiG h u3 ev rec)by(intro Al;exact(Yrh h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yeo(effect_function Yux 2)Ye7=true)by(vm_compute;reflexivity).
assert(Ch:Yeo(effect_function YcN 2)Ye7=true/\ keeps_local(strlit "addr")Ye7=true/\keeps_local(strlit "acc")Ye7=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ exact(band_state_frame head l3 t bs tx msg fence first region tab log buf F3(YhdR Ye7 u3 l3 ev rec 2 _ head bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf Cc M3 Fr(proj1 LF3)E Lf Rows3)). }
intro Al;apply(Yoc h l3 t ev rec(f_equal(@Yx _)F3)).
exact(YIx h u3 l3 ev rec(G3 Al)(YFH Ye7 u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Ygj h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOx h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye7 2 _ Cc M3 B3 E Lf). }
pose proof(YhdR Ye7 u3 u4 ev rec 2 _ head bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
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
assert(Warm4:YbF u4 msg).
{ pose proof(proj1 Rows)as(hp&_&_&_&_&_&Hi&_&_&_&Mf&Fh&_).
change(w2n hp<=scratchStart)in Hi.
refine(Ysb h u4 msg ltac:(pose proof(w2n_lt hp);lia)_ Warm0).
intros x Cell;unfold YD in Cell.
rewrite(proj2(proj2(Yt0 Ye7 u3 u4 ev rec 2%nat None Cc M3 Fr(proj1 LF3)E Logic.I))x ltac:(lia)).
exact(proj2(proj2(proj2 H3))x ltac:(lia)). }
pose proof(YhdL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")head region tab buf M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Seed KeyGap ltac:(lia)EndBuf Warm4 Base Rows4)as Rows5.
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
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(Yrh h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YIx h u3 u4 ev rec(G3 Al)(YFH Ye7 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End QcAg.
Module QcAh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qag Qi9 QRd QbD QAb QQ Qbu Qhq QJ QN QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QcAJ QcAP Qc41 Qba QtD.
Example expand_catalog_frame:List.Forall YdFo Yjt.
Proof. repeat(apply Forall_cons;[unfold YdFo;split;vm_compute;reflexivity|]);constructor. Qed.
Lemma YhdT {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv head region tab buf:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydm ls rt ->evaluate(Ydm,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->YgA head bs tab ->Yaj bs tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf t.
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
intros Seed Ord EndBuf Rows.
refine(Y9s head x t bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf Dom Be _ Low Rows).
intros key I;destruct(proj1(Forall_forall _ _)expand_catalog_frame key I)as(Closed&Ok).
exact(Yao key YdFi Closed(Ydm,u) (proj1 M)Ok _ t Body).
Qed.
End QcAh.
Module QcAi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QXo QbIX QbTO QbIQ Qtq QLt Qas QT QU QoG Qi9 Qan Qee Qaa QbD Qah QAb QaE QaV QQ Qba Qbu Qac Qai QJ QaU Qab Qaj Qbj QY QN QbHQ QG QdU Qaz Qak Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QcAJ QcAg Qc41 Qba QcAb QcAh QnJ.
Theorem YhdU input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YgA head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YbF h msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf h ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\band_state head bs tx msg fence first region tab log buf t/\(YdU h ev ->YiG h t ev rec) \/YA5 fb h ev(strlit "warm_after_charge") /\YA5 fb h ev(strlit "ext_code_of") /\ (exists u last aa ak,reached fb h YAi u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\band_state head bs tx msg fence first region tab log buf u/\(YdU h ev ->YiG h u ev rec) /\ evaluate(YAi,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Seed LogBuf EndBuf W0 Floor Rows Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(YhdS input ctxt s0 k Ytf h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf D Root Buf Bh U P Before After Seed LogBuf EndBuf W0 Floor Order KeyGap Rows Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&RowsX&Gx&Addr&Rx&F)].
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
pose proof(YhdT start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv head region tab buf C Hit M Bx Bf Ba Ent Eval Seed Order EndBuf RowsX)as RowsY.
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
pose proof(YhdI input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge KeyGap After Seed LogBuf EndBuf(band_state_frame head y en bs tx msg fence first region tab log buf Frame RowsY)RM CodeCache Idx Order Kaddr Hi Fit Body)as RowsZ.
destruct(YffN input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 D Sys(reached_trans _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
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
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygj h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(band_state_frame head z u bs tx msg fence first region tab log buf eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End QcAi.
Module QcAj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR QXo Q7W QrV QbDm Qgu QT Ql5 QbIY QbD QaV Qbo Qj6 QQ Qbu Qfx Qac Qct Qaq QJ QbK Qaj QN Qkc QdU Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QcAJ QcAg Qc41 Qba QbWp.
Lemma YhdV {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r head region tab buf:YgA head bs tab ->Yaj bs tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->panSem.code x=Yi ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros Seed Ord EndBuf Rows Cy(N&J&LF&LH)Buf Span En Body Flow.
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
exact(YhdQ head x z bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf(conj G(conj D(conj B Low)))Rows). }
split;[exact N|split;[exact(Yffr x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YVZ x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Lemma YhdW {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r head region tab buf:YgA head bs tab ->Yaj bs tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->mapped x ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev -> (forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yad u ev ->copy_span u ev args) ->evaluate(YAi,x)=(r,z) ->Yah r ->Ya9 z ev rec/\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros Seed Ord EndBuf Rows M B Buf Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\band_state head bs tx msg fence first region tab log buf u).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);exact(conj(Y61 h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yem s t ev E Fp)(YhdQ head s t bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)))))G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeo Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcR copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YhdV u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o head region tab buf Seed Ord EndBuf K(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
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
+exact(YhdR copy_pc y z ev rec 3 r head bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf CheckPC My Fr St R Lf K).
Qed.
End QcAj.
Module QcAk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QiD QbTT QbTU Q7W QbWp QbNd QFa QT Qkq Qan Qvo QaF QaG QbD Qah QrX QaE QaV QtB QdJ QdE QQ Qba Qbu Qbc QeU Qac Qai Qct Qaq QJ QaU Qab Qaj QY QN QG QdU Qaz.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Import QcAJ QcAP Qc41 Qba QcAi QcAj QnJ QbWq QbNd.
Theorem YhdX input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YeD h ->Yad h ev ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YgA head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YbF h msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf h ->evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yah r ->Ya9 y ev rec/\band_state head bs tx msg fence first region tab log buf y.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YhdU input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf D Sys Site Time Order Bh Live Floor U V Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows Run Good Ty)as[(Done&Saved&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&G&Tail&Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YJ site(strlit "buffer_read")args ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y9I h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(YgEQ h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YhdW u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r head region tab buf Seed Order EndBuf Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(conj(YiU last y ev rec(f_equal(@Yx _)Frame)St)(band_state_frame head last y bs tx msg fence first region tab log buf Frame Cl)).
Qed.
Theorem YhdY input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YeD s ->Yad s ev ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YgA head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YbF s msg ->88<=w2n bs ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Cells Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y[F|(_&Dom&ByteEq&Keys&_)]Words Start.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Start).
- exact(Y9s head x y bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(Yfvr Q Keep main sys s t ev rec 60 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ltac:(cbn;auto 8)At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
pose proof(YkO s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(YgQ s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Rows)as Ch0.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Ykm s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yem s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:YeD h).
{ intros child A;change(YzO(memory(Yj h))child=true);rewrite Eq.
apply Ready;change(YF(Yj s)child);rewrite<-Eq;exact A. }
assert(Wh:YbF h msg)by(change(YbF(Yj h)msg);rewrite Eq;exact W0).
destruct(YgLc input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Before KeyGap After(Yc2 s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Cells)Run Good)as(Stack&Ry);refine(conj Ry(conj _ Stack)).
destruct(YhdX input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Before KeyGap After Seed LogBuf EndBuf Wh FloorBs Ch0 Run Good)as(_&By);exact By.
Qed.
End QcAk.
Module QcAl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbl5 Qblb Qbis QbcG Qeb Qzk QbSK QmB QbiZ Qbif QbgI Qbiy QbjC Qbj0 Qbj9 Qbj4 QbcC Qbj2 QE5 QbWs QbmU QcE Qas QT Qgp Qan QaF FrameIterationWork QaG Qzs QaE QoL Qfp QtB Qbc Qai QJ Qab QY QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QcAZ QcAJ Qc41 Qaz QaI.
Import ListNotations.
Import QcAk QnJ.
Theorem YhdZ input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YeD s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n log ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->YgA head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YbF s msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Ready Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf) (ws&item&items&Work&_&Placed&Loc&Prefix&_&Rows)Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
intros Seed LogBuf EndBuf W0 FloorBs.
exact(YhdY input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items head region tab buf D Ready Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows).
Qed.
Theorem Yhda input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YbF x msg ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YlF x ->88<=w2n bs ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YhdE[60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YhdE[49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Warm Before After Layout Sep Bank Live Fuel Base Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=60))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:Yj en=Yj x)by reflexivity.
pose proof(Yas _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhdZ input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab D(proj1(Ysc x en Fuel Eq))Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After KeyGap(YB0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live) (Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)Fetch Call Seed LogBuf EndBuf _ Base Ia).
change(YbF(Yj en)msg);rewrite Eq;exact Warm.
Qed.
End QcAl.
Module QcAm.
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
Import QA1 Qb9z Qas QT Qan Qvo QaE Qc1 Qai Q6S QJ QN Qau QG Qb9y QasV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcAJ QcAK Qc41 QbhY Qbm QbE Qaa Qaz QaT QZ Qat.
Theorem Yhdb input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in let X:=Yf47 s bs pl rows n bo arr tx log builder msg fence first L in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl ->YFT s X ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YgA head bs outer ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time Init Gap EndBuf(Own&Old).
pose proof Rs as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(hp&old&fresh&warm&H&Al&Limit&BT&TF&FM&MF&FH&_).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
split;[exact(YgmC input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time _ Own)|].
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(J:24<=YP)by reflexivity|| (vm_compute;discriminate).
assert(W:forall b len a,X b len ->YD b len a ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(Yf46 input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
pose proof RM as(h&os&fs&ws&Lay).
destruct(YyX head s bs outer log buf Init Old)as(Slot&_&Bt&Tk).
intros a Wd;rewrite<-(Old a Wd).
destruct Wd as[Inside|[-> | -> ]].
- apply(W log(w2n fence-w2n log)a);[right;left;auto|unfold YD;lia|lia|lia|lia|lia].
- apply(W bs 80(bs+n2w 32)%w);[left;left;auto| |lia|lia|lia|];unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Block&_).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre&tail&Pre&Last&Eold).
destruct(Ybv s bs block_rows pre(Build_record_table 32 20 24 32)Pre ltac:(right;right;right;left;reflexivity))as(l&q&u&Eq& ((_&Q) &_)).
change(Yl s bs 32=Word(Yo q))in Q.
assert(Addr:Yo q=outer)by congruence.
apply(W outer 88(outer+n2w 56)%w).
+left;right;right;right;right;exists q;split.
*exists h,os,fs,ws;split;[exact Lay|split;[exact Ext|]].
apply in_or_app;right;apply in_or_app;left;apply in_or_app;left;rewrite Eold;apply in_or_app;left;rewrite Eq;apply in_elt.
*left;auto.
+unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+lia.
+lia.
+lia.
+rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcAm.
Module QcAn.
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
Import QeO QaD Qio QbNf QbNg QA1 QbZ Qup QbOM Qas QZ QT QU Qrz Qvo QaE QQ Qba Qab QN Qat Qaz QLj QaT Qae QbE Qa0 QcU Q8D Qbhk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcAL QcAK QcAI Qc41 QcAH QcAJ QhN Qau Qaa QbhW.
Theorem Yhdc {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result outer region:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yhw s bs key ->G s ->R s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->YgA head bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R M After Ready Before Rows K Run Init Gap EndBuf(Rx&Old).
set(X:=band_owns region bs buf)in*.
split.
{ exact(Ygmn head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result M After Ready Before Rows K Run X Rx). }
assert(Seed:YgA s bs outer)by exact(YyX head s bs outer log buf Init Old).
intros x A0;rewrite<-(Old x A0).
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(Yi6 s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(YgmL s bs key hp H A Ready)as(tab&Slot&Target).
destruct(Yp7 s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en bs 72=Word tab)by(change(Yl(Yj en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj Rq(conj(YiZ s en h r Entry Row)Q)). }
assert(Band:O(YE bs)(Yds(YE bs)(YCW buf)))by(right;right;split;reflexivity).
assert(Se:YgA en bs outer)by(change(YgA(Yj en)bs outer);rewrite Entry;exact Seed).
destruct(Yhci en fin bs tx msg fence first tab key(n2w 1)ret outer O BsR TxR MsgR Me(Ywg s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (Yfw2 en O tab key TargetE)T Key V Body Se)as(Keep&Root).
destruct Seed as(_&_&Bt&Tk).
rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin),<-(f_equal(@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold YD,Yds;rewrite Yhca by lia;lia.
- apply(Keep _ _ _ BsR);unfold YD;rewrite Yq by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.
Theorem Yhdd {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L outer region:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yaj bs tx ->G s ->R s ->Ya s(strlit "k")(YE bs) ->evaluate(Yep 24 "k",s)=(None,t) ->YgA head bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R M After Order Before Rows K Run Init Gap EndBuf(Rx&Old).
set(X:=band_owns region bs buf)in*.
split.
{ exact(YgmA head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L M After Order Before Rows K Run X Rx). }
assert(Seed:YgA s bs outer)by exact(YyX head s bs outer log buf Init Old).
intros x A0;rewrite<-(Old x A0).
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(Yi6 s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
destruct(Ybv s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(tab:=Yo item).
set(key:=YE bs).
destruct(Ymj s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx 24=Word tab)by(change(Yl(Yj en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:Yfw6 en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
assert(Q:Yfw1 en O tab key).
{ exact(YfxR head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
assert(Band:O(YE bs)(Yds(YE bs)(YCW buf)))by(right;right;split;reflexivity).
assert(Se:YgA en bs outer)by(change(YgA(Yj en)bs outer);rewrite Entry;exact Seed).
destruct(Yhci en fin bs tx msg fence first tab key(n2w 1)ret outer O BsR TxR MsgR Me(Ywg s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body Se)as(Keep&Root).
destruct Seed as(_&_&Bt&Tk).
rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin),<-(f_equal(@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold YD,Yds;rewrite Yhca by lia;lia.
- apply(Keep _ _ _ BsR);unfold YD;rewrite Yq by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.
End QcAn.
Module QcAo.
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
Import QbhV Q9L QD4 Qju QbNn QbNm QA1 QbZ Qup QFa QbON QbO5 QbOM QbFk QbFi Qas QT QEW QU Qbg Qeu FirstDirectRows QwW Qan Qvo QgJ QaE QQ Qba Qab QN SiteTracker Qaz Qbz QIJ QaA.
Import Q8D.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcAn QcAJ Qc41 Qaa.
Theorem Yhde {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb outer region:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in w2n YG<=w2n pl ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhw c bs addr ->G c ->R c ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->YgA head bs outer ->w2n log<=w2n buf ->band_state head bs tx msg fence first region outer log buf c ->exists mid last,lreach Ygf c YDz mid/\ evaluate(YDz,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ band_state head bs tx msg fence first region outer log buf mid/\ Ya mid(strlit "addr")addr/\Yhw mid bs addr/\YbV mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Init Bound(Own&Old).
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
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
- assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
pose proof(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
assert(Pre:Ycb c x1 bs tx msg fence first).
{ pose proof Rc0 as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
refine(YKm c x1(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rc0(N.le_refl 88)_ Order G1 D1 B1(fun a _ _ W=>U1 a W)).
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia. }
assert(I:band_state head bs tx msg fence first region outer log buf x1).
{ split;[exact(Pre _ Own)|].
intros a W;change(memory z1 a=memory head a).
rewrite(U1 a);[exact(Old a W)|].
destruct Init as(_&_&Bt&Tk).
destruct W as[In|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
assert(Gx:G x1).
{ apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(Y1D head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
refine(Yhdd head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items outer region Mx After Order Gx _(YaS _ _ _)Mark Init Gap Bound I).
apply(Yc2 z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD2 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(Yc2 c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
- split.
+destruct(YbP _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(YgW c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YIL c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YgmP c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yiy c c1 bs addr eq_refl Key))as Kz.
exact(YgmR x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs) (YgW z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl) (Yiy z1 x1 bs addr eq_refl Kz) (YI _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(Y1D head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
*pose proof(Y68 c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcV c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(YfxV head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcV z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
*refine(YfxT head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx _(YaS _ _ _)Mark).
apply(Yc2 z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD2 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(Yc2 c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End QcAo.
Module QcAp.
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
Import QD4 Qju QA1 Qup QFa QbOK QbFk QbOS Qas QT QU Qan Qvo QaE QnM QQ Qba Qac Qai Q6S QgV QJ QbR Qab QY QN SiteTracker QG Qaz QbOX Qbz QdZ.
Import Q8D Qbhk Qbhf.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcAm QcAo QcAn QcAJ Qc41.
Theorem Yhdf input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys Ygf c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yhw c bs addr ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->lower<=clock t ->YgA head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf c ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys At U P Sponge NOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Init Bound EndBuf Live.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(Yc2 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Yhde head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb outer region Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Init Bound Live)as(mid&last&L&End&Close&Prefix&A&Km&Cm&Gm&Rm).
refine(band_state_frame head last t bs tx msg fence first region outer log buf Close _).
pose proof(Y8 _ _ _ _ L)as Reached.
destruct(YfyQ Ygf c mid last addr v Reached(proj1(path_mapped _ _ _ _ M Reached))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(band_state_frame head mid last bs tx msg fence first region outer log buf Frame Prefix).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(Ygmm head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yiy mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
pose proof(Yhdc head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value outer region(path_mapped _ _ _ _ M AtMark)After(Yiy mid mark bs addr Entry Km)Gk Rk K Write Init Gap Bound(band_state_frame head mid mark bs tx msg fence first region outer log buf Entry Prefix))as Updated.
refine(band_state_frame head done_ last bs tx msg fence first region outer log buf Exit _).
pose proof(Y6l mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcV mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (Yiy mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcV marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Cut:clock(snd(evaluate(Ygf,c)))<=clock(snd(evaluate(Ycy,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YF5 _ _ _ _ H)]. }
rewrite Run,Read in Cut.
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(YjX input ctxt s0 k sys Ycy before D Sys Visit)as Eq.
change(clock t<=clock done_)in Cut.
assert(Timed:lower<=clock done_)by lia.
refine(Yhdb input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v outer region D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (NOrder nib Nib)_ Read Timed Init Gap EndBuf(band_state_frame head marked before bs tx msg fence first region outer log buf Next Updated)).
+destruct Order;lia.
+apply(YEZ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(YfxO before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact Timed.
Qed.
End QcAp.
Module QcAq.
Import Qc1 Qd4 Qat Qb9z.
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
Import QD4 Qju QA1 Qup QbOJ QFa QbOK Qh0 Qas QZ QT Qan Qvo Qap QaE QdJ QQ Qba Qac Qai Qaq QJ QbR QY QN SiteTracker QG Qaz Qbz QdZ Qad.
Import QbaA QU Q8D Qbhj Qbhl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcAJ QcAp Qc41.
Theorem Yhdg input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) -> (Yst ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhw h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yau(YLF pl)cache ->G h ->R h ->lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->YgA head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf x ->band_state head bs tx msg fence first region outer log buf t/\G t/\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Ygmi head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx&Rx&Cx&Keys&Shape&Slab).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(T:Ya x(strlit "target")target).
{ destruct Slot as[Safe|(Top&Away)].
- exact(YgU1 h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(YfxM h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(YfxN x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
exact(Yhdf input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb outer region D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yiy x c bs target eq_refl(Keys target Key)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time Init LBuf EndBuf(band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)).
exact(Ygmr input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yiy x c bs target eq_refl(Keys target Key)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
End QcAq.
Module QcAr.
Import QC5.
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
Import QbNn QbNm QA1 Qup Qas QEo QjU Qb2 QZ QT QEW Qx5 Qeu FirstDirectRows QwW QFl Qvo Qap QaE QJy QQ Qba Qhl Qax QaC Qab Qbv QkM QaJ QN Qat Qaz Qbz QIJ QaT Qa9 QaA.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Import QcAc QcAJ Qbhb QbYo Qc41 Qaa.
Lemma Yhdh {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a b prior kbuf address lo items v outer region:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in 216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YfF c fl ev a b ->Ybi c ev msg ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G c ->R c ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->YgA head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf c ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run Init Bound EndBuf(Own&Old).
split;[exact(YgmG head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a b prior kbuf address lo items v Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run _ Own)|].
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
pose proof(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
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
assert(Ge:G e).
{ apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(Y1D head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
change(Yl e msg 160=Word(Yo b))in Field.
pose proof Ge as(_& (WarmOrder&_) &_).
pose proof(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&TF&FM&_).
rewrite<-Tb in T.
assert(Final:Yj(YcX c u1(strlit "k"))=Yj u2).
{ change(Yj u1=Yj u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Event:YgQm e u2(Yo b)(YE bs)).
{ right;exists e,u2,v2;exact(conj eq_refl(conj eq_refl(conj T(conj K(conj V Run2))))). }
assert(High:w2n tx<=w2n(Yo b)).
{ destruct WarmOrder as(A&B).
unfold load_table in B;unfold Yl in Field;rewrite Field in B.
change(w2n(load_table(memory e)msg 152)+88<=w2n(Yo b))in B;lia. }
pose proof Layout as(_&_&_&_&_&_&MF&FH&_).
pose proof(YhdK e u2 hp b _ bs tx Me Hp Lim Tb2 ltac:(lia)ltac:(lia)ltac:(lia)High Event)as W.
destruct Init as(_&_&Bt&Tk).
intros x A0;rewrite(f_equal(@memory 64 _)Final:memory(YcX c u1(strlit "k"))=memory u2).
rewrite W;[change(memory z1 x=memory head x);rewrite(U1 x);[exact(Old x A0)|]| |].
all:destruct A0 as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcAr.
Module QcAs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbhV QMm QA1 QbIl Qup QbO8 QbIm QFa QbIn Qas QT Qa4 Qx5 QwW QD2 Qvo Qaa Qap QgJ QaE QdJ QQ Qba Qbe Qac Qkr Qaq QJ QN SiteTracker Qaz Qbz Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Import QcAr QcAJ Qc41 Qaa.
Theorem Yhdi {F}(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v outer region:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->lreach(Yh guestFn_op_sload)h site x ->YJ site f args ->YIj f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->G x ->R x ->YgA head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf x ->band_state head bs tx msg fence first region outer log buf y.
Proof.
intros builder G R M Links Ev Fr Kb K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx Init Bound EndBuf Live.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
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
exact(Yhdh head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a' b' prior kbuf address lo items v outer region ltac:(lia)Mx Fr Ex Sx(Yi5 x c fl ev a' b' eq_refl Car)L Order PL Gap After O BA Low(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Init Bound EndBuf(band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)). }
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
destruct(YLe c y v(YE bs)C Sx ltac:(pose proof(w2n_lt log);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En QD2.charge_lookup)as ->.
destruct(YKq c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
destruct Live as(Own&Old).
split.
- refine(YKm x y kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _ _ Own).
intros u End A H;destruct W as[Heap|[Key|Block]];auto.
- pose proof RM as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
destruct Init as(_&_&Bt&Tk).
intros u A;rewrite<-(Old u A).
destruct W as[Heap|[Key|Block]];[apply Heap|apply Key|apply Block].
all:destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcAs.
Module QcAt.
Import Qc1 Qd4 Qat Qb9z.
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
Import QlK Qfa Qbf QbhV Qju QbNn Qtq Qzk QMm QbO7 QA1 QbO8 QbOB QbIr QFa QbOK QbIn QbOa Qh0 Qas QZ QT Qa4 Qan Qvo Qap QaE QaV QdJ QQ QbF Qba Qzo Qf2 Qac Qai QdF QJ QbR Qaj Qb5m QY QN SiteTracker QG QMy Qaz Qbz Qae QdZ Qad.
Import QbaA QmM Q8D Qbhj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y5d=true.
Proof. vm_compute;reflexivity. Qed.
Import QcAJ QcAP Qc41 Qaa QcAq QcAs.
Theorem Yhdj input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target rec r outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) -> (Yst ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhw h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yau(YLF pl)cache ->G h ->R h ->w2n rec+104<=w2n ev ->Yiq h ev rec ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lower<=clock t ->YgA head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf h ->band_state head bs tx msg fence first region outer log buf t/\R t/\YdX h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Slot Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time Init LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YfhH h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y=>band_state head bs tx msg fence first region outer log buf y).
set(Q:=fun y=>LiveCache y/\G y/\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Hx&Gx&Rx).
split.
{ refine(Y9s head x y bs tx msg fence first region outer log buf Init(proj2 Order)EndBuf Dom Byte _ _ Hx).
- intros;now rewrite(f_equal snd Eq:globals y=globals x).
- intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:YlR x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx) (YzW x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2(proj2 Post))Bank)). }
refine(Y1j(Yh guestFn_op_sload)h Q Move YP8 _ M sload_checked r t(conj IH(conj Gh Rh))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX&Gx&Rx)En Body Flow.
pose proof(Y8 _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
unfold YP8 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
split.
{ refine(Y9s head x z bs tx msg fence first region outer log buf Init(proj2 Order)EndBuf Dom Byte _ LowW LiveX).
intros name In;apply Keys;apply in_or_app;now right. }
split.
{ refine(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbM _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YCc f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Hp&A&Lim&_) &_) &_).
refine(YxN x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbM key 7 f((proj1(forallb_forall _ _))Check f(YCc f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(Yb3 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxe guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl&Words).
destruct(Ygmg head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte(or_intror(or_introl Words)))as(Gz&Rz&_&Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Own&Old);split.
+pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YKm x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _ _ Own).
intros u _ I _;exact(Words u I).
+destruct Init as(_&_&Bt&Tk).
intros u A;rewrite<-(Old u A);apply Words.
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply bool_decide_spec in Ch.
assert(Quiet:YeU f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+pose proof(YeF _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(Yhdg input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v outer region D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Y8 _ _ _ _ L))Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia)Init LBuf EndBuf LiveX)as(Keep&Rest).
exact(conj Keep Rest).
+assert(Allowed:YIj f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Ygmh head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_&Gz&Rz&W&_&Cp).
split;[|exact(conj Gz Rz)].
exact(Yhdi head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v outer region M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx Init LBuf EndBuf LiveX).
Qed.
End QcAt.
Module QcAu.
Import QbA0 QbOf QnM.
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
Import QbNa QD4 Qju Qzk QA1 QzF Qup QbNd QbNX QbOI QFa QbOK QbNW QbIy QbIz QbIx Qas QZ QT Qag QZl QeY QRA QazB QazA Qan Qvo QaF Qap Qzs QaE Qaxd QdJ QQ Qac Qai Qaf Qc4 QJ QaU QbR Qaj QY Qaxc QN SiteTracker QG Qaz Qbz QdZ.
Import QbaA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcAJ QcAP Qc41 QcAt Q8D.
Theorem Yhdk input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->(exists p,reached main sys p head) ->(YOT start pl \/w2n kb+128<=w2n pl) ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)YeE=Some(ValWord kb) -> (Yst ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->Yhw s bs target ->Ya1 start ws ->YbV s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->YlC pl bs msg cache ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YgA head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Rows Gs Fetch Run OuterInit LBuf EndBuf IH.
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
rewrite Key0 in Key;injection Key as<-.
destruct HeadPath as(phead&AtHead).
pose proof(YjX input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)YeE=Some(ValWord kb)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YCX pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Q:=band_state head bs tx msg fence first region outer log buf).
assert(KeepBand:forall x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y[F|(_&Dom&ByteEq&Keys&_)]Words Start.
- exact(band_state_frame head x y bs tx msg fence first region outer log buf F Start).
- exact(Y9s head x y bs tx msg fence first region outer log buf OuterInit(proj2 Order)EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(Yfvr Q KeepBand main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))Before After _ Run))).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YrJ s h ev rec Data Live)as Stack.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(Yc2 s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)YeE=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
assert(Entry:Yfvd start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(YfxL head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Y8 _ _ _ _ L))Gh Rh Ch Visit Here)as(_&_&Cx&_).
split;[exact(Sk _ _(Y8 _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(YfZS _ ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcV x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(Yfvf input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YfvK start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(YfhW start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>YfhZ input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(YfvH input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YfhU input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(Yhdj input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target rec r outer region D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell(Yiy s h bs target Eq Account)Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End OuterInit LBuf EndBuf(band_state_frame head s h bs tx msg fence first region outer log buf Eq IH))as(Reserve&Ry&Bank).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
exact Reserve.
Qed.
End QcAu.
Module QcAv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qzk QmB Q7X Qbc7 QbcC QbhU Qbbk Qbaq QE5 QbYS Qas QT Qaw QZl Qan Qco QaF QaG Qah QaE QoL QQ Qbc Qai QJ QN QG Qaz QdZ.
Import QbcG QbgI Q8D.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import BBCopy Qbl5 Qblb Qbis QbcG Qeb Qzk QbSK QmB QbiZ Qbif QbgI Qbiy QbjC Qbj0 Qbj9 Qbj4 QbcC Qbj2 QE5 QbWs QbmU QcE Qas QT Qaw QZl Qgp Qan Qco QaF FrameIterationWork QaG Qah QaE QoL Qfp QQ Qbc Qai QJ Qab QY QN QG Qaz.
Import Qup QcAu QcAJ Qc41 QcAZ QA1 QaI.
Theorem Yhdl input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YeD s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybe start pl ->(exists p,reached main sys p head) ->w2n(YE bs)+64<=w2n log ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->Yfn bs tx msg fence first s ->YgA head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib HeadPath KeyGap G O BA Low After Key Kpl PL Layout(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yaa guestAst _ s0 D)as Base.
assert(Align:Yiq s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold YzO in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybx s ev 32)A). }
destruct Layout as(ws&cache&items&Work&_&_&Loc&Prefix&Sep&Rows).
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Saved ev Ev))as(cm&target&Ptr&Cell&Slot&Account).
exact(Yhdk input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec aa ak ws kb cache items cm target tab region D M Base Root Site Time U P Sponge Nib HeadPath(or_intror Kpl)PL KeyGap After O BA Low Fr Gap Align L Key(or_introl Slot)Ptr Cell Account Work Prefix Sep Loc Rows G Fetch Call).
Qed.
Import ListNotations.
Theorem Yhdm input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab cell dir floor packet stop:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybe start pl ->(exists p,reached main sys p head) ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->FLOOKUP(globals x)YeE=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->Yfn bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YlF x ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YhdE[84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YhdE[60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Nib HeadPath G O BA Low Key Kpl PL Read Before After Layout Sep Bank Live Fuel Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=84))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:Yj en=Yj x)by reflexivity.
pose proof(Yas _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Yhdl input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab D(proj1(Ysc x en Fuel Eq))Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Nib HeadPath KeyGap(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq G)O BA Low After Key Kpl PL(Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YB0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yox bs tx msg fence first x en Eq Read)Seed LogBuf EndBuf Ia).
Qed.
End QcAv.
Module QcAw.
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
Import QT Qag QU QTf QgH Qcu QaF QbQ Qap QaG QaV QQ Qbc Qay Qct QJ Qab Qgz QN QJ8 QbFv Qao.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import QtD QcAJ Qc41 QcAP Qaz.
Lemma Yhdn {F} (op:N) (Kind:List.In op YfZl)main(start a out:state 64 F)ev rec head bs tx msg fence first region tab log buf:Ya9 a ev rec ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->let I:=band_state head bs tx msg fence first region tab log buf in let Q:=fun y:state 64 F=>I y/\YF y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in(forall h y r,reached main start(Yh(Ywi op))h ->Yj h=Yj a ->evaluate(Yh(Ywi op),h)=(r,y) ->Yah r ->I y) ->evaluate(Yz,a)=(None,out) ->I out.
Proof.
intros Live Site Fetch M Fe Gap Low Seed Order EndBuf I Q Body Call.
set(en:=Ya2 a(n2w op)).
pose proof(Yjn main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(band_state_frame head x y bs tx msg fence first region tab log buf SF W)|].
unfold YF,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Ywi op))h ->Yj h=Yj a ->evaluate(Yh(Ywi op),h)=(r,y) ->Yah r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Ywi op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Ywi op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main start en z op _ _ ret(YXW op Kind) (YXV op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main start en z op _ _ exn(YXW op Kind) (YXV op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(band_state_frame head z(set_locals(locals a)z)bs tx msg fence first region tab log buf eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yvn entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(band_state_frame head u out bs tx msg fence first region tab log buf End _).
exact(Y9s head entry u bs tx msg fence first region tab log buf Seed Order EndBuf Dom Byte Keys(fun addr H0=>Words addr ltac:(lia)) (band_state_frame head z entry bs tx msg fence first region tab log buf eq_refl Qz)).
Qed.
End QcAw.
Module QcAx.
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
Import QD4 Qju QbTc QA1 Q8D Qbhk Qbhf Qup QFa QbOK Qas QT QU Qan Qvo QaE QnM QQ Qba Qac Qai Q6S QgV QJ QbR Qab QY QN Qat QG Qaz QbOX Qbz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Import QcAm QcAn QcAJ Qc41.
Theorem Yhdo input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yhw c bs addr ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->YgA head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf c ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys At U P Sponge NOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Init Bound EndBuf Live.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(Yc2 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Y3O original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(band_state_frame head c t bs tx msg fence first region outer log buf Frame Live).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(Ygmm head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yiy c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
pose proof(Yhdc head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value outer region(path_mapped _ _ _ _ M AtMark)After(Yiy c mark bs addr Entry Key)Gk Rk K Write Init Gap Bound(band_state_frame head c mark bs tx msg fence first region outer log buf Entry Live))as Updated.
refine(band_state_frame head done_ t bs tx msg fence first region outer log buf Exit _).
pose proof(Y6l mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcV c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yiy c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcV marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Cut:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycy,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YF5 _ _ _ _ H)]. }
rewrite Run,Read in Cut.
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(YjX input ctxt s0 k sys Ycy before D Sys Visit)as Eq.
change(clock t<=clock done_)in Cut.
assert(Timed:lower<=clock done_)by lia.
refine(Yhdb input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v outer region D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (NOrder nib Nib)_ Read Timed Init Gap EndBuf(band_state_frame head marked before bs tx msg fence first region outer log buf Next Updated)).
+destruct Order;lia.
+apply(YEZ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(YfxO before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact Timed.
Qed.
End QcAx.
Module QcAy.
Import QbA0 Qc1 Qd4 Qat Qb9z.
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
Import QD4 Qju Qhe QbaA QyT QA1 Q8D Qbho Qbhp Qbhl Qup QbOf QbUv QbUw QbV3 QFa QbOK Qh0 Qas QZ QT QU Qan Qvo Qap QaE QdJ QQ Qba Qac Qai Qaq QJ QbR Qab QY QN Qat SiteTracker QG Qaz Qbz QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcAJ QcAp Qc41 QcAx.
Theorem Yhdp input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhw h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yau(YLF pl)cache ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->YgA head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf x ->(G t/\R t) /\band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Ygn9 head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YZy h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YPc x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(Ygmz input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yiy x c bs target eq_refl(Keys target Key)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
- exact(Yhdo input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb outer region D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yiy x c bs target eq_refl(Keys target Key)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time Init LBuf EndBuf(band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)).
Qed.
Theorem Yhdq input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhw h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ycm h ws bs ->YlC pl bs msg cache ->Yhw x bs target ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->YgA head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf x -> (G t/\R t) /\band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YOl h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(Ygn9 head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b Yqv read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YZy h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YPc u target read_args op ol ort(Ydb _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YCX pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(Ygmz input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low(Yiy u e bs target eq_refl(Keys target Key)) (YcV u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (Yc2 u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Gz&Rz).
pose proof(Yhg h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(Ygn3 input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(Yiy u e bs target eq_refl(Keys target Key)) (YcV u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (Yc2 u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof(Yiy x z bs target(eq_sym Close)Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIj x target args p ls rt(Ydb _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Body.
split.
{ exact(Ygmr input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yiy z c bs target Close Kz) (YcV z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ OriginHead(YCX pl bs msg next ltac:(lia)ltac:(lia)LocZ) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (Yc2 z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time). }
{
exact(Yhdf input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb outer region D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yiy z c bs target Close Kz) (YcV z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (Yc2 z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time Init LBuf EndBuf(band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)). }
Qed.
End QcAy.
Module QcAz.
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
Import Qju QbNn QfZ Qhe QbaA Qbkv QbNm QGR QA1 QbrP QbvJ QbrR Q8D Qbhw Qbhp QbZ Qup Qbhy Qbi1 QbOB QbOf QbUv QbUy QbVJ QbUz QFa QbOK Qc8g QbvT Qc8z Qbvf Qas QZ QT Qx5 Qcu QwW Qan Qvo Qap QgJ QmG QaE QaV Qzp QdJ QQ Qba Qac Qai Qaq QJ QbR QY QaR QN Qat SiteTracker QG Qaz Qbz QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Import QcAr QcAy QcAJ Qc41 QcAH Qaa.
Theorem Yhdr sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhw h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache -> (Yci h bs tx msg fence first target \/Ycv bs target) ->w2n pl+64<=w2n ws ->Ycm h ws bs ->YlC pl bs msg cache ->Y7 h bs tx msg fence first sel ->Yau sel cache ->YgA head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf h ->G h ->R h items ->let Live:=fun u=>G u/\Ypz origin u bs tx msg/\YpH head u bs tab log buf/\Y3V h u bs pl rows n bo arr tx log builder msg fence first in Ypz origin h bs tx msg -> (forall site args x p ls rt v z,lreach opcode h site x ->YJ site(strlit "set_storage")args ->Live x ->QJ.entry_call x(strlit "set_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Init LBuf EndBuf(Start&Old)Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_).
pose proof(YCX pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
pose proof Own as(top0&_&_&_&_&_&Hi0&_&TF0&FM0&MF0&FH0&_&_&_&_&_&_&_&Bounds).
assert(Range:forall ptr,YhcY bs tab log buf ptr ->w2n bs<=w2n ptr/\w2n ptr+8<=w2n tx/\ (w2n ptr+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n ptr)).
{ intros ptr A0;destruct Init as(_&_&Bt&Tk).
destruct A0 as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt top0);lia);lia. }
change(w2n top0<=scratchStart)in Hi0.
assert(Done:Live t).
2:{ destruct Done as(Gt&_&Bt&Pt);exact(conj(Pt(RM t Gt)_ Start)Bt). }
refine(YgJD h t ev Live r lower M Ev Fr _ _(conj Gh(conj Ih(conj Old(fun _ _ RX=>RX))))Run Good Time).
- intros x y Mx Op(Gx&Ix&Mem&Pre).
pose proof(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
assert(My:YpH head y bs tab log buf).
{ intros loc A0;destruct(Range loc A0)as(Lx&Hx&Side).
rewrite(proj2(proj2(proj2 Op))loc ltac:(lia));exact(Mem loc A0). }
refine(conj Gy(conj _(conj My(YgnU h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op Pre)))).
destruct Op as(_&Dm&B&W).
pose proof(RM x Gx)as(hp&_&_&_&H&_&Lim&_).
refine(Y8n origin x y bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM y Gy) (proj2(Yh53 bs pl rows n bo arr tx log builder msg fence first x y hp(RM x Gx)(RM y Gy)H Dm B _))Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here(Gx&Ix&Mem&Pre)En Body Bound.
cbn[YX3 List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YBu At))Ev)as Ex.
destruct(YHi h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Gz:G z).
{ destruct Eff as[S|[W|W]].
- refine(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx(conj Gl(conj Dom(conj Byte _)))Gx).
intros ptr H;change scratchStart with(w2n Yy)in H;apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);lia.
- exact(Yfx3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z kb Mx Gx PL KeyHead K88 ltac:(lia)Before ltac:(lia)O BA Low Gl Dom Byte W).
- exact(Y1D head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Gx PL(proj1 Order)Gap ltac:(lia)O BA Low Gl Dom Byte W). }
split;[exact Gz|split].
{ refine(Y8n origin x z bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM z Gz)_ Dom Ix).
pose proof(RM x Gx)as(top&_&_&_&H&_&Cap&_).
destruct Eff as[S|[W|W]].
- refine(proj2(Yh53 bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros ptr A B;apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);lia.
- refine(proj2(Yh53 bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros;apply W;right;lia.
- exact(YhDC x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
split.
{ intros loc A0;destruct(Range loc A0)as(Lx&Hx&Side);rewrite<-(Mem loc A0);destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(Yul ev loc Fr Bad)as LL;change(scratchStart<=w2n loc)in LL;lia.
- apply W;right;lia.
- apply W;lia. }
refine(YgnT h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(YgnX head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(_&Rx).
destruct(proj2(Ygn8 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YBu At))Ev)as Ex.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yxg)as ->.
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)as Ge.
split;[exact(proj1 Post)|split].
{ exact(YhDP origin e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v Mx Fr Ex(All site x At) (Yi5 x e fl ev c d eq_refl Car)ML Order(RM e Ge) (proj1(proj1(proj2 Ge))) (pinned_frame origin x e bs tx msg eq_refl Ix)Body). }
pose proof(YhYu sel head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yi5 x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low Ge(Yc2 x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body)as Wp.
pose proof(Yhdh head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior kbuf address lo items v tab region ltac:(lia)Mx Fr Ex(All site x At) (Yi5 x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low Ge(Yc2 x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body Init LBuf EndBuf(band_state_frame head x e bs tx msg fence first region tab log buf eq_refl(conj(Pre(RM x Gx)_ Start)Mem)))as BandWarm.
assert(Next:Ymb x z bs tx msg fence first sel)by exact(YiS x e z bs tx msg fence first sel(Ypf x e bs tx msg fence first sel eq_refl)Wp).
split.
{ exact(proj2 BandWarm). }
intros _ X RX;exact(proj1(Next X(Pre(RM x Gx)X RX))).
+destruct(YgnO input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx&Step).
destruct(Yhdp input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v tab region D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound Init LBuf EndBuf(conj(Pre(RM x Gx)_ Start)Mem))as(_&NextBand).
destruct(YhDe origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz&_) &Keep). refine(conj Gz(conj(Keep Ix) (conj _ _))).
*exact(proj2 NextBand).
*intros _;exact(Yfr h x z bs tx msg fence first(Pre Rx)Step).
+pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:Yhw x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(YlJ x bs tx msg fence first target(Yca h x bs tx msg fence first target(Pre(RM x Gx))Created)Index))as(hq&item&Pq&Sq&Rq&Wq&Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(Ygsc x bs pl rows n bo arr tx log builder msg fence first target(RM x Gx)Index Pos). }
destruct(YhZO sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Own Away)as(_&Next).
destruct(Yhdq input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v tab region D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Init LBuf EndBuf(conj(Pre(RM x Gx)_ Start)Mem))as(_&NextBand).
destruct(YhDf origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz&_) &Iz).
refine(conj Gz(conj Iz(conj _ _))).
*exact(proj2 NextBand).
*intros _ X RX;exact(proj1(Next X(Pre(RM x Gx)X RX))).
+exact(Write site args x p ls rt v z At Here(conj Gx(conj Ix(conj Mem Pre)))En Body Bound).
Qed.
End QcAz.
Module QcB0.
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
Import QaD QbZ QT QU Qan Qah QS3 QQ QbF QtJ Qnz Q2b Qac Qai QJ QkM Qnu QY QSv QaJ QaR QQ6 QN Qau QG QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QcAO QcAN QcAI QcAK QcAJ Qc41 QcAH Qaz QhN Qaa.
Theorem optional_band input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first head region outer buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,((account_key_phase true s tx key/\Yfv s bs key) \/ (Yfp s tx 8 20 key/\Yfp s bs 72 20 key)) ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YgA head bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start Visit U P Run Time Sponge key Kind Ka RM Init Gap L B0(RX&Old).
set(X:=band_owns region bs buf)in*.
pose proof(YyX head s bs outer log buf Init Old)as Seed.
assert(G:w2n(YE bs)+64<=w2n tx)by lia.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YIM(Yh guestFn_get_account_optional)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y6y en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf4c en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
assert(W0:YIM(Yh guestFn_get_account_optional)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\YgA u bs outer)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y6y en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf4c en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
exact(Yhcn en last bs outer tx msg fence first hp O Ro H G Keep Fz). }
assert(Result:Y7 t bs tx msg fence first O/\YgA t bs outer/\frozen O bs s t).
{ destruct Kind as[(Kp&Kb)|(Kp&Kb)].
- destruct(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as(_&Own&Keep).
exact(conj Own(conj(proj2(proj2(Yhcp _ s s t outer key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables Seed BsR TxR MsgR Kp Kb Ka W0 Run)))Keep)).
- refine(proj2(Yhcu outer bs pl rows n bo arr tx log builder msg fence first O BsR TxR MsgR s _ s s t key ret Ms(reached_root _ _)RM Kp Kb Ka Run _(conj Tables(conj Seed(fun a _=>eq_refl))))).
intros x y v Hit R Read(T&A&Y).
destruct(W0 x y v Hit(conj R(conj T A))Read)as(Ry&Ty&Ay).
exact(conj Ry(conj Ty(conj Ay(proj2(proj2(W x y v Hit(conj R(conj T Y))Read)))))). }
destruct Result as(Own& (_&Final&_) &Fz).
split;[exact(Yen t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
refine(YJE head s t bs outer log buf Old _).
pose proof Seed as(Name&Root&Bt&Tk).
intros a[Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(YE bs),(Yds(YE bs)(YCW buf)).
split;[right;right;auto|unfold YD,Yds;rewrite Yhca by lia;lia].
- apply Fz;split;[rewrite Yq by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold YD;rewrite Yq by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
End QcB0.
Module QcB1.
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
Import QfZ Qbhu QbUr QbNm Qc8u QGR QA1 QbZ Qup QbUf QFa QbUO Qas QT QU Qan Qvo QaE QQ QbF QtJ Qnz QbA4 Qac Qai QJ Qec Qab QY QN QG QH6 QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Import QcAJ QcB0 Qc41 Qaz.
Theorem Yhds input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->account_key_phase true s tx target ->Yfv s bs target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->exists en fin hp outer registry count,(YHa s ->YHa en) /\band_state head bs tx msg fence first region tab log buf en/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YHr en tx prior log kb address lo items hp outer registry count/\ evaluate(YrQ,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time Init Gap LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgHo s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yj y=Yj x ->R x ->R y).
{ intros x y;exact(Yc2 x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgIY input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead(account_key_phase_frame true s account tx target Entry Phase) (Yi7 s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:band_state head bs tx msg fence first region tab log buf after).
{
exact(optional_band input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head region tab buf D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target(or_introl(conj(account_key_phase_frame true s account tx target Entry Phase) (Yi7 s account bs target Entry Block)))Arg(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))Init Gap LBuf EndBuf(band_state_frame head s account bs tx msg fence first region tab log buf Entry IH)). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgIF head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(band_state_frame head after x bs tx msg fence first region tab log buf E Save)|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem Yhdt input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yci s bs tx msg fence first target ->Yb0 s bs tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->exists en fin hp outer registry count,(YHa s ->YHa en) /\band_state head bs tx msg fence first region tab log buf en/\Ycb s en bs tx msg fence first/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YHr en tx prior log kb address lo items hp outer registry count/\ evaluate(YrQ,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time Init Gap LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgHo s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yj y=Yj x ->R x ->R y).
{ intros x y;exact(Yc2 x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya0 s account bs tx msg fence first Entry)as Pre.
destruct(YlJ account bs tx msg fence first target(Yca s account bs tx msg fence first target Pre Created) (Yek s account bs tx Entry Ix))as(Phase&Block).
destruct(YgnI input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead Phase Block Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:band_state head bs tx msg fence first region tab log buf after).
{
exact(optional_band input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head region tab buf D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target(or_intror(conj Phase Block))Arg(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))Init Gap LBuf EndBuf(band_state_frame head s account bs tx msg fence first region tab log buf Entry IH)). }
assert(Saved:Ymb s after bs tx msg fence first(fun _ _=>False)).
{ apply(YiS s account after bs tx msg fence first(fun _ _=>False) (Ypf s account bs tx msg fence first(fun _ _=>False)Entry)).
exact(YhZF(fun _ _=>False)input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase Block Arg(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgIF head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(band_state_frame head after x bs tx msg fence first region tab log buf E Save)|].
split;[exact(Yfr s after x bs tx msg fence first(fun X R0=>proj1(Saved X R0)) (Ya0 after x bs tx msg fence first E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
End QcB1.
Module QcB2.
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
Import QbUX Qbki QbUj QbUf QU QaE Qaxh QQ QaJ QN Qau Qat QH6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qnc QQf Qc41 QcAH Qaz Qaa.
Import ListNotations.
  Theorem Yhdu {F}(s t:state 64 F)bs tx floor log kb address lo items hp outer registry count target ret tab buf:mapped s ->YHr s tx floor log kb address lo items hp outer registry count ->YgA s bs tab ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=lo ->w2n tx+72<=w2n address ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (eval s YFV=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YBS s hp outer target) ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->YpH s t bs tab log buf.
Proof.
intros M(Count&_&Id&Live&Targets&Ptr&Keys&Inner&Floor&Cover&Choice) (_&_&Bt&Tk)Low Gap After EndBuf Lower Before Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
assert(OH:w2n(Yo outer)<=w2n hp).
{ pose proof(YSc s hp outer(Yo outer)88(proj1 Ro) (or_introl(conj eq_refl eq_refl)));lia. }
set(post:=(n2w(w2n log+YP):word 64)).
assert(Post:w2n post=w2n log+YP)by(unfold post;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
set(X:=fun(b:word 64)len=>(b=log/\len=YP) \/(b=bs/\len=w2n log-w2n bs) \/ (b=post/\len=w2n buf-w2n post)).
assert(Size:24<=YP)by(vm_compute;discriminate).
assert(Bounds:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[-> ->]|[[-> ->]|[-> ->]]];lia. }
assert(Group:forall r,Ybl s hp r ->w2n tx<=w2n(Yo r) ->Ydn s hp X[r]).
{ intros r R Above;split.
- intros q[<-|[]];split;[exact R|].
intros b len c n Own Seg;pose proof(YtX s hp r c n R Seg).
unfold YU;destruct Own as[[-> ->]|[[-> ->]|[-> ->]]];lia.
- intros q u[<-|[]] [<-|[]]Ne;contradiction. }
assert(Keep:forall b len a,X b len ->YU b len log YP ->YD b len a ->memory t a=memory s a).
{ destruct Choice as[Miss|(r&I&W&Pair)].
- assert(Q:YBS s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgIK s tx hp log kb outer registry target Live Early)|exact Q]. }
destruct(Ygs9 s t hp log outer target kb ret X[]M H Base Al Fit J Cap Ro Q Table Addr(Group outer(proj1 Ro)ltac:(lia))ltac:(intros q[])Bounds(or_introl(conj eq_refl eq_refl))K Miss Run)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Save&_);exact Save.
- destruct(Each r I)as(Tr&Earlier&_).
pose proof(Floor(Yo r)(ex_intro _ r(conj I(conj eq_refl W))))as Hi.
pose proof(YeJS s hp kb r Al Tr Earlier)as Q.
destruct(YgI0 s t hp log r kb ret X[]M H Fit J Cap Tr Q Pair K(Group r(proj1 Tr)ltac:(lia))ltac:(intros q[])Bounds(or_introl(conj eq_refl eq_refl))Run)as(_&_&_&_&_&_&_&_&_&Save&_);exact Save. }
intros a[Inside|[-> | -> ]].
- apply(Keep post(w2n buf-w2n post));[right;right;auto|unfold YU;lia|unfold YD;lia].
- apply(Keep bs(w2n log-w2n bs));[right;left;auto|unfold YU;lia|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- apply(Keep bs(w2n log-w2n bs));[right;left;auto|unfold YU;lia|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QcB2.
Module QcB3.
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
Import QfZ Qbku QA1 Qbah Qas QT QU Qan Qvo QmG QaE QQ QtJ Qnz Qai QJ Qec QaR QN Qat QG QaT Qa0 QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QcB1 QcB2 QcAJ QcAK Qc41 QcAH Qaz.
Theorem Yhdv input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let R:=fun s rows'=>YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yb0 y bs tx ->Ycv bs target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf y ->YpH head z bs tab log buf.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Live.
assert(Keys:account_key_phase true y tx target/\Yfv y bs target).
{ destruct Position as[Early|Hi].
- exact(YgUk y bs pl rows n bo arr tx log builder msg fence first target(YpV y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy))) (proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase&Block).
destruct(Yhds input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound Init Gap ltac:(lia)EndBuf Live)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
destruct(YgsZ head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf&Query).
pose proof Save as(RX&Words).
pose proof RX as(_&_&_&_&_&_&_&_&TF&FM&_).
assert(Lo:88<=w2n bs)by(change(2701132496<=w2n pl)in Sponge;lia).
refine(YJE head en z bs tab log buf Words _).
intros a0 W;rewrite(f_equal(@memory _ _)Frame:memory z=memory fin).
exact(Yhdu en fin bs tx prior log kb address lo L hp outer registry count target v tab buf Me Selected(YyX head en bs tab log buf Init Words)Lo Gap Room EndBuf ltac:(lia)Older A K T(fun _=>Query)Update a0 W).
Qed.
Theorem Yhdw input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let R:=fun s rows'=>YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yb0 y bs tx ->Yci y bs tx msg fence first target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf y ->YpH head z bs tab log buf.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Live.
destruct(Yhdt input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Position Iy Addr Arg Body Bound Init Gap ltac:(lia)EndBuf Live)as(en&fin&hp&outer&registry&count&_&Save&Keep&Me&Ge&We&A&K&T&Selected&Update&Frame).
pose proof Selected as(_&_&_& (_&Slot&_&_&Ptr&_&_&_& (Ro&_) &_) &_).
pose proof(YgUf en bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer(Yca y en bs tx msg fence first target Keep Position)ltac:(cbn[tx_rows List.In];tauto)eq_refl(proj2 Slot)Ptr(proj1 Ro))as Query.
pose proof Save as(RX&Words).
pose proof RX as(_&_&_&_&_&_&_&_&TF&FM&_).
assert(Lo:88<=w2n bs)by(change(2701132496<=w2n pl)in Sponge;lia).
refine(YJE head en z bs tab log buf Words _).
intros a0 W;rewrite(f_equal(@memory _ _)Frame:memory z=memory fin).
exact(Yhdu en fin bs tx prior log kb address lo L hp outer registry count target v tab buf Me Selected(YyX head en bs tab log buf Init Words)Lo Gap Room EndBuf ltac:(lia)Older A K T(fun _=>(or_intror(or_introl(or_intror Query))))Update a0 W).
Qed.
End QcB3.
Module QcB4.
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
Import Qju QfZ Qbvh Qbhu Qbhz Qhe Qbvd QbaA Qbkv QbNm QA1 QbrR Q8D QbZ Qup QbiC QbOf QbaP QbVf QFa QbOK Qc90 QqS Qh0 Qas QZ QT Qan Qvo Qap QmG QaE QaV QdJ QQ Qba Qac Qai QJ QbR Qec QY QaJ QaR QN Qat SiteTracker QG Qaz Qbz QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Import QcAz QcB3 QcAJ Qc41.
Theorem Yhdx sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhw h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache -> (Yci h bs tx msg fence first target \/Ycv bs target) ->w2n pl+64<=w2n ws ->Ycm h ws bs ->YlC pl bs msg cache ->YgC h tx ->Y7 h bs tx msg fence first sel ->Yau sel cache ->lo<=w2n stop ->YgA head bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf h ->G h ->R h items ->Ypz origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Own Away Packet Init Room EndBuf Initial Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(Yhdr sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r tab region D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Init ltac:(lia)EndBuf Initial Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here(Gx&Pins&Mem&Pre)En Body Bound.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YRS h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
assert(R0:R x items).
{ destruct Position as[Created|Pos].
- destruct(YgnV input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All Safe Ptr Cell Key Cache Sep Created PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((_&Rows&_) &_);exact Rows.
- destruct(Ygsd input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All Safe Ptr Cell Key Cache Sep Pos Marks PW Placed Loc Gh Rh Ih Run Time At Here)as(_&Rows&_);exact Rows. }
pose proof(proj1(proj2(proj1 Pins)))as Ix.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Site.
pose proof(Yc2 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YCQ y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(Yek x y bs tx eq_refl Ix)as Iy.
assert(Result:G z/\Ypz origin z bs tx msg/\ (Yak z bs pl rows n bo arr tx log builder msg fence first ->Ycb y z bs tx msg fence first)).
{ destruct Position as[Position|Pos].
- pose proof(YgnK input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy(Yca h y bs tx msg fence first target(Yfr h x y bs tx msg fence first(Pre(RM x Gx)) (Ya0 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Older Body Bound)as Post.
destruct(YhDi origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Yca h y bs tx msg fence first target(Yfr h x y bs tx msg fence first(Pre(RM x Gx)) (Ya0 x y bs tx msg fence first eq_refl))Position) (pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz&Iz).
exact(conj Gz(conj Iz Post)).
- destruct(YhDc origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz&Iz).
exact(conj Gz(conj Iz(Ygnu input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy Pos Addr KeyArg Older Body Bound))). }
destruct Result as(Gz&Iz&Post).
refine(conj Gz(conj Iz(conj _ _))).
{ pose proof(band_state_frame head x y bs tx msg fence first region tab log buf eq_refl(conj(Pre(RM x Gx)_(proj1 Initial))Mem))as Y.
destruct Position as[Position|Pos].
- exact(Yhdw input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v tab region D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Yca h y bs tx msg fence first target(Yfr h x y bs tx msg fence first(Pre(RM x Gx)) (Ya0 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Y).
- exact(Yhdv input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v tab region D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos Addr KeyArg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Y). }
intro Rt;refine(Yfr h x z bs tx msg fence first(Pre(RM x Gx))_).
exact(Yfr x y z bs tx msg fence first(Ya0 x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End QcB4.
Module QcB5.
Import QnM.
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
Import QD4 Qju QI5 QfZ Qhe Qzk QyT QA1 QbrR Qb9E Q8D Qdl QbZ Qup QbOf QFa QbOK Qc91 QqS Qas QZ QT Qag QZl QeY QRA QazB QazA Qan Qvo QaF Qap Qzs QmG QaE Qf8 Qaxd QdJ QQ Qac Qai Qaf Qc4 QJ QaU QbR Qaj QY Qaxc QaR QN Qat SiteTracker QG Qaz Qbz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Import QeK QcAw QcAJ QcB4 Qc41 QbZ.
Theorem Yhdy ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->(exists p,reached main sys p head) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first s ev ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->YgC s tx ->w2n msg+176<=lo ->YMT s bs tx msg ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->Ya1 start ws ->w2n pl+64<=w2n ws ->Ycm s ws bs ->YlC pl bs msg cache ->YbV s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->lo<=w2n stop ->YgA head bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib HeadPath Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Work PW Placed Location Prefix Sep Rows Packet Seed Room EndBuf Initial Fetch Run.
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
pose proof Loc as(pm0&addr0&P0&C0&K0&L0).
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))as(cm&target&Ptr&Cell&Safe&Account).
destruct HeadPath as(phead&AtHead).
pose proof(YjX input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)YeE=Some(ValWord kb)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
pose proof(YcS s ev rec(proj1 Live))as Lrec.
set(sel:=fun(_:word 64) (_:N)=>False).
assert(Own:Y7 s bs tx msg fence first sel).
{ exact(YeA s bs tx msg fence first sel _(proj1 Initial) (fun _ _ H0=>False_rect _ H0)). }
refine(Yhdn 85(or_introl eq_refl)main sys s t ev rec head bs tx msg fence first region tab log buf(proj1(proj1 Live))Path Fetch Ms Fr Gap Lrec Seed(proj2 Order)EndBuf _ Run).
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
assert(Hm:YgC h tx)by(exact(proj2(YgX s h tx msg Eq)Marks)).
assert(Mode:Yci h bs tx msg fence first target \/QmG.Ycv bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(Yca s h bs tx msg fence first target(Ya0 s h bs tx msg fence first Eq)Created). }
exact(Yhdx sel s input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r tab region D M Sys Body U P Sponge Nib OriginHead Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL GapK After O BA LowF(fun p u A=>Sk p u(Y8 _ _ _ _ A))Safe Ptr Cell(Yiy s h bs target Eq Account)Ch Sep Mode PW(Ypg s h ws bs Eq Placed)Location Hm(Ya0 s h bs tx msg fence first Eq sel Own)ltac:(intros ? ? ? ? H0;contradiction)Packet Seed Room EndBuf(band_state_frame head s h bs tx msg fence first region tab log buf Eq Initial) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs) (Yc2 s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows) (pinned_frame s s h bs tx msg Eq(conj Reads(fun _ _=>eq_refl)))Older Above Eval Good End).
Qed.
End QcB5.
Module QcB6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qzk QmB Q7X Qbc7 QbcC QbhU Qbbk Qbaq QE5 QbYS Qas QT Qaw QZl Qan Qco QaF QaG Qah QaE QoL QQ Qbc Qai QJ QN QG Qaz QdZ.
Import QbcG QbgI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import BBCopy Qbl5 Qblb Qbis QbcG Qeb Qzk QbSK QmB QbiZ Qbif QbgI Qbiy QbjC Qbj0 Qbj9 Qbj4 QbcC Qbj2 QE5 QbWs QbmU QcE Qas QT Qaw QZl Qgp Qan Qco QaF FrameIterationWork QaG Qah QaE QoL Qfp QQ Qbc Qai QJ Qab QY QN QG Qaz.
Import Qup QcAJ Qc41 QcAZ QA1 QaI QcB5 QbRJ.
Theorem Yhdz input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YeD s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybe start pl ->(exists p,reached main sys p head) ->w2n(YE bs)+64<=w2n log ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Yfn bs tx msg fence first s ->YgA head bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib HeadPath KeyGap G O BA Low Older Above Len After Key Kpl PL Layout(((B&Xs) &Chain) &_)Joint Fetch Call Saved.
pose proof(YRL s bs pl rows n bo arr tx log builder msg fence first Joint)as ReadFacts.
destruct Joint as(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf).
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yaa guestAst _ s0 D)as Base.
assert(Align:Yiq s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold YzO in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybx s ev 32)A). }
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
intros Seed Room EndBuf Initial.
exact(Yhdy ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb tab region D M Base Root Site Time U P Sponge Nib HeadPath Kpl PL Fr Gap Align L(proj1 Ix) (proj1 Saved ev Ev)G KeyGap After O BA Low Older(proj1(proj2 Saved))Above ReadFacts Key Work PW Placed Location Prefix Sep Rows Len Seed Room EndBuf Initial Fetch Call).
Qed.
Import ListNotations.
Theorem Yhe0 input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab cell dir floor packet stop:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybe start pl ->(exists p,reached main sys p head) ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->FLOOKUP(globals x)YeE=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->Yfn bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YlF x ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YhdE[85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YhdE[84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Nib HeadPath G O BA Low Older Above Len Key Kpl PL Read Before After Layout Sep Bank Live Fuel Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=85))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:Yj en=Yj x)by reflexivity.
pose proof(Yas _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Yhdz input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab D(proj1(Ysc x en Fuel Eq))Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Nib HeadPath KeyGap(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq G)O BA Low Older Above Len After Key Kpl PL(Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YB0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yox bs tx msg fence first x en Eq Read)Seed LogBuf EndBuf Ia).
Qed.
End QcB6.
Module QcB7.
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
Import QiD Qbl5 QbYq Qbmo Qas QZ QT QU Qco Qaa QaE QQ Qbu Qac Qaq QJ QkB QN Qat SiteTracker Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Import Qbv QYW Qaz QcAc QaD Qaa QcAJ QcAI Qc41 QbX8 QeK QbYo QnJ Q9Y QaR.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>YoI o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma Yhe1 head region tab(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n bs ->YbF x msg ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros M B At Here En Run Low(Ord&_) (_&_&Bt&Tk)Gap EndBuf(Own&Old).
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygj o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyC y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl y ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl y msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
pose proof Lay as(_&_&_&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_).
set(X:=band_owns region bs buf).
set(O:=fun ptr size=>X ptr size \/YS bs pl rows n bo arr tx log builder fence first ptr size).
assert(RO:Y7 y bs tx msg fence first O).
{ exact(YrV y bs tx msg fence first X _(YhE x y bs tx msg fence first X eq_refl Own)RM). }
split.
- refine(YeA z bs tx msg fence first X O _(fun ptr size I=>or_introl I)).
refine(YgMX y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit)_ _ _ RO).
+right;left;left;left;split;reflexivity.
+right;left;right;split;reflexivity.
+right;right;split;reflexivity.
- assert(Above:w2n tx<=w2n(Yo a)).
{ rewrite TA,(proj1 Links);change(w2n msg+176<=w2n(load_table(memory y)msg 152))in Ord;lia. }
pose proof(YhdK y z hp a _ bs tx Mx Hp Lim Row Low ltac:(lia)ltac:(lia)Above(YgQo y z ev a _ v Fr Mx Act S168 Key Run))as Keep.
intros ptr W;rewrite Keep;[exact(Old ptr W)| |].
all:destruct W as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Warm.
End QcB7.
Module QcB8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QiD QfZ Qbl4 Qbl6 QbiM QEb Qdl QbZ Qh0 Qas QT QU Qan QaE Qf8 QQ Qba Qac Qai Qaq QJ Qab QY QN SiteTracker QG.
Import Qbl5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import QcAO QcAN QcAK QcAJ Qc41 QcAH Qaz QaJ QgY.
Theorem Yhe2 input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower bs pl rows n bo arr tx log buf msg fence first head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=band_state head bs tx msg fence first region tab log buf in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yak x bs pl rows n bo arr tx log builder msg fence first ->mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yj h=Yj o ->YcA bs tx msg fence first o ev ->Yaj bs tx ->lreach opcode h site x ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Into.
destruct(YgoA input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D(reached_trans _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(YiX x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
pose proof(Ycu x y bs pl rows n bo arr tx log builder msg fence first eq_refl Layout)as RM.
destruct(band_state_frame head x y bs tx msg fence first region tab log buf eq_refl Old)as(Own&Pre).
pose proof(YyX head y bs tab log buf Seed Pre)as Sy.
destruct Key as[Sep|New].
- assert(Mode:Yet y bs tx key).
{ destruct Sep as[Low|Hi];[exact(Yp0 y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
destruct(Ygo y bs tx key(proj2(proj2 I))Mode)as(Kp&Kb).
destruct(Yhcs input ctxt s0 k y z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run Bound RM Sponge key Kp Kb A Own Sy Gap LBuf EndBuf)as(Rz&Post).
exact(conj Rz(YJE head y z bs tab log buf Pre Post)).
- destruct(YlJ y bs tx msg fence first key(Yca x y _ _ _ _ _ _(Ya0 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I)))as(Tx&Bl).
destruct(Yhcv input ctxt s0 k y z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run Bound RM Sponge key Tx Bl A Own Sy Gap LBuf EndBuf)as(Rz&Post).
exact(conj Rz(YJE head y z bs tab log buf Pre Post)).
Qed.
End QcB8.
Module QcB9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qbf QiD Qbl4 Qbl6 QbYq Qh0 Qas QT QU Qan Qaa Qah QaE Qf8 QQ Qbu Qac Qai Qaq QJ QaU QY QN SiteTracker QG Qad.
Import Qbl5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import QgY QcB0 QcAJ QcAg Qc41 Qaz QaJ.
Theorem Yhe3 input ctxt s0 k sys(en z:S)ret lower bs pl rows n bo arr tx log buf msg fence first target head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=band_state head bs tx msg fence first region tab log buf in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yak en bs pl rows n bo arr tx log builder msg fence first ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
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
pose proof(YaP _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(YiX en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ygo x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
assert(Mid:C y).
{ exact(optional_band input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first head region tab buf D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_introl(conj Kp Kb))eq_refl(Ycu en x bs pl rows n bo arr tx log builder msg fence first eq_refl Layout)Seed Gap LBuf EndBuf(band_state_frame head en x bs tx msg fence first region tab log buf eq_refl Live)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(YhdQ head y _ bs tx msg fence first region tab log buf Seed ltac:(lia)EndBuf _ Mid).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Theorem Yhe4 input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower bs pl rows n bo arr tx log buf msg fence first head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=band_state head bs tx msg fence first region tab log buf in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yak x bs pl rows n bo arr tx log builder msg fence first ->mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YJ site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout M B At Here En Run Old.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Into.
destruct(YVA h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaK _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(Yhe3 input ctxt s0 k sys y z v lower bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w head region tab D Sys(reached_trans _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Seed Gap LBuf EndBuf(Ycu x y bs pl rows n bo arr tx log builder msg fence first eq_refl Layout) (YiX x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit) (band_state_frame head x y bs tx msg fence first region tab log buf eq_refl Old)Run).
Qed.
End QcB9.
Module QcBA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QT QbMl Qb0t Qav Qeu QajN QaE QQ Qba Qeh Qf2 QdF Qaf Qaq Qaci QJ QbMj Qaj QN Qc5 Qaz QbMq Qbz Qak QFq.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation Yu9:= (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qeh.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaD clear_site in_clear)(functions guestAst)=true/\ reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yu9,One)) /\ YeU(strlit "htab_set")=true/\YeU(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Import Qac Qs2 Qnc Qaa QaT QWB Qat Qa0 Qc41 QcAH QQf Qau.
Theorem Yhe5 {F}(en caller:state 64 F)bs pl rows n bo arr tx log builder msg fence first root buf:mapped en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YgA en bs root ->88<=w2n bs ->w2n buf<=w2n tx ->reached clear_storage en YJx caller ->YpH en caller bs root log buf.
Proof.
intros Map(Ready&Reads&Floor&Linked)Order Key High After(_&_&Bt&Tk)Low EndBuf At.
set(P:=fun s=>YpH en s bs root log buf).
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Old a A;rewrite(f_equal fst Data:memory t=memory s);exact(Old a A). }
assert(Seed:P en)by(intros a A;reflexivity).
assert(Range:forall a,YhcY bs root log buf a ->w2n bs<=w2n a/\w2n a+8<=w2n tx/\ (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a)).
{ intros a[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site YJx=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(YdbD clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee clear_storage en YJx caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(YdJ _(@Yb3 F 10)p Good s t r(YN _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@Yb3 F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcD s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yal s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YSZ en s p(strlit "htab_set")xs bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here ltac:(vm_compute;reflexivity))as Init.
destruct Init as(Tables&Indexes&Ordered&Links&_).
pose proof(Yd0 s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl(conj Tables(conj Indexes(conj Ordered Links))))as Tz.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Y2V en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
pose proof(YftK en s p xs(YE bs)ls rt(proj1 Map)Key Fit Visit Here Enter)as Arg.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(YAZ z bs pl rows n bo arr tx log builder msg fence first spec tab(proj1 Tz)Member Field)as(hp&row&H&Hi&Id&_&R&_).
pose proof(proj1(proj2(proj2 Tz))spec tab Member Field)as Above.
subst tab.
pose proof(YSc z hp row(Yo row)88 R(or_introl(conj eq_refl eq_refl)))as Top.
set(X:=fun b len=>b=bs/\len=w2n tx-w2n bs).
assert(A:Yau X row).
{ intros b len c n0[-> ->]Seg;pose proof(YtX z hp row c n0 R Seg).
unfold YU;lia. }
intros a B;destruct(Range a B)as(L&U&_).
refine(eq_trans _(Live a B)).
exact(Ylk z t hp row(YE bs) (n2w 1)ret R H Hi(path_mapped _ _ _ _ Map Entered)T Arg V Run bs(w2n tx-w2n bs)a Low ltac:(lia)ltac:(lia) (proj1(YfV X row)A _ _(conj eq_refl eq_refl))ltac:(unfold YD;lia)).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcD s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yal s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yu9 z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym2 en z clear_storage Yu9(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- do 2 right;left;reflexivity. }
destruct(YjU z t(YE bs)ret Code Installed Fit Run)as(Names&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
intros a B;exact(eq_trans(Words a(proj2(proj2(Range a B))))(Live a B)).
Qed.
End QcBA.
Module QcBB.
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
Import QzM QbVu Qbki Qc41 QcAH QT QQf QU Qaa QaE QQ QJ QaJ Qnc QN Qau Qat Qaz Qae QcU Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Theorem Yhe6 {F}(s t:state 64 F)bs(tx:word 64)log hp target key ret tab buf:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->YaT s hp target ->Ya s(strlit "t")(Yo target) ->Ya s(strlit "key")key ->YgA s bs tab ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n(Yo target) -> ((exists val,YBS s hp target key/\Ya s(strlit "value")val/\ evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/ (exists root start n,mapped start/\reached root start(Yh guestFn_jdel)s/\ FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\ evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->YpH s t bs tab log buf.
Proof.
intros M H Fit J Cap Tr T K(_&_&Bt&Tk)Low Gap After EndBuf Upper Run.
assert(OH:w2n(Yo target)<=w2n hp).
{ pose proof(YSc s hp target(Yo target)88(proj1 Tr) (or_introl(conj eq_refl eq_refl)));lia. }
set(post:=(n2w(w2n log+YP):word 64)).
assert(Post:w2n post=w2n log+YP)by(unfold post;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
set(X:=fun(b:word 64)len=>(b=log/\len=YP) \/(b=bs/\len=w2n log-w2n bs) \/ (b=post/\len=w2n buf-w2n post)).
assert(Size:24<=YP)by(vm_compute;discriminate).
assert(Bounds:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[-> ->]|[[-> ->]|[-> ->]]];lia. }
assert(Group:forall r,Ybl s hp r ->w2n tx<=w2n(Yo r) ->Ydn s hp X[r]).
{ intros r R Above;split.
- intros q[<-|[]];split;[exact R|].
intros b len c n Own Seg;pose proof(YtX s hp r c n R Seg).
unfold YU;destruct Own as[[-> ->]|[[-> ->]|[-> ->]]];lia.
- intros q u[<-|[]] [<-|[]]Ne;contradiction. }
assert(Keep:forall b len a,X b len ->YU b len log YP ->YD b len a ->memory t a=memory s a).
{ destruct Run as[(val&Q&V&Run)|(root&start&n&Ms&At&N&Run)].
- destruct(Ygt3 s t hp log target key val ret X[]M H Fit J Cap Tr Q T K V(Group target(proj1 Tr)Upper)ltac:(intros q[])Bounds(or_introl(conj eq_refl eq_refl))Run)as(_&_&_&_&_&_&_&_&_&Save&_);exact Save.
- destruct(YgK6 root start s t hp log target key n ret X[]Ms At H Fit J Cap N Tr T K(Group target(proj1 Tr)Upper)ltac:(intros q[])Bounds(or_introl(conj eq_refl eq_refl))Run)as(_&_&_&_&Save);exact Save. }
intros a[Inside|[-> | -> ]].
- apply(Keep post(w2n buf-w2n post));[right;right;auto|unfold YU;lia|unfold YD;lia].
- apply(Keep bs(w2n log-w2n bs));[right;left;auto|unfold YU;lia|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- apply(Keep bs(w2n log-w2n bs));[right;left;auto|unfold YU;lia|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QcBB.
Module QcBC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import QcBB QfZ Qc41 QcAH Qdl QZ QT QJX QJs QU Qvo QaE QQ Qac QJ QcF Qxy QY QN Qat QG Qaz QaT QdB QbE Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition spec:=Build_record_table 16 20 24 32.
Theorem Yhe7(start en s t:S)ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf key:let Rows:=fun x:S=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start commit en ->Ya en(strlit "addr")key ->reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->Yb7 s tx ->Ycp bs tx msg fence first s key ->Rows s ->YgA s bs root ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YpH s t bs root log buf.
Proof.
intros Rows M Before Low After At Addr Site Run Fields Read R Seed Base Fit Above EndBuf.
destruct R as(prior& (rn&N&_&D&_& (hp&old&fresh&warm&Lay) &O&_) &_).
pose proof Lay as(H&Al&Lim&_&_&_&_&_&_&Ts&_&Bind&_&Gr&_).
destruct D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
pose proof(proj1(path_mapped _ _ _ _ M At))as Code.
destruct(Yzr en s tx Code Site Ts)as(tab&arg&value&Dom&Slot&T&K&V).
pose proof(Yzb en s key Code Addr Site)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord key))in Exact.
assert(arg=key)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst arg.
assert(Member:List.In spec tx_rows)by(right;now left).
pose proof(Fields spec tab Member Slot)as Bound.
destruct(O hp rn H N 16(or_introl eq_refl))as(r&Sr&Tr&_).
assert(Ar:Yo r=tab)by(rewrite Slot in Sr;injection Sr;auto).
subst tab.
refine(Yhe6 s t bs tx log hp r key ret root buf(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Site))H Lim J Cap Tr T K Seed Base Fit Above EndBuf ltac:(lia) (or_introl(ex_intro _ value(conj _(conj V Run))))).
destruct Read as[Sep|Created].
2:{ left;right;exact(YgUf s bs tx msg fence first key spec hp r Created Member eq_refl Slot H(proj1 Tr)). }
destruct(Ybv s tx tx_rows fresh spec Bind Member)as(pre&actual&post&Ord& (Field&Bytes&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
assert(r=actual)by(apply(Yba s hp hp r actual(proj1 Tr)(proj1(proj1 Gr actual I)));pose proof(proj2 Field)as B;change(Yl s tx 16=Word(Yo actual))in B;rewrite Slot in B;now injection B).
subst actual;change(Yaw r=20)in Bytes.
destruct Sep as[Small|High].
- left;right;pose proof Tr as((_&_&_&_&_&_&_&End&pos&_&_&_&Layout&_) &_).
assert(SmallKey:w2n key+Yaw r+7<=w2n(Yo r))by lia.
exact(proj2(YdBd s(Yo r)hp _ _ _ pos _ key _ _ Layout End Al(or_introl SmallKey))).
- right;rewrite Bytes;exact High.
Qed.
Theorem Yhe8(start s t:S)ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf key:mapped start ->reached QG.entry_call start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Ya s(strlit "t")address ->Ya s(strlit "key")key ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YgA s bs root ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n address ->YpH s t bs root log buf.
Proof.
intros M At Run T K(prior& (rn&N&_&D&_) &_)Seed Base Fit Above EndBuf Floor.
destruct D as(hp&outer&registry&_&_&Id& (_&_&_&_&H&Lim&J&Cap& (Tr&_) &_) &_).
subst address.
exact(Yhe6 s t bs tx log hp outer key ret root buf(path_mapped _ _ _ _ M At)H Lim J Cap Tr T K Seed Base Fit Above EndBuf Floor(or_intror(ex_intro _ _(ex_intro _ _(ex_intro _ rn(conj M(conj At(conj N Run)))))))).
Qed.
End QcBC.
Module QcBD.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QYN Qju QbZi QfZ QCp Qbfd Qdl QFa QbOK QDl QZ QT QJs QbMm QU Qvo QaE QQ Qba Qac QEa QJ Qec Qab Qaj Qfc QbMs QbMr QaJ QOB QN Qat QG Qaz Qbz QaT Qae QdB Qkg Qa0 QFq.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcAK QcBC QcAH Qc41.
Theorem Yhe9(start en t:S)floor kbuf address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca root buf:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in let Cache:=fun x:S=>YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first in mapped start ->reached QG.entry_call start commit en ->88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhz bs pl bo tx log msg fence L item ->Rows en ->Cache en -> (forall u v value,reached commit en clear_storage u ->R u ->Yb0 u bs tx ->Yb7 u tx -> (forall spec,List.In spec tx_rows ->Ygp u tx spec) ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->YgA u bs root ->Rows v/\Cache v/\YpH u v bs root log buf) ->mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya en(strlit "addr")ca ->Ycp bs tx msg fence first en ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->YgA en bs root ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YpH en t bs root log buf.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run Seed BsLow GapKey Above EndBuf.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb0 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygp st tx spec) /\ Ycp bs tx msg fence first st ca/\Rows st/\Cache st/\YpH en st bs root log buf).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Read&Ru&Cu&Bu);split.
- exact(YxO u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEI u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yic u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YBQ u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(Yca u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(Yrx u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YxN u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold Yn;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
split;[|intros q B;rewrite E;exact(Bu q B)].
refine(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Writers:Yyp commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yj u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Read&Ru&Cu&Bu).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Ygt8 start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv&Cv&_).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
pose proof(Yhe7 start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf ca M Before Low After At Addr Visit Eval Ordered Read Ru(YyX _ _ _ _ _ _ Seed Bu)BsLow GapKey Above EndBuf)as Bw.
pose proof(YJE _ _ _ _ _ _ _ Bu Bw)as Bv.
destruct Read as[Sep|Created].
+assert(Supported:forall z hp row key,Ya u(strlit "key")key ->reached jset u(Yh guestFn_htab_set)z ->Yn z hp ->Yl z tx 16=Word(Yo row) ->Ybl z hp row ->Ya z(strlit "key")key ->Yaw row=20 ->w2n tx+72<=w2n(Yo row) ->YO7 z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(Yzb en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(YftQ en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv(conj Cv Bv))))))).
+destruct(Yggs en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(Yca u v _ _ _ _ _ _ Own Created))(conj Rv(conj Cv Bv))))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(Y4e u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
destruct(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval(YyX _ _ _ _ _ _ Seed Bu))as(Rv&Cv&Bw).
split;[|exact(conj Rv(conj Cv(YJE _ _ _ _ _ _ _ Bu Bw)))].
destruct Read as[Sep|Created];[now left|right].
refine(Yca u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(YgTM u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(Y0H en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0(conj C0(fun q _=>eq_refl)))))))))as(_&_&_&_&_&_&_&Result).
exact Result.
Qed.
End QcBD.
Module QcBE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9L Qju QblG QblJ QblK QMm Qdl QbOK Qas QZ QT QUm QbMl QU Qvo QaE QQ Qba Qac QJ Qab Qaj QY QN Qc5 QG Qaz QbMq Qbz QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QcAK QcBA Qc41 QcAH QcBC.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>YbN x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
  Theorem YheA start u t ret L ws item kb root:mapped start ->reached QG.entry_call start clear_storage u ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhz bs pl bo tx log msg fence L item ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows L u ->Cache ws item kb u ->evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->YgA u bs root ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YpH u t bs root log buf.
Proof.
intros M Visit Base Span Gap Order KeyGap After Init Key Ru Cu Run Seed Low Above EndBuf.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
set(P:=fun x:S=>Rows L x/\Cache ws item kb x).
assert(Same:forall a b:S,Yx b=Yx a ->memaddrs b=memaddrs a ->be b=be a ->P a ->P b).
{ intros a b Data Dom Byte(Ra&Ca);split.
- refine(YzW a b bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After _ Ra).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- exact(YfxG a b ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Ca). }
destruct(YftY u t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
intros q B;now rewrite(f_equal fst Early:memory t=memory u).
- assert(Pre:P caller).
{ refine(YgtS u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(YgtR x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv(path_mapped _ _ _ _ Map Entered)Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz&Cz).
pose proof Init as(Ready&Reads&Floor&Links).
destruct(YSZ u caller YJx(strlit "jdel")Y6F bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(R&Indexes&Ordered&Linked&Whole&Scratch&Message).
pose proof(Yd0 caller z _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry) (conj R(conj Indexes(conj Ordered Linked))))as Tz.
assert(Eq:Yl z tx 32=Yl u tx 32).
{ change(Yl(Yj z)tx 32=Yl u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
pose proof(proj1 Init)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YZP u z tx(proj1(path_mapped _ _ _ _ M Visit))Seen Ts)as(tab&addr&_&Slot&T&K).
rewrite<-Eq in Slot.
pose proof Rz as(prior& (rn&State) &_).
pose proof State as(_&_& (_&outer&_&_&_&Id& (_& (_&Field) &_) &_) &_).
rewrite Slot in Field;injection Field as A.
assert(tab=address)by congruence;rewrite H in T,Slot.
assert(High:w2n tx+72<=w2n address).
{ exact(proj1(proj2(proj2 Tz))(Build_record_table 32 20 24 8)address ltac:(do 3 right;now left)Slot). }
pose proof(Yhe5 u caller bs pl rows n bo arr tx log builder msg fence first root buf Map Init Order Key KeyGap After Seed Low EndBuf At)as Bc.
assert(Bz:YpH u z bs root log buf).
{ intros q B;rewrite(f_equal(@memory 64 _)Entry:memory z=memory caller);exact(Bc q B). }
pose proof(Yhe8 start z last value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L root buf addr M Path Eval T K Rz(YyX _ _ _ _ _ _ Seed Bz)Low KeyGap Above EndBuf ltac:(lia))as Bl.
intros q B;rewrite(f_equal(@memory 64 _)Exit:memory t=memory last).
exact(eq_trans(Bl q B)(Bz q B)).
Qed.
Import QcBD QblL.
Theorem YheB start u t ret ca L ws item kb root:mapped start ->reached QG.entry_call start commit u ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhz bs pl bo tx log msg fence L item ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows L u ->Cache ws item kb u ->Ya u(strlit "addr")ca ->Ycp bs tx msg fence first u ca ->evaluate(commit,u)=(Some(panSem.Return ret),t) ->YgA u bs root ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YpH u t bs root log buf.
Proof.
intros M Visit Base Span Gap Order High After(RM&Index&Floor&All)Key Ru Cu Arg Read Run Seed Low Above EndBuf.
pose proof Ru as(_& (_&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(Yhe9 start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca root buf M Visit ltac:(lia)Base Span Gap Ru Cu _(path_mapped _ _ _ _ M Visit)RM Index Floor All Order Key Before After J Cap Arg Read Run Seed Low High Above EndBuf).
intros x y v Site R I F Links Installed Rx Cx Eval Sx.
destruct(YgtU bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M(reached_trans _ _ _ _ _ _ Visit Site)Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval)as(Ry&Cy).
refine(conj Ry(conj Cy _)).
exact(YheA start x y v L ws item kb root M(reached_trans _ _ _ _ _ _ Visit Site)Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval Sx Low Above EndBuf).
Qed.
End Loss.
End QcBE.
Module QcBF.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import Qju QbYb QbZd QbYY QbiP QfZ QbiR QblL QblM Qbl4 Qbg4 Qbl6 QTg Qe5 Qdl QbYX QbZh QD8 QbZ QE5 QWt QblO QDl QEU Qas QT QDz QU QcK Qan Qah Qtt QmG QaE QQ QbF Qba Qf2 Qac Qai QdF Qaf QJ QbR QY QN Qc5 QG Qaz Qbz Qak QFq QbMu Q1B Qbl5.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeU get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import QaG QbWw Qae QcBE QcAN QcAO QcAK QcAJ QcAH Qc41 QcAI QaR Qf8 Qjr Qaa QfZ.
Theorem YheC input ctxt initial k sys origin en fin value lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient root region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->Step en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Ycv bs sender \/Yci en bs tx msg fence first sender) -> (Ycv bs recipient \/Yci en bs tx msg fence first recipient) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yge origin bs pl rows n bo arr tx log buf address msg fence first lo -> (exists ev,YF origin ev) ->YgA en bs root ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Y7 en bs tx msg fence first(band_owns region bs buf) ->Y7 fin bs tx msg fence first(band_owns region bs buf) /\ YpH en fin bs root log buf.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Good(ev&Ev)Seed0 BaseBs Above EndBuf Rt.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>YpH en x bs root log buf/\ Step x/\ R x/\ YKT en x bs tx msg fence first).
assert(Range:forall addr,Ycv bs addr ->Ynu tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,Qju.YbV origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->QbR.Ya1 start ws).
{ intros ws item Prefix;destruct Layout as(w&row&_&W&_&_&_&C&_).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
assert(Done:P fin).
2:{ destruct Done as(Band&_&_&W);exact(conj(proj1(proj2 W _ Rt))Band). }
apply(Ygta en fin P value M(conj(fun q _=>eq_refl)(conj Initial(conj Live(Yrx en en bs tx msg fence first eq_refl eq_refl eq_refl)))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Bx&Old&Tables&Word);split.
{ intros a A;rewrite(f_equal fst Same:memory y=memory x);exact(Bx a A). }
split.
{ apply(Ygss origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yd0 x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+exact(YAB en x y bs tx msg fence first Word(Yrx x y bs tx msg fence first Same Domain Byte)).
- intros x(_&_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My(Bx&Old& (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ intros a A;destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
destruct Tables as(hp' &os&fs&wm&Ptr' &_&_&_&TF&FM&MF&FH&_).
unfold Yn in Ptr,Ptr';rewrite Ptr in Ptr';injection Ptr' as<-.
destruct Seed0 as(_&_&Bt&Tk).
rewrite Below;[exact(Bx a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1(Work ws item Prefix))Before After Rows Cache). }
split.
+exact(Yq1 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+pose proof(Yq1 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(YAB en x y bs tx msg fence first Word(conj _(Yv4 x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Early].
refine(Y7i x y tx msg hp top Ptr Pt(proj1 Span)Dom Byte(marked_links x tx Links)_).
exact(YgQ5 x y bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)Ptr Dom Byte(fun a _=>Early a)).
- intros site args Here x body ls rt r y At(Bx&Old&Tables&Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yd0 x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycb en z bs tx msg fence first).
{ intros X V;exact(Ya0 x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (Ycv bs key \/Yci z bs tx msg fence first key)).
{ destruct(YLI en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\YKT z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YP6 input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)).
+exact(conj(YgTE input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz) (YZ4 input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(YgoJ input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz). }
split.
{ assert(Bz:YpH en z bs root log buf)by exact Bx.
pose proof(YyX _ _ _ _ _ _ Seed0 Bz)as Sz.
pose proof(Oz _ Rt)as Rz.
pose proof(proj1 Tz)as RM.
pose proof(proj1(proj2 Tz))as Ix.
apply(YJE en z y bs root log buf Bz).
destruct Safe as[Sep|New].
- assert(Mode:Yet z bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj RM Ix)Small)|now left]. }
destruct(Ygo z bs tx key Ix Mode)as(Kp&Kb).
exact(proj2(Yhcs input ctxt initial k z y v lower root buf log region bs pl rows n bo arr tx log builder msg fence first D Visit Releases Saved Run Time RM Sponge key Kp Kb Addr Rz Sz High ltac:(lia)EndBuf)).
- destruct(YlJ z bs tx msg fence first key New Ix)as(Tx&Bl).
exact(proj2(Yhcv input ctxt initial k z y v lower root buf log region bs pl rows n bo arr tx log builder msg fence first D Visit Releases Saved Run Time RM Sponge key Tx Bl Addr Rz Sz High ltac:(lia)EndBuf)). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
exact(YgtY input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key D Sys(reached_trans _ _ _ _ _ _ FromSys Seen)Releases Saved Run Time(Work ws item Prefix)Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(YAB en x y bs tx msg fence first Word(YAB x z y bs tx msg fence first(Yrx x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen(Bu&Old&Ready&Word)Run.
assert(Lift:forall key,Ycv bs key \/Yci en bs tx msg fence first key ->Ynu tx key \/Yci u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yca en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K)]. }
destruct(YgoM en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
assert(Both:YpH u last bs root log buf/\Step last).
{ pose proof(Ym2 en u move(Yh guestFn_modify_state_commit) (or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\Ycp bs tx msg fence first u key).
{ destruct(YId en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(Yca en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(Yca en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)]. }
destruct Addr as(key&A&Read).
split.
{ destruct(Ygsr origin bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good Ev)as(ws&item&L&Placed&Gap&Rest&Prefix).
destruct(Yk9 origin ws bs item(proj1 Prefix)Placed)as(Base&Span).
destruct(Old ws item L Placed Gap Rest Prefix)as(Rows&Cache).
exact(YheB bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb root Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span(proj1 Gap)Order High After Ready K Rows Cache A Read Run(YyX _ _ _ _ _ _ Seed0 Bu)BaseBs Above EndBuf). }
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct(Yk9 origin ws bs item(proj1 Prefix)Placed)as(Base&Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span(proj1 Gap)Order High After Ready K Rows Cache A Read Run). }
split;[exact(YJE en u last bs root log buf Bu(proj1 Both))|split;[exact(proj2 Both)|]].
exact(conj New(YAB en u last bs tx msg fence first Word Upper)).
Qed.
End QcBF.
Module QcBG.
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
Import QBo QiD Qbl4 Qbl6 Qzv QFg QE4 Qdl QbZ QE5 QblP Qh0 QfK QeA Qas QT Qag QU Qaw Qan QaF QaW Qah Qa6 QmG QaE QvZ Qcd Qbd QQ Qba Qac Qai Qdf Qaf Qaq Qsi QJ Qab Qaj QY QN Qc5 SiteTracker QG Qaz Qbz.
Import Qbl5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Import QcBF QcAJ QcAK QcAH Qc41 QbWw QaG.
Theorem YheD input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient anchor region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycp bs tx msg fence first en sender ->Ycv bs recipient ->Step en ->Yge origin bs pl rows n bo arr tx log buf address msg fence first lo -> (exists ev,YF origin ev) ->YgA anchor bs tab ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state anchor bs tx msg fence first region tab log buf en ->band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old Packet Ev Seed Low Above EndBuf(Own&Bx).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(AboveKey:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
destruct(YheC input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient tab region D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0 Packet Ev(YyX _ _ _ _ _ _ Seed Bx)Low Above EndBuf Own)as(Rt&Post).
exact(conj Rt(YJE _ _ _ _ _ _ _ Bx Post)).
Qed.
Theorem YheE input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower anchor region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI s y bs pl rows n bo arr tx log buf address msg fence first lo kb in storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->YgA anchor bs tab ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state anchor bs tx msg fence first region tab log buf x ->band_state anchor bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old Good Seed Low Above EndBuf Band.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yd0 s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgoF input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Y8 _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")YdE opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(YheD input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w anchor region tab D Sys(reached_trans _ _ _ _ _ _ Hit Into)Layout U P Call Bound(Yd0 x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgB x y bs tx msg fence first key(Ya0 x y bs tx msg fence first eq_refl)SR)RR(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Good(ex_intro _ ev(proj1(proj1(proj1(proj2(proj2 B))))))Seed Low Above EndBuf(band_state_frame anchor x y bs tx msg fence first region tab log buf eq_refl Band)).
Qed.
End QcBG.
Module QcBH.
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
Import QiD QcAJ Qbl5 QAC QbZQ QblR QblS QbXd QbYi QbWw Qc41 QcAH QbiV Qdl QbZ Qbid QE5 Qh0 Qas QZ QT Qag Qcu Qan QaF Qaa QfB QaG Qah QaE QQ Qba Qbu Qac Qai Qaq QJ Qab QY QN Qc5 SiteTracker QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YheF input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI s y bs pl rows n bo arr tx log buf address msg fence first lo kb in storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed Low EndBuf(R&_) (Rx&Old).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YKM input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Y8 _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygte input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Rel.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))as Path.
pose proof(proj1(proj1 Good)ev Ev)as Res.
split.
- refine(Ygok input ctxt initial k s y z ev rec bs tx msg fence first v D M0 Path Fr Ex Packet Res Header _ Call _ R).
intros owns Rt;exact(Ya0 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))).
- apply(YJE head x z bs tab log buf Old).
intros q W.
destruct Seed as(_&_&BaseTab&Key).
assert(LowQ:w2n q+8<=w2n tx).
{ destruct W as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
destruct Rx as(hp&os&fs&wm&H&_&Max&_&T&F&G&Top&_).
refine(Y1s input ctxt initial k y z ev hp v q D M0 Path Fr Ex H Max ltac:(lia)_ Call).
refine(Ygtf s y ev rec l q Packet Fr Slot Header _ _).
+change(w2n hp<=scratchStart)in Max;lia.
+intros data cap Data Size Small Heap.
destruct(Res l data cap Slot Data Size Small Heap)as(Above&_);lia.
Qed.
End QcBH.
Module QcBI.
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
Import QcAI QcAJ QbYY QbZU Qbl3 QAC Qc41 QcAH QbZ QI8 QeS Qci QZ QT Qa4 QIv Qcu Qaa Qap QfB QaG Qzp QbDq QQ Qkl Qac Qbr Qaq QJ Qey Q4X QaJ QN QjR SiteTracker Qaz Qc9 Qjf Qae Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Open Scope N_scope.
Import ListNotations.
Theorem YheG {F}(s h x t:state 64 F)ev rec tail bs tx msg fence first hp site args body ls rt ret head region root log buf:YgA head bs root ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->Ycb s x bs tx msg fence first ->band_state head bs tx msg fence first region root log buf x ->mapped h ->YF h ev ->YH ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YcG s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall tab,Yl s ev 136=Word tab ->forall a,Yzu s tab ev a ->memory x a=memory s a) ->YgZ x ->lreach opcode h site x ->YJ site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->band_state head bs tx msg fence first region root log buf t.
Proof.
intros Seed Lower EndBuf Pres(Rx&Old)M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvw At))Ev)as Eu.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y2u _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(Ygi _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QeS.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yl x ev 136=Word tab).
{ unfold Yl;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Yhb 136)=Some(ValWord d))in Arg.
rewrite(Yfl x ev 136 tab Eu(Ycr x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YHC s x y tx msg Step(YOE x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&Ax).
assert(Py:Yn y cursor)by exact P.
destruct(YIQ(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(Y2t y t _ My(ex_intro _ cursor(conj Py Ax))Run Logic.I)as(q&Qp&Al);rewrite Pt in Qp;injection Qp as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
pose proof Rx as(h0&os&fs&wm&Ptr&_&_&Bt&Tf&Fm&Mf&Fh&_).
unfold Yn in Ptr,P;rewrite P in Ptr;injection Ptr as<-.
assert(Frame:forall a,w2n a+8<=w2n tx \/YfPC x cursor bs tx msg(band_owns region bs buf)a ->memory t a=memory x a).
{ intros a A.
refine(Ygsn s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run(ex_intro _ cursor(conj Py _))_).
- destruct A as[L|Fz];[lia|exact(YfPD x cursor bs tx msg fence first _ Rx P a Fz)].
- intros data len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)data len Seg)as(O&Above).
destruct A as[LowA|(old&fresh&warm&L1&L2&L3&Gr&A)];[lia|].
destruct(YfHH x bs tx msg fence first owns data _(Pres owns Rt)O Above)as(h1&old' &fresh' &warm' &H1&B1&B2&B3&Ready&Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybl x cursor r)by(intros r InRow;exact(proj1(proj1 Gr r InRow))).
assert(E1:old=old').
{ apply(Y5i x x cursor h1 bs _ _ _ eq_refl L1 B1);intros r InRow;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact InRow. }
assert(E2:fresh=fresh').
{ apply(Y5i x x cursor h1 tx _ _ _ eq_refl L2 B2);intros r InRow;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact InRow. }
assert(E3:warm=warm').
{ apply(Y5i x x cursor h1 msg _ _ _ eq_refl L3 B3);intros r InRow;[apply Rl|apply Ready];apply in_or_app;right;exact InRow. }
subst old' fresh' warm'.
exact(Apart a A).
}
split.
- refine(YexI x t bs tx msg fence first cursor top _ Rx P Pt Al(conj More Cap)_ _ D Byte _).
+exact(YbU _ _(YbM(strlit "bs")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbU _ _(YbM(strlit "ts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+intros o f w O F0 W G a A;apply Frame;right;exists o,f,w;auto.
- apply(YJE head x t bs root log buf Old).
intros a A;apply Frame;left.
destruct Seed as(_&_&BaseTab&Key).
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.
End QcBI.
Module QcBJ.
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
Import QiD QcBI QcAJ QbZR Qbl5 QAC QbZQ QblR QbYi Qb8m QbWw Qc41 QbiZ QbiV QbiX Qdl QbZ Qbid QE5 QqS Qh0 Qas QZ QT Qag Qcu Qan QaF QfB QaG Qah QaE QQ Qba Qbu Qac Qai Qaq QJ Qab QY Qnc QN Qc5 SiteTracker QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YheH input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI s y bs pl rows n bo arr tx log buf address msg fence first lo kb in Ysm msg tx s ->YgC s tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed Lower EndBuf Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Ycb s x bs tx msg fence first).
{ refine(YgSs h x site args(fun u=>Ycb s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yji u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygte input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YKM input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h u q argv A C))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(Y8 _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygok input ctxt initial k s y w ev rec bs tx msg fence first val D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfr s u y _ _ _ _ _ Pre(Ya0 u y _ _ _ _ _ eq_refl))R). }
destruct(YgoY input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y15 input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(YheG s h x z ev rec tail bs tx msg fence first hp site args body ls rt v head region tab log buf Seed Lower EndBuf Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call).
Qed.
End QcBJ.
Module QcBK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qbl4 Qbl7 Qbl8 Qbl6 Qbl9 Qdl QE5 Qas QT QeY Qan QaF Qah QaE QQ Qba Qbu Qac Qai QJ Qab QN SiteTracker QG.
Import QblQ QqS Qb8m Qbl5 QblX QbWw Qbla.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import QaU QcB7 QcB8 QcB9 QcBG QcBH QcBJ QcAw QcAJ QcAg QbYq QAC Qc41 Qaz QnJ QaG QaJ.
Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>YoI s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Theorem YheI input ctxt s0 k sys t lower root stack ev rec tail l a b head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ysm msg tx s ->YgC s tx ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->YgA head bs tab ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->let C:=band_state head bs tx msg fence first region tab log buf in C s ->C t.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run Seed Low High Above EndBuf C Initial.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
refine(Yhdn 255(or_intror(or_introl eq_refl))main sys s t ev rec head bs tx msg fence first region tab log buf(proj1 St)Site Fetch Ms Fr Gap(YcS s ev rec St)Seed(proj2 Order)EndBuf _ Run).
intros h y r Hit Eq Eval Good.
change(reached main sys opcode h)in Hit.
change(evaluate(opcode,h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1 St))).
enough(Done:Step y/\C y)by exact(proj2 Done).
refine(YgQK h y ev(fun u=>Step u/\C u)r lower(path_mapped _ _ _ _ M Hit)Ev Fr _ _ _ Eval Good End).
- intros x z Mx Move(Old&Bx);split.
+exact(Ygss s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
+exact(YhdQ head x z bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Move Bx).
- intros site f args x body ls rt v z Name At Here(Old&Bx)En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Yfyu start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
split.
{ destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(Ygsy s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(Ygsw input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(Ygsx input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(Ygtd input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
- exact(Ygtl input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
- exact(Ygto input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
}
assert(RM:Yak x bs pl rows n bo arr tx log builder msg fence first).
{ destruct(Ygsr s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet(proj1(proj1 St)))as(ws&item&items&Placed&Gap0&Rows&Prefix).
destruct(Old ws item items Placed Gap0 Rows Prefix)as((_& (_&_&_&_&_&R&_) &_) &_);exact R. }
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+destruct(destruct_warm_site h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args Mh Bh At Here)as(Bal&_).
assert(W:YbF x msg).
{ destruct(proj1(proj2(proj2 B)))as(_&_& (p&A&B0&_) &L1&L2).
destruct(proj1(proj2(proj2 Bal)))as(_&_& (q&A' &B' &_) &L1' &L2').
unfold YbF;rewrite<-L1',<-L2',<-A',<-B',A,B0,L1,L2;exact(proj1 Orders). }
exact(Yhe1 s bs pl rows n bo arr tx log buf msg fence first Before After head region tab h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Low W Seed High EndBuf Bx).
+exact(Yhe4 input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower bs pl rows n bo arr tx log buf msg fence first head region tab D Sys Hit U P Time Floor Before After Seed High ltac:(lia)EndBuf RM Mh Bh At Here En Call Bx).
+exact(Yhe2 input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower bs pl rows n bo arr tx log buf msg fence first head region tab D Sys Hit U P Time Floor Before After Seed High ltac:(lia)EndBuf RM Mh Bh Eq Loc Order At Here En Call Bound Bx).
+exact(YheE input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old Packet Seed Low Above EndBuf Bx).
+exact(YheF input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed(proj2 Order)EndBuf Initial Bx).
+exact(YheH input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed(proj2 Order)EndBuf Bx).
- split;[|exact(band_state_frame head s h bs tx msg fence first region tab log buf Eq Initial)].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq).
intros w item L _ _ Rows Cache;exact(conj Rows Cache).
Qed.
End Sites.
End QcBK.
Module QcBL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbl5 Qblb Qb8m QbWx Qbis QbWw QbcG Qzk QbSK QmB QbiZ Qbif QbgI Qbiy QbjC Qbj0 Qbj9 Qbj4 QbcC Qbj2 QE5 QbWs QbmU QcE Qas QT Qgp Qan QaF FrameIterationWork QaG Qah Qzs QaE QoL Qfp QtB QQ Qbc Qac Qai QJ Qab QY QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QaI QcBK QcAJ Qc41 QcAZ.
Import ListNotations.
Theorem YheJ input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ysm msg tx s ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->Yfn bs tx msg fence first s ->YgA head bs tab ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved Seed Low High Above EndBuf Initial.
pose proof(proj1(proj1 Good))as Res.
pose proof Saved as(Loc&Marks&_).
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
exact(YheI s bs pl rows n bo arr tx log buf address msg fence first lo kb input ctxt s0 k sys t lower root stack ev rec tail l aa ak head region tab D Root Site U P Time Floor Before After Orders Marks Good Layout(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Fetch Call Seed Low High Above EndBuf Initial).
Qed.
Theorem YheK input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Ysm msg tx x ->Yge x bs pl rows n bo arr tx log buf address msg fence first lo ->Yfn bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->88<=w2n bs ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YhdE[255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YhdE[85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Orders Good Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=255))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:Yj en=Yj x)by reflexivity.
pose proof(Yas _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
exact(YheJ input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After(Y8f msg tx x en eq_refl Orders) (Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good) (Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YB0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yox bs tx msg fence first x en Eq Read)Seed Low KeyGap LogBuf EndBuf Ia).
Qed.
End QcBL.
Module QcBM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm Qc2G QNA Qc2E QbcG Q9A QO0 QbyY QEF QbZ1 QbZ0 QE5 QbZ7 Qas QT QeY Qb1 Qan Qap QaG QbD QGj Q7k QaE QbP QaV QbEJ Qbo QmL QaM QQ QbF QjM Qba Qac Qai Qb4 Qq8 QJ QaU Qab Qaj QlI QY QN QG Qaz Qlk Qar Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QcAJ QcAg QcAP Qc41 QHf.
Lemma YheL {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->refund_path x y ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf Path.
induction Path as[x y Op|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- exact(YhdQ head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Op).
- exact(YhdR stmt x y ev rec fuel r head bs tx msg fence first region tab log buf Seed Gap EndBuf Check M Fr St Run Flow).
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Bt&_).
refine(Y9s head x y bs tx msg fence first region tab log buf Seed Gap EndBuf D Bt _ Low).
intros k I;apply Keys;cbn in I;repeat destruct I as[<-|I];try discriminate;contradiction.
- intro R;exact(J(IH R)).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YheM head region tab input ctxt s0 k sys lower h t f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yaj bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in YgA head bs tab ->w2n buf<=w2n tx ->let W:=band_state head bs tx msg fence first region tab log buf in(forall pre rr,evaluate(Ydu(Yh f0),h)=(rr,pre) ->YaX rr ->Live ev rec(ev+n2w 112)%w pre ->W pre) -> (forall pre en mid,evaluate(Ydu(Yh f0),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f0)h Ybn en ->Ymc en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->(exists v,r=Some(panSem.Return v)) ->Yj t=Yj mid ->W mid) ->W t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Outer EndBuf W Write Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YhIi s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(Ydu(Yh f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->W pre ->Ytp pre t ev ->W t/\Ycs t).
{ intros pre((Watch&_) &_)L Tail.
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykg ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply YdI in Eq;cbn[Ykg List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[exact(YheL head pre t bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Path L)|].
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(Yls(Yh f0))=fst(Yls(YpE op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target YgI[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(Yh f0)))QGj.after_started))by(destruct Kind as[->| ->];reflexivity).
pose proof(YaP _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(YfRT op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(band_state_frame head mid t bs tx msg fence first region tab log buf(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(Write pre None Run I LiveP) (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YgRL en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre LiveP(Write pre None Run I LiveP) (YgRS h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:W t/\Ycs t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(YfRU op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L);exact(Reject t LiveP(Write t _ Early eq_refl LiveP)(Y2e t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya7 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YwF input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP(Write pre None Run I LiveP) (YgRY h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End QcBM.
Module QcBN.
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
Import QcD Qc2E QbZ QE5 QEU Qas Qwr QaE QnT Qlb QeR QN Qae Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcAJ Qc41 Qaa Qaz.
Lemma YheN(start origin x z:S)region tab hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in Yn x hp ->Yn z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->memaddrs z=memaddrs x ->be z=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall ws item,Yay x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgA origin bs tab ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->band_state origin bs tx msg fence first region tab log buf x ->band_state origin bs tx msg fence first region tab log buf z.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep(ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows) (_&_&Bt&Tk)High EndBuf(Rx&Old).
pose proof(Keep ws item(proj1 Cache))as Mem.
destruct(Yk9 x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&_).
pose proof(Ydo x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- refine(Y3x x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay T Al Span Bs Ts D B0 _ _ Rx).
intros a A;apply Mem;[pose proof(YKF x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(YuH x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)].
- intros a A;rewrite Mem;[exact(Old a A)| |].
all:destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcBN.
Module QcBO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYN Qbl6 Qas QT QU QbFX QgH QaF Qft QaV QbFU QQ Qbc Qay Qb4 Qct QJ Qab Qaj QtD Qgz QN Qao.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcAJ QcAP Qc41 Qaz.
Lemma YheO(s u:S)head region tab op bs tx log buf msg fence first:let Q:=band_state head bs tx msg fence first region tab log buf in mapped s ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx -> ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) -> (forall h t r,reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->(forall v,r=Some(panSem.Return v) ->Yj u=Yj t) ->Q t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t)) ->Q u.
Proof.
intros Q M Seed Order EndBuf K Fetch Call Step.
destruct(Yaz YA Yz s)as(j&W).
pose proof(Yjn _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(Ya2 s(n2w op))=Yi)by exact(proj1 M).
destruct(YhL s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYf _ s _ z op rv C Cen Hop DL Run)|exact(YfYN _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(band_state_frame head t(set_locals(locals s)z)bs tx msg fence first region tab log buf Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYg _ s _ z op exn C Cen Hop DL Run)|exact(YfYO _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout&Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YI _(Ya2 s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(band_state_frame head t entry bs tx msg fence first region tab log buf Fin Layout)as InBand.
destruct(YiU t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev&Cur&Empty&_).
destruct(Yvn entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
apply(band_state_frame head last u bs tx msg fence first region tab log buf End).
refine(Y9s head entry last bs tx msg fence first region tab log buf Seed Order EndBuf D B _ _ InBand).
+intros key I;apply Keys;exact I.
+intros q Bound;apply Words;lia.
Qed.
End QcBO.
Module QcBP.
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
Import Qbe9 Qbdv Qb8m QNA Qc2E QbnE QbU8 Qe5 QbdW Q18 QbZJ QbdY QbnG Qc2H QbgI QbZA QSf Qbf2 QE5 Qbe6 Qc2I QbnQ Qas QZ QT Qb1 Qan QaF Qbk QbJ QaG Qft Qzs QaE QoL Qbo QQ QaH Qbc Qac Qhb Qai QJ QaU Qab QlI QY QN QG Qaz Qae Qad Qc2Q.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbD Qar QmL Qba Qap QcBM QcBN QcBO QcAJ Qc41 Qbo.
Theorem YheP anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl -> (exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->YgA anchor bs tab ->w2n buf<=w2n tx ->let I0:=band_state anchor bs tx msg fence first region tab log buf in(forall h pre r ev rec,reached main sys(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Ydu(Yh(Yax op)),h)=(r,pre) ->YaX r ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Yaj bs tx ->I0 pre) ->I0 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)Layout SP(stop&Hstop&Al&Lim)Seed EndBuf I0 PrefixProof.
destruct(YgxY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YheO s t anchor region tab op bs tx log buf msg fence first Ms Seed(proj2 Order)EndBuf ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YheM s bs pl rows n bo arr tx log buf address msg fence first lo anchor region tab input ctxt s0 k sys lower h y(Yax op)r ev rec kb D Root(reached_trans _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))Seed EndBuf _ _).
{ intros pre rr Prefix Fl _.
exact(PrefixProof h pre rr ev rec(reached_trans _ _ _ _ _ _ Site Hit)Eq Prefix Fl Buf Arena Ms Fr Sep(proj1 X) (ex_intro _ aa(ex_intro _ ak L))Order). }
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre Held(value&Result)ReturnFrame.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(reached_trans _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YFi s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgbM input ctxt s0 k sys s s op lower bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(YgbJ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YgSJ s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YgS3 s bs pl rows n bo arr tx log buf address msg fence first lo start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout(ex_intro _ aa(ex_intro _ ak L))h(Yax op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Mark) &Msg&High) &_).
pose proof(Ygcw s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo N X Hp Hi Ok High Record Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(YwF input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(YeG pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:Yqc en ev rec).
{ unfold Yqc,Yl;rewrite<-(f_equal fst Data:memory pre=memory en).
exact(YVY _ _ _ _ Up(YRT _ _ _(proj1(proj1(proj2 X))))). }
pose proof(YgcW en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaC en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (Yhj pre en ev rec _(eq_sym(f_equal fst Data)) (Ygd7 s pre ev rec tail root stack Chain N Up)))). }
pose proof(YgdC en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ygxb en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(w&q&items&_&PW&_&_&Cache&_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yn en top)by(unfold Yn;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yn mid stop).
{ change(Yn(Yj mid)stop);rewrite<-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Ygfa en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
refine(YheN start anchor pre mid region tab top stop bs pl rows n bo arr tx log buf address msg fence first lo kb Htop Hz Al(conj Growth Lim)_ _ _ Before After _ LayoutPre Seed KeyGap EndBuf Held).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key Ikey;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key Ikey).
- intros ws item Live a0 Above Below.
destruct(live_cache_unique pre w q ws item(proj1 Cache)Live)as(-> & ->).
destruct Live as(_&_&_&_&_&World&_).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ygxu input ctxt s0 k op h en mid ev rec tail root stack w top D GlobalHit Op Reach Entry World ltac:(lia)He HighTop a0 Above Below).
Qed.
End QcBP.
Module QcBQ.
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
Import Qb9Z Qbm Q0I Qdq QZ QT QU Qwr QQ QcF Qae2 Qs2 Qb8x Qbh QaR QN Qau Qat QaT Qy6 Qae Qa9 QbE Qa0 QcU.
Open Scope N_scope.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque evaluate Yi guestAst.
Import QbOC Qc41 Qaa Qaz.
Theorem YheQ {F}(s t:state 64 F)bs tx msg fence first r hp key value ret tab(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->warm_binding s msg r ->YaT s hp r ->Yn s hp ->YMH(Yo r)(array_order(table_arrays_at r))(Yde(table_arrays_at r))key hp(Yaw r) ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YgA s bs tab ->Yl t tab 56=Yl s tab 56.
Proof.
intros BsOwn TxOwn FenceOwn M(h0&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Row H Q ArgD Key Val Run(Outer&_&Bt&Tk).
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
destruct(List.Forall2_app_inv_l _ _ Block)as(prefix&tail&Pre&Last&Eold).
destruct(Ybv s bs block_rows prefix(Build_record_table 32 20 24 32)Pre ltac:(right;right;right;left;reflexivity))as(l&q&u&Eq0& ((_&Qs) &_)).
change(Yl s bs 32=Word(Yo q))in Qs.
assert(Addr:Yo q=tab)by congruence.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eold;apply in_or_app;left;rewrite Eq0;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:Yo r<>Yo q)by(intro Bad;exact(Yf16(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base&_&Str&Rep).
assert(Seg:YV q tab 88)by(left;auto).
destruct(YcE s hp _ _ _ _ Rep Base Str tab 88 Seg)as(Low&Size&End).
exact(Keep tab 88(tab+n2w 56)%w Low Size End(proj1(YfV _ _)Peer tab 88 Seg)ltac:(unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia)).
Qed.
End QcBQ.
Module QcBR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaD QaB QbZ2 QbZE QbOC Qas QZ QT Q9Y Qqq QU QCk Qco Qap QQ Qhl QYW Qbr Qab QBp Qbv Qae9 Qbj QaR QN Qat QaT Qc9 Qjf Qae QcU.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import alignment.
Import ListNotations.
Import QkM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qau QcAJ QcAK QcBQ Qc41 QcAI QcAH Qaz QhN Qaa.
Lemma YheR head region outer buf(s t:S)ev rec addr ret bs pl rows n bo arr tx log builder msg fence first:YH ev ->mapped s ->Ygs s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YyJ s(load_table(memory s)ev 168)addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->YgA head bs outer ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros Fr M Setup RelKey Addr Run Seed Gap EndBuf(Rt&Old).
set(owns:=band_owns region bs buf)in*.
pose proof Setup as(_&_& (Ev&_) &_&r&b&Tables& (floor&Rows) & (A&B)).
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first ev floor r b Tables Rows A B)as(hp&H&Al&Lim&Pa&Pb&Wa&Wb&Row&_).
assert(S168:Yl s ev 168=Word(Yo r))by(rewrite Pa;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo r))by(rewrite Pa,A;apply Ybx).
destruct RelKey as(start&Start&Rel).
rewrite<-Pa in Rel;unfold Yn in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Row)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&OrdEnd&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold load_table in Rel;unfold Yl in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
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
assert(Ft:Yj t=Yj fin)by exact(eq_trans EndFrame Inner).
pose proof(Yh6 s en hp r eq_refl eq_refl eq_refl Row)as RowEn.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YrV s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(Yfx8 en fin bs tx msg fence first r hp addr(n2w 1)rv O BsR TxR MsgR Men(YhE s en bs tx msg fence first O eq_refl RO) (or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall)as(Post&Keep&_).
split.
- exact(Yen t bs tx msg fence first O owns(fun b len I=>or_introl I) (YhE fin t bs tx msg fence first O Ft Post)).
- pose proof(YyX head s bs outer log buf Seed Old)as Now.
assert(Se:YgA en bs outer)by exact Now.
pose proof(YheQ en fin bs tx msg fence first r hp addr(n2w 1)rv outer O BsR TxR MsgR Men(YhE s en bs tx msg fence first O eq_refl RO) (or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall Se)as Root.
pose proof(Yhca buf EndBuf)as Exact.
apply(YJE head s t bs outer log buf Old).
intros q A0;rewrite(f_equal memory Ft:memory t=memory fin).
destruct A0 as[Inside|[-> | -> ]].
+apply(Keep(YE bs)(Yds(YE bs)(YCW buf)));[left;right;auto|].
unfold YD,Yds;lia.
+apply(Keep bs 80 _ BsR);unfold YD;destruct Seed as(_&_&Bt&Tk).
rewrite Yq by(pose proof(w2n_lt log);lia);lia.
+exact Root.
Qed.
Import Q9A QEF QWb QbWs Qas QT Qb1 QQ QJ QN QG Qaz Qak Qsl Qc2N QSf Qar QmL Qap QaV.
Lemma YheS head region outer(x z:state 64 HostMemory.HostMemory)ev rec args p ls rt r bs pl rows n bo arr tx log buf msg fence first:mapped x ->YH ev ->YZ x ->YaE x ev rec ->Ykw x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YGQ(set_locals ls(dec_clock x))ev ->YgA head bs outer ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->band_state head bs tx msg fence first region outer log buf x ->band_state head bs tx msg fence first region outer log buf z.
Proof.
intros M Fr Ga Sx Root Enter Body Fl(addr&Arg&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2F en z ex(proj1 M)Body). }
pose proof(YMB bs pl rows n bo arr tx log buf msg fence first x en ev rec eq_refl Ga Sx Root)as Setup.
intros Seed Gap EndBuf Old.
exact(YheR head region outer buf en z ev rec addr rv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Fr M Setup Rel Arg Body Seed Gap EndBuf(band_state_frame head x en bs tx msg fence first region outer log buf eq_refl Old)).
Qed.
End QcBR.
Module QcBS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbZ2 QSf QrV Qas QT Qi9 Qap QbD QAb QaV Qfp QQ Qhq Qaq QJ QN QG Qak Qar Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QXi Qby Qx7 Qb1.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcAJ Qc41 Qaa Qaz Qc2J.
Lemma YheT head region tab log buf(x t:S)bs tx msg fence first:YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->fresh_step x t ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros(_&_&Bt&Tk)Gap EndBuf(hp&stop&Frame&_) (Rx&Old).
split;[exact(YuI x t _ _ _ _ _ _ hp stop Rx Frame)|].
destruct Rx as(q&_&_&_&H&_&_&_&TF&FM&MF&FH&_).
destruct Frame as[P _ _ _ _ _ _ _ Keep].
unfold Yn in H,P;rewrite P in H;injection H as<-.
intros a A;rewrite Keep;[exact(Old a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma YheU head region tab log buf(start x t:S)ev rec site args p ls rt r bs tx msg fence first:panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YaE x ev rec ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
intros(_&_&Bt&Tk)Order EndBuf(Rx&Old).
split.
- exact(proj1(YhP0(fun _ _=>False)start x t ev rec site args _ ls rt _ bs tx msg fence first Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl _ Rx)).
- destruct Rx as(hp&_&_&_&H&_&Hi&_&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Hi.
intros a A;rewrite Low;[exact(Old a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcBS.
Module QcBT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcBR QcBS QcAJ QcBM Qc41 Qaz QcAg QCm QbZ4 QbcG QbX9 Q9A Qbca QO0 QYw QbdR QXi Qbdw QEF QWb QbnH QHf QbZ2 QbZ3 QSf QL7 Qbwv QbWs QbZG Qas QZ QT Qli Q0X QDc Qb1 Qap Qcf QbD QaE Qfp Qbo Qql QdJ QmL QQ Qf2 QeU Qac Qaq QJ Qab Qaj QlI QN QG QCO Qak QAu QbST Qar Qa7 Qc2G Qc2J Qc2O.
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
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YheV head region tab start h pre f0 r ev rec: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yh f0)h ->Yj h=Yj s ->evaluate(Ydu(Yh f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->YgSP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->YgcX bs pl rows n bo arr tx log buf msg fence first h f0 ev ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->w2n buf<=w2n tx ->let Layout:=band_state head bs tx msg fence first region tab log buf in Layout s -> (forall site args x p ls rt v z,YaE x ev rec ->Yff x bs pl rows n bo arr tx log builder msg fence first ->YJ site(strlit "ext_code_of")args ->reached(Ydu(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YHd bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\(Layout x ->Layout z)) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack Init Safe Price Outer BandGap B128 EndBuf Layout StartBand Lookup Seed.
assert(OrderBand:w2n(YE bs)+64<=w2n tx)by lia.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x/\Tables x/\YmS s x ev msg) ->(Links ev z/\Tables z/\YmS s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YrG s x z ev msg Saved(YTF x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YAQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>Layout x/\Links ev x/\Tables x/\YmS s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(YheL head x z bs tx msg fence first region tab log buf Outer OrderBand EndBuf(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ylt s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\YZ pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z -> ((Ylt s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\YZ z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(Yg4 YgI _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YheU head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Outer OrderBand EndBuf Lx0). }
2:{ exact(YrM s x z rec Rx(Y8z start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(Y0O start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y8m _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YrG s x z ev msg Saved(conj Low High))).
- exact(proj2(YHO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ync in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeU f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YJ q(strlit "ext_code_of")args' ->reached(Ydu(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YHd bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(YgcZ s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YGQ(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Ygd opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgS0 opcode h x site args Op Mh Visit Here _).
destruct(wmark(YhS opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(YgS1 x ev ls Fr(proj2(proj2 I0))).
exact(YgRT opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YMB bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y8Q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgS7 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ exact(YheS head region tab x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga(proj1(proj2 Wa))Lx Enter Body Good Key Outer BandGap B128 Lx0). }
2:{ exact(YrM s x z rec Rx(YUN x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YrG s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(Ydu(Yh f0))h YjG en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(Y6b en z val(fun y=>Live ev rec a y/\record_words s y rec/\Layout y)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(YhdQ head u y bs tx msg fence first region tab log buf Outer OrderBand EndBuf _ Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yl;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(YgYt s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YheT head region tab log buf u y bs tx msg fence first Outer OrderBand EndBuf Fresh Su)].
destruct Fresh as(_&_&_&_&Hi).
exact(YrM s u y rec Ru(YUN u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YjG en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(YrM s x y rec Rx Kp)(Pass(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(YrM s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H StartBand)|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yze _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YEd s h H));split;auto|].
exact(YO5 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QcBT.
Module QcBU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qx1 QiD Qas QT QU QbIP Qan Qah QaE Qf8 Qul QQ QbF Qba Qac Qai QJ Qec QgY Qab QY QaJ QN QG Qaz Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QiD QT QU Qan QaE Qba Qbu Qai QJ QaU QN QG Qaz.
Import QcAN QcAa QcAK QcAJ Qc41 QcAH QRs QRI QbYs QyM.
Theorem YheW input ctxt s0 k sys ex ef v lower head region tab buf bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YgA head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf ex ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->band_state head bs tx msg fence first region tab log buf ef.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Seed LogBuf EndBuf Prefix RM C Idx Order Addr Mode Run.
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
assert(Key:Yet en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YJS true ex en tx target eq_refl A)(YDU ex en bs target eq_refl B)). }
destruct(Ygo en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Move:forall x y,Yj y=Yj x ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y)by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
pose proof(Move ex en eq_refl Prefix)as Pre.
destruct(Yhcs input ctxt s0 k en z v1 lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr(proj1 Pre)(YyX head en bs tab log buf Seed(proj2 Pre))Gap LogBuf EndBuf)as(New&Frame).
assert(CacheZ:band_state head bs tx msg fence first region tab log buf z)by exact(conj New(YJE head en z bs tab log buf(proj2 Pre)Frame)).
destruct(Y7I input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yj5 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Ygz u1 tx(YE bs))by exact(Yj5 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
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
pose proof(YhdH en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 head region tab buf RM2 C2(proj1 Order)Gap After Me2 Sk Body2 Seed LogBuf EndBuf(Move z en2 eq_refl CacheZ))as Cache2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Move u2 last2 Final(Move z2 u2 eq_refl Cache2)).
Qed.
Import Q9A QEF QbWs Qas QT Qli Qb1 Qan Qah QaE QyM QQ Qba QeU Qac Qai Qaq QJ QaU QlI QY QN QG Qaz Qak.
Lemma YheX head region tab buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n rec+104<=w2n ev ->YaE x ev rec ->Yff x bs pl rows n bo arr tx log builder msg fence first ->YJ site(strlit "ext_code_of")args ->reached(Ydu(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YHd bs tx(set_locals ls(dec_clock x)) ->YgA head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key Seed B1 B2 Old.
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
exact(YheW input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first target D Sys Path U P ltac:(lia)Sponge KeyGap After Seed B1 B2(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Old)RM C Idx Order Addr Mode Run).
Qed.
End QcBU.
Module QcBV.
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
Import Qbe9 Qbdv Qb8m Qc2E QbU8 QbdW Q18 QbZJ QbnG Qc2H QbgI QbZA QSf Qbf2 QE5 Qbe6 Qc2I QbnQ Qas QT Qan QaF Qft QaE QoL QQ QaH Qbc Qai QJ Qab QY QN QG Qaz Qae Qad Qc2Q.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qap QcBM QcBN QcBO QcAJ Qc41 QcBP QcBT QcBU QWb Q9A Qbdw QO0.
Theorem YheY anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl -> (exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->YgA anchor bs tab ->w2n buf<=w2n tx ->let I0:=band_state anchor bs tx msg fence first region tab log buf in 128<=w2n buf ->w2n log<=w2n buf ->I0 s ->I0 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read Layout SP EndHeap Seed EndBuf I0 B128 LogBuf Initial.
refine(YheP anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read Layout SP EndHeap Seed EndBuf _).
intros h pre result ev rec Hit Eq Run Flow Buf Arena Mx Fr Gap St Init Order.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(proj1 Joint)as Ix.
pose proof(conj Ix(conj(proj2 Orders)(proj1(proj2 Read))))as Tables.
pose proof(YQO s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(YgcY s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h(Yax op)ev rec lower D Root Hit U P Time Floor Order Kind Eq Arena Fr St Init Ix)as Pricing.
refine(proj2(proj2(YheV s bs pl rows n bo arr tx log buf address msg fence first lo anchor region tab start h pre(Yax op)result ev rec Kind(reached_trans _ _ _ _ _ _ Root Hit)Eq Run Flow Before After M Buf Arena Mx Fr Gap St Init Safe Pricing Seed KeyGap B128 EndBuf Initial _ Tables))).
intros site args x p ls rt v z StX Handles Here AtX Enter RunX Key. split.
- exact(YgYw input ctxt s0 k sys lower h(Yax op)site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Root Hit U P Time Floor Order Gap StX Handles Here AtX Enter RunX Key).
- exact(YheX anchor region tab buf input ctxt s0 k sys lower h(Yax op)site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Root Hit U P Time Floor Order Before KeyGap After Gap StX Handles Here AtX Enter RunX Key Seed LogBuf EndBuf).
Qed.
End QcBV.
Module QcBW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qblb Qb8m Qbis QbcG Qzk QbSK QmB QbiZ Qbif QbgI Qbiy QbjC Qbj0 Qbj9 Qbj4 QbcC Qbj2 QE5 QbWs QbmU QcE Qas QT Qgp Qan FrameIterationWork QaE QoL Qfp QQ Qbc Qai QJ Qab QY QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QaI QcBK QcAJ Qc41 QcAZ.
Import ListNotations.
Import Qbe9 Qbdv Qb8m Qc2E QbdW Q18 QbZJ QbnG Qc2H QbgI QSf Qbf2 QE5 Qbe6 Qc2I QbnQ Qas QT Qan QaE QoL QQ QaH Qbc Qai QJ Qab QY QN QG Qaz Qae Qad Qc2Q QcBV QbU8.
Import alignment.
Theorem YheZ input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Ysm msg tx x ->w2n YG<=w2n pl ->YvN start head x lower bs pl rows n bo arr tx log buf address msg fence first lo -> (exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->Yfn bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->128<=w2n buf ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YhdE[244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YhdE[255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding(stop&H&Al&Lim)Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|[E|Bad]];[apply Ne;auto|apply Ne;auto|exact(Other Bad)]. }
assert(Eq:Yj en=Yj x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(Yas _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(YheY head region tab(w2n op)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Sys Path(reached_trans _ _ _ _ _ _ At Site)Time _ Floor KeyGap Kind Fetch Call After Before(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live) (Y8f msg tx x en eq_refl Orders) (Yox bs tx msg fence first x en Eq Read) (Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)SP(ex_intro _ stop(conj _(conj Al Lim)))Seed EndBuf Low ltac:(lia)Ia).
- destruct Funding as(cut&pre&A&B&C&L&E&Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
- change(Yn(Yj u)stop);rewrite<-End;exact H.
Qed.
End QcBW.
Module QcBX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QBo Qdp QfZ QGJ QbZ Qbmo Qbne QDl QfK QeA QZ QT Qag Qaw QcK Qap Qbk QaW QaG Qah Qa6 QmG QaE QvZ Qcd Qbd QaV QQ QbF Qba Qac Qai Qbr Qdf QdF QdI QyB Qaf Qaq Qsi QJ QY QN Qc5 QG Qaz Qbz Qas QblP Qbl6 QE5 Qbl5 QcBF QbWw QaR QcAI QcAH Qc41 Qdr.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
  Theorem transfer_switch_band root region origin buf address lo kb sys input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI origin y bs pl rows n bo arr tx log buf address anchor fence first lo kb in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys prologue en ->storage_layout start origin bs pl rows n bo arr tx log buf address anchor fence first lo kb ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Ybu en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yl en msg 16=panSem.Word sender ->Yl en msg 32=panSem.Word recipient -> (Ycv bs sender \/Yci en bs tx anchor fence first sender) -> (Ycv bs recipient \/Yci en bs tx anchor fence first recipient) ->Yge origin bs pl rows n bo arr tx log buf address anchor fence first lo -> (exists e,YF origin e) ->YgA en bs root ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Y7 en bs tx anchor fence first(band_owns region bs buf) ->forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->YpH en t bs root log buf.
Proof.
intros builder Step D start U P Sys ProSite Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR Logs Act Outer BaseBS AboveBuf EndBuf Rt.
pose proof(reached_trans _ _ _ _ _ _ Sys ProSite)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good Qdp.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QGJ.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(YXB en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycr en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcD s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yd0 en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(Yrx en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycb en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,Ycv block key \/Yci en block tx anchor fence first key ->Ycv block key \/Yci m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yca en m _ _ _ _ _ _ Preserve K)]. }
assert(Mem:memory m=memory en)by exact(f_equal fst Same).
assert(Seed:YgA m block root)by(unfold YgA,YeB in*;unfold Yl in*;now rewrite Mem).
intros a InBand.
rewrite<- (f_equal(fun d=>d a)Mem:memory m a=memory en a).
refine(proj2(YheC input ctxt s0 k sys origin m t v lower buf address lo kb block pl rows n bo arr tx j anchor fence first sender recipient root region D Sys(reached_trans _ _ _ _ _ _ ProSite Move)Layout AfterKey _ Initial U P Run Time Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)Logs Act Seed BaseBS AboveBuf EndBuf(Preserve _ Rt))a InBand).
apply(Ygss origin block pl rows n bo arr tx j buf address anchor fence first lo kb Before BeforeTx en m);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))).
Qed.
End QcBX.
Module QcBY.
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
Import QCi Qzv QIw QDs QDQ QbZ Qbmo Qbnf QZ QT Qap QaG Qah QaV QQ Qac Qai QdI Qaq QJ Qab Qaj QpW QY QN Qc5 QG Qlk QE5 Qbl5 Qas QbWw QaR QcAI QcAH Qc41 QcBX QaE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YoI origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma Yhea root region sys input ctxt s0 k lower(en entry p:S)child cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybn en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step p ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybn en(Yh guestFn_frame_start)entry -> (forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->Y14 pre en bs tx msg fence first ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YF entry child ->YH child ->Yl entry child 112=panSem.Word cm ->reached(Yh guestFn_frame_start)entry prologue p ->Yj p=Yj entry ->lower<=clock(snd(evaluate(prologue,p))) ->Yge origin bs pl rows n bo arr tx log buf address msg fence first lo -> (exists e,YF origin e) ->YgA p bs root ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Y7 p bs tx msg fence first(band_owns region bs buf) ->forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->YpH p t bs root log buf.
Proof.
intros D start U P Sys Main Layout Old Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time Logs Act Outer BaseBS AboveBuf EndBuf Rt.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ygj3 pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YR5 pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.
destruct Seed as(Tp&R&K&Links).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
exact(transfer_switch_band root region origin buf address lo kb sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main(reached_trans _ _ _ _ _ _ At Pro))Layout Old Whole Time ltac:(unfold YF;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A) (YgB entry p _ _ _ _ _ recipient(Ya0 entry p _ _ _ _ _ E)C)Logs Act Outer BaseBS AboveBuf EndBuf Rt site s args body ls rt Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End QcBY.
Module QcBZ.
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
Import QbnW QbfI Qbl6.
Import QCi QbX5 QT Qag QQ QJ Qaj QN Qc5 Qac Qah Qas QbfE Qap QaV QdI Qab Qaq QY QG QaG QDs QbXd Qil Qby Qaa QbfG Qgu QAP QbCI QjF Q0S Qj9 QiK Qaf QcK QdF Qca QbK QbfJ Qf5 Qxd QbfL Qbl5 QbfK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Context(a:word 64).
Hypothesis Range:w2n bs<=w2n a/\ w2n a+8<=w2n tx.
Local Abbreviation Step:=(fun x:S=>memory x a=memory pre a).
Local Abbreviation Both:=(fun x:S=>Ready x/\Step x).
Lemma Yheb(Low:sourceBase<=w2n bs)input ctxt s0 k(p:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->forall site args,YJ site(strlit "run_precompile")args ->YcR prologue p(fun u=>Ready u/\Step u)site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr site args Here x b ls rt r y At(Init&Old)Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yia)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
split.
- exact(Ygg8 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Root Ev Fr Low site args Here x Yia ls rt r y At Init Enter Run Flow).
- transitivity(memory x a);[|exact Old].
exact(Ygg7 input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim(proj1 Range)ltac:(lia)Run Flow).
Qed.
Lemma Yhec input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YF x child ->scratchStart<=w2n floor ->Yhy x child floor ->Ready x ->Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Step y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Old Run.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
transitivity(memory x a);[|exact Old].
refine(Y1s input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim ltac:(lia)_ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(LogSpan:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
Lemma Yhed(x y:S):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init&Old);split.
- exact(Ygg4 pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- now rewrite(f_equal fst E:memory y=memory x).
Qed.
Lemma Yhee input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->scratchStart<=w2n floor ->Yhy p child floor -> (forall w,w2n floor<w2n w ->YxS p w) ->Both p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z -> (forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Both t) -> (forall site args,YJ site(strlit "run_precompile")args ->YcR prologue p Both site(strlit "run_precompile")args) ->Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Ygg3 as Check.
refine(YvW prologue p Both Yhed YIC _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y5T f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:Yhy x child floor).
{ apply(YuF p x child floor Fr Fresh).
intros w Later.
refine(YZn input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u args0 bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u args0 bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YN _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcD x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(YR5 pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl(proj1 Prev))as TablesX.
split.
+exact(Ygg0 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
+exact(Yhec input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX(proj2 Prev)Body).
Qed.
End Prologue.
End QcBZ.
Module QcBa.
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
Import QCi QbnV QbnX QDs QbnY QbnZ Qbgb QDQ QbgV Qbng QbgU Qbmi QT Qil Qan Qaa Qbk QaG Qah QbP QQ Qac Qai QJ QaU Qab Qaj QY QN Qc5 QG Qlk QD9 Qbni Qbnj Qbnl Qbnm Qbnh QE5 Qbl5 Qbl6 Qas QaE Qae QcBY QcBZ Qc2c QcAJ Qk1 QdX Qap QbWw QcAH Qc41 QcAK Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YoI origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma Yhef head region tab sys input ctxt s0 k lower(en t:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybn en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybn,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->Y14 pre en bs tx msg fence first ->YgyP en t rec ->memaddrs t=memaddrs en ->be t=be en ->Yge origin bs pl rows n bo arr tx log buf address msg fence first lo -> (exists e,YF origin e) ->YgA head bs tab ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->w2n(YE bs)+64<=w2n log ->band_state head bs tx msg fence first region tab log buf pre ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows Opened Dt Bt Logs Act Outer BaseBS AboveBuf EndBuf KeyGap(Rt&Old).
split.
{ exact(proj1(YhPU pre bs pl rows n bo arr tx log builder msg fence first(fun _ _=>False)input ctxt s0 k lower en t rec D U P(reached_trans _ _ _ _ _ _ Sys Main)Data Dom Byte Time Low T J Rows Opened Dt Bt _ Rt)). }
destruct Opened as(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&Keys&Older&Globals).
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
pose proof(YyX _ _ _ _ _ _ Outer Old)as SeedPre.
pose proof SeedPre as(_&_&Bt0&Tk).
pose proof(proj1 T)as(h0&_&_&_&_&_&Lim0&_&TF&FM&Top&FH&_).
change(w2n h0<=scratchStart)in Lim0.
intros a0 Inside.
assert(Span:w2n bs<=w2n a0/\w2n a0+8<=w2n tx).
{ destruct Inside as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
assert(Away:Yfq child cr a0).
{ pose proof(proj2 Fr)as(Roof&_).
change scratchEnd with 2965299200 in Roof.
split;[intros i I|];intro Eq;subst a0.
- cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;rewrite Yq in Span by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq in Span by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite(f_equal fst End:memory t=memory final).
transitivity(memory entry a0).
2:{ rewrite Older by lia;rewrite(f_equal fst Data:memory en=memory pre);exact(Old a0 Inside). }
refine(proj2(Y4x entry final child cr a0 out Mi Empty Ev Cur Fr Gap Away _ Run)).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygj5 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yj p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
assert(Initial:Step p).
{ apply(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E).
pose proof(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&_).
assert(H:Yn entry hp).
{ unfold Yn;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(YgyN origin pre entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr0 H Al(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte)_ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros ws item _ _ a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
assert(PriorMem:forall a,YhcY bs tab log buf a ->memory p a=memory pre a).
{ intros a I;rewrite(f_equal memory E:memory p=memory entry),Older,(f_equal fst Data:memory en=memory pre);[reflexivity|].
destruct I as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
pose proof(Yhea pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first tab region sys input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP Logs Act(YyX _ _ _ _ _ _ SeedPre PriorMem)BaseBS AboveBuf EndBuf(proj1(proj2 Seed)_ Rt))as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
transitivity(memory pre a0);[|symmetry;exact(PriorMem a0 Inside)].
refine(proj2(Yhee pre bs pl rows n bo arr tx log buf msg fence first a0 Span input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed(PriorMem a0 Inside))Body Flow TimeP _(Yheb pre bs pl rows n bo arr tx log buf msg fence first a0 Span Low input ctxt s0 k p child D Visit A Fr))).
- change(Yhy(Yj p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y0C input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
rewrite(Frame site x args body ls rt Seen Here Enter v y Call Good a0 Inside);exact(PriorMem a0 Inside).
Qed.
End Prologue.
End QcBa.
Module QcBb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QVs QcAN QcB9 QcAK QcAO QcAJ QCm QfZ Qc41 QEb Q9A Qbca QO0 QcAH QbgK QbgW Qdl QKv QSf QE5 QEU Qas QzG QT QU Qli Qan Qaa Qap Qbl QaG Qft Qah QaE Qf8 Qfp QmL QQ Qba QYW Qac Qai Qaq QJ QaU Qab QY QN QG Qaz Qak Qar Qad.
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
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Yheg head region tab input ctxt s0 k sys h op ev rec a lower kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb -> (op=241 \/op=242) ->mapped h ->YF h ev ->Yj h=Yj s ->YZ s ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Ylc bs pl rows n bo arr tx log buf msg fence first s ->YcA bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->cellP s ev rec a(memory s a) ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->reached(before_mark Yb8(Yh f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) -> (f=strlit "get_account" ->sender_site site=true) ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
pose proof Layout as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk9 s ws bs item(proj1 Cx)Placed)as(Low&End).
intros Seed KeyGap LogBuf EndBuf Old.
destruct(band_state_frame head x(set_locals ls(dec_clock x))bs tx msg fence first region tab log buf eq_refl Old)as(Own0&Pre).
pose proof(YyX _ _ _ _ _ _ Seed Pre)as Sy.
destruct Names as[->| ->].
- destruct(Ygiv bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter(Y3D s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yet en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygo en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
destruct(Yhcs input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Own0 Sy KeyGap LogBuf EndBuf)as(Rz&Post).
exact(conj Rz(YJE head en z bs tab log buf Pre Post)).
+assert(Held:Yci en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YhE x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YlJ en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(Yhcv input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Own0 Sy KeyGap LogBuf EndBuf)as(Rz&Post).
exact(conj Rz(YJE head en z bs tab log buf Pre Post)).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YYU op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YMB bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
destruct Le as((_&_& (Ix&_) &_) &_).
exact(Yhe3 input ctxt s0 k sys en z val lower bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w head region tab D Sys Path U P Time Floor Before After Seed KeyGap LogBuf EndBuf(proj1(proj1 Ix)) (proj1 Ix)Addr KeyArg(conj Own0 Pre)Run).
Qed.
End Loss.
End QcBb.
Module QcBc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcAg QcBS QcBR QcBU QcBb QcBM QcAJ QCm QuM QbcG Qc41 QbX9 Q9A Qbca QSr QbdZ QO0 QYw QbdR QXi QbgX Qdl QEF QWb QHf QbZ2 QbZ3 QSf QL7 QE5 Qas QzG QZ QT Qli Q0X QDc Qb1 Qan Qap Qcf Qbl QaG Qft QbD Qah QaE Qfp Qbo Qql QdJ QmL QyM QQ Qba Qf2 QeU Qac Qai Qaq QJ QaU Qab Qaj QY QN QG Qaz QCO Qak QbST Qar Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma Yheh head region tab buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n rec+104<=w2n ev ->YaE x ev rec ->Yff x bs pl rows n bo arr tx log builder msg fence first ->YJ site(strlit "ext_code_of")args ->reached(before_mark Yb8(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YHd bs tx(set_locals ls(dec_clock x)) ->YgA head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intros Outer LogBuf EndBuf Old.
exact(YheW input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first target D Sys Path U P ltac:(lia)Sponge KeyGap After Outer LogBuf EndBuf(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Old)RM C Idx Order Addr Mode Run).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yhei head region tab input ctxt s0 k sys lower h pre op r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(before_mark Yb8(Yh f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->YgSP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcA bs tx msg fence first s ev ->YgA head bs tab ->128<=w2n buf ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\ band_state head bs tx msg fence first region tab log buf pre.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target Outer B128 LogBuf EndBuf StartBand.
pose proof(proj2 Order)as OrderBand.
pose proof KeyGap as BandGap.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YgbO s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
set(LayoutAt:=band_state head bs tx msg fence first region tab log buf).
assert(M:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
assert(Ev:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ygix s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x/\Tables x/\YmS s x ev msg) ->(Links ev z/\Tables z/\YmS s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YrG s x z ev msg Saved(YTF x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YAQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\YmS s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(YheL head x z bs tx msg fence first region tab log buf Outer OrderBand EndBuf(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ylt s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\YZ pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YgYO s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z -> ((Ylt s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\YZ z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YheU head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Outer OrderBand EndBuf Lx0). }
2:{ exact(YrM s x z rec Rx(Y8z start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(Y0O start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y8m _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YrG s x z ev msg Saved(conj Low High))).
- exact(proj2(YHO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ync in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeU f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YJ q(strlit "ext_code_of")args' ->reached(before_mark Yb8(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YHd bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
split.
+exact(proj1(YgbP input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Fr Gap St Ix Here' Path Enter' Body' Key)).
+intros Ry;exact(Yheh head region tab buf input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Gap St Ix Here' Path Enter' Body' Key Outer LogBuf EndBuf Ry). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz&W&Len).
apply Join;[exact Lz|exact(YrM s x z rec Rx W)|].
exact(Yheg s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Outer KeyGap LogBuf EndBuf Lx0). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YGQ(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgSB op h x site args Op Mh Visit Here _).
destruct(wmark(YhS op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(YgS1 x ev ls Fr(proj2(proj2 I0))).
exact(YgSA op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YMB bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y8Q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgS7 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ exact(YheS head region tab x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga(proj1(proj2 Wa))Lx Enter Body Good Key Outer BandGap B128 Lx0). }
2:{ exact(YrM s x z rec Rx(YUN x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YrG s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb8(Yh f0))h YjG en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(Y6b en z val(fun y=>Live ev rec a y/\record_words s y rec/\LayoutAt y)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(YhdQ head u y bs tx msg fence first region tab log buf Outer OrderBand EndBuf _ Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yl;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(YgYt s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YheT head region tab log buf u y bs tx msg fence first Outer OrderBand EndBuf Fresh Su)].
destruct Fresh as(_&_&_&_&Hi).
exact(YrM s u y rec Ru(YUN u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YjG en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(YrM s x y rec Rx Kp)(Pass(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(YrM s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H StartBand)|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yze _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YEd s h H));split;auto|].
exact(YO5 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QcBc.
Module QcBd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcBc QcBM QcAJ QCm Qbeq Qbes QNA QbcG Qc41 Q3c Q9A Qc1a QO0 Qdl QEF QbZ1 QE5 QbZ7 Qas QzG QT QeY Qb1 Qan Qap Qbl QaG Qft QbD Q7k QaE QaV Qbo QmL QaM QQ Qba Qai Qb4 QJ QaU Qab Qaj QY QN QG Qaz Qlk Qar Qa7.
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
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yhej head region tab input ctxt s0 k sys lower h t op r ev rec kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yaj bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcA bs tx msg fence first s ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in YgA head bs tab ->128<=w2n buf ->w2n log<=w2n buf ->w2n buf<=w2n tx ->let W:=band_state head bs tx msg fence first region tab log buf in W s -> (forall pre u en mid val,evaluate(before_mark Yb8(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb8 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybn en ->YF en ev ->Yx en=Yx u ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->YFe u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->W mid) ->W t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout Outer B128 LogBuf EndBuf W StartBand Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YQO s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark Yb8(Yh f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(YhNu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
assert(Write:forall pre result,evaluate(before_mark Yb8(Yh f0),h)=(result,pre) ->YaX result ->W pre).
{ intros pre result Run Fl.
exact(proj2(proj2(Yhei s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target Outer B128 LogBuf EndBuf StartBand))). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->W pre ->Ytp pre t ev ->W t/\Ycs t).
{ intros pre((Watch&_) &_)L Tail.
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykg ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply YdI in Eq;cbn[Ykg List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[exact(YheL head pre t bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Path L)|].
exists ev,rec;auto. }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygeq h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L).
destruct(Reject t LiveP(Write t _ Early eq_refl)(Y2e t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(Ytp pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP(Write pre None Run I)Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybn en ->YZ en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(YwF input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys A)_).
pose proof(YaP _ _ _ _ A)as T.
destruct(evaluate(Ybn,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Ygf5 f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
split;[|rewrite Eq;intros;discriminate].
exact(band_state_frame head mid t bs tx msg fence first region tab log buf Back(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L(Write pre None Run I))).
Qed.
End Loss.
End QcBd.
Module QcBe.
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
Import Qbe9 QmW Qb8m QNA Qbz8 Q18 QbeJ QbeH Q9A Qbca Qc2S QO0 QbeG QbgK QbgS QbgI Qbno QbgW QbZA Qbe6 QqS QEU Qb1 QaF QbJ Qft Qzs QoL Qbo QmL QaH Qbc Qaz Qar QbWw Qbnn QbU8 QbnE QcD QCi QbnV QbnX QDs QbnY QbnZ Qbgb QDQ QbgV Qbng QbgU Qbmi QT Qil Qan Qbk QaG QQ Qac Qai QJ QaU Qab Qaj QY QN QG QD9 Qbni Qbnj Qbnl Qbnm QE5 Qbl5 Qbl6 Qas QaE Qc2Y Qc2E Qc2c QcBa QcBd QcAJ Qc41 QcBO Qc2X.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_dispatch_band anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->YgA anchor bs tab ->88<=w2n bs ->128<=w2n buf ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state anchor bs tx msg fence first region tab log buf s ->band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)Layout Good SP Outer BaseBS B128 AboveBuf EndBuf StartBand.
destruct(YgxY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YheO s t anchor region tab op bs tx log buf msg fence first Ms Outer(proj2 Order)EndBuf ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Ylc bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(Yhej s bs pl rows n bo arr tx log buf address msg fence first lo anchor region tab input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout Init Seed Target Outer B128 ltac:(lia)EndBuf StartBand _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Held.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact E).
assert(Flow:YaX(@None(result 64)))by exact Logic.I.
pose proof(YQO s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YFi s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgdW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Ygiw s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(YgdT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YgdR s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(YgYv s bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgSR s bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&MarkPre) &Msg&High) &_).
pose proof(Ygcw s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo N X Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(reached_trans _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ AtEn))as Clock.
assert(Aen:YZ en).
{ refine(YwF input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(YeG pre en ev rec Same Stack)as St.
pose proof(YVY _ _ _ _ Up(YRT _ _ _(proj1(proj1(proj2 X)))))as Log.
assert(PreChain:YaC pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Ygd7 s pre ev rec tail root stack Chain N Up))). }
pose proof LayoutPre as(ws&item&labels&Work&PW&Placed&Loc&Prefix&Gap0&Regions).
destruct(Y8J pre bs pl rows n bo arr tx log buf address msg fence first lo labels Regions(proj1 IxPre)OrderPre MarkPre)as(Tables&Journal).
pose proof(Y3D s h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YBm en).
{ refine(Y3o _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(Y0B h pre u ev(Yax op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(Ygis pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YTe h pre u en ev(Yax op)target bs tx msg fence first Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.
pose proof(YgyR pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(proj1 Prefix)as PreCache.
destruct(Yk9 pre ws bs item PreCache Placed)as(Bottom&Ceiling).
pose proof(Ypm pre en ws item PreCache Same De Be)as(hp1&_&_&_&BaseWs&Name&_).
assert(BaseLow:sourceBase<=w2n bs)by lia.
refine(Yhef pre bs pl rows n bo arr tx log s buf address lo kb msg fence first anchor region tab sys input ctxt s0 k lower en mid rec D U P Root AtEn Before After SP Layout _ Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt Good(ex_intro _ ev E)Outer BaseBS AboveBuf EndBuf KeyGap Held).
destruct(YhPG s bs pl rows n bo arr tx log buf address msg fence first lo(fun _ _=>False)input ctxt s0 k sys lower h pre op None ev rec kb D Root Hit U P Time Floor Order KeyGap Op H Exec Flow Before After Buf Arena Fr Sep(proj1 X)Layout Init Safe Seed Target)as(((_& ((Data1&_) &_)) &_) &_&_).
intros ws0 item0 L0 _ _ Rows0 Cache;exact(conj(proj1 Data1 L0 Rows0)(proj2 Data1 ws0 item0 kb Cache)).
Qed.
End QcBe.
Module QcBf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qblb Qb8m QbWx Qbis QbWw QbcG Qzk QbSK QmB QbiZ Qbif QbgI Qbiy QbjC Qbj0 Qbj9 Qbj4 QbcC Qbj2 QE5 QbWs QbmU QcE Qas QT Qgp Qan FrameIterationWork QaE QoL Qfp QQ Qbc Qai QJ Qab QY QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QaI QcBK QcAJ Qc41 QcAZ.
Import ListNotations.
Import Qbe9 Qbdv Qb8m Qc2E QbdW Q18 QbZJ QbnG Qc2H QbgI QSf Qbf2 QE5 Qbe6 Qc2I QbnQ Qas QT Qan QaE QoL QQ QaH Qbc Qai QJ Qab QY QN QG Qaz Qc2Q QcBV QbU8.
Import alignment.
Import QcBe QbWx QbWw.
Theorem Yhek input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Ysm msg tx x ->w2n YG<=w2n pl ->YvN start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yge x bs pl rows n bo arr tx log buf address msg fence first lo ->88<=w2n bs ->Yfn bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->128<=w2n buf ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YhdE[241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YhdE[244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding Good BaseBS Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|[E|Bad]];[apply Ne;auto|apply Ne;auto|exact(Other Bad)]. }
assert(Eq:Yj en=Yj x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(Yas _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(paid_dispatch_band head region tab(w2n op)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Sys Path(reached_trans _ _ _ _ _ _ At Site)Time _ Floor KeyGap Kind Fetch Call After Before(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live) (Y8f msg tx x en eq_refl Orders) (Yox bs tx msg fence first x en Eq Read) (Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)SP Seed BaseBS Low LogBuf EndBuf Ia).
- destruct Funding as(cut&pre&A&B&C&L&E&Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
Qed.
End QcBf.
Module QcBg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QCm QBv QfZ QEb Q9A Qbca QO0 QbgL QbgK Qdl QbZ2 QSf QE5 Qas QZ QT QU Qli Qan Qap Qah QaE Qf8 Q6b QQ Qba QYW Qac Qai Qaq QJ QaU QbR Qab QY QN QG Qak QcAJ Qc41 QcBM Qaz QcAO QcAN QcAK QcAH.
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
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem create_account_band head region tab ws input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yj h=Yj s ->Ylc bs pl rows n bo arr tx log buf msg fence first s ->YcA bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->forall site args x p ls rt val z,YJ site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yl x ev 112=Yl s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya1 start ws ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear site args x p ls rt val z Here At LiveX Keep Enter Run Low End Work Outer KeyGap LogBuf EndBuf Prior.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Ycp bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YgiH h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yl;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(Y3D s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 YjM _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Prior)as(Rg&Old).
pose proof(YyX _ _ _ _ _ _ Outer Old)as Seed.
enough(Held:band_state en bs tx msg fence first region tab log buf z)by exact(conj(proj1 Held)(YJE _ _ _ _ _ _ _ Old(proj2 Held))).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yet en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygo en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Yhcs input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+assert(Held:Yci en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YhE x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YlJ en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Yhcv input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
Qed.
End Loss.
End QcBg.
Module QcBh.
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
Import QCm Qbdb QTg QbX9 Q9A QO0 QbdI QbdE QEF QSf QE5 Qas Qwr Qan Qap QbD QaE QQ QN Qar Qad Qbcu QcAJ Qc41 QcBM Qaz Qaa.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x/\record_words s x rec).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs) (Before:w2n bs+80<=w2n log)(After:w2n log+YP<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Local Abbreviation Has:=(fun x=>band_state head bs tx msg fence first region tab log buf x).
Theorem Yhel h early second:YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->mapped h ->YgbU s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->Y3T(creation_cut early second)h(fun x=> ((Ylt s x bs tx msg fence first ev rec watch/\ Has x/\YwM s bs pl rows n bo arr tx log buf address msg fence first lo ev x/\ Ylc bs pl rows n bo arr tx log buf msg fence first x/\YmS s x ev msg) /\ Yad x ev/\YZ x) /\record_words s x rec).
Proof.
intros Seed KeyGap EndBuf M Steps;apply(Ygai _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit(((W&Lx&Rest) &Bg) &Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yac hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(YgaX early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Ydo x hp q H Q)as ->;exact Bound. }
destruct(YgbT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout x z hp _ Out I)as(((Wz&RestZ) &BgZ) &Rz).
refine(conj(conj(conj Wz(conj _ RestZ))BgZ)Rz).
pose proof(proj1(YgZo s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout x z hp _ Out(proj1 I)))as Res.
destruct Lx as(R&Old);split;[exact(Res _ R)|].
destruct R as(hp0&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(Ydo x hp hp0 H Ptr)as Eq;subst hp0.
pose proof Seed as(_&_&G1&G2).
intros q Iq.
assert(Range:w2n bs<=w2n q/\w2n q+8<=w2n tx).
{ destruct Iq as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Out q ltac:(lia)ltac:(lia));exact(Old q Iq).
Qed.
End Prefix.
End QcBh.
Module QcBi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbdc QCm Qbdi Qbnq Qbdh QBv QbxH Qbek Qbdb QbX9 Q9A QO0 QbdE QbgL Qdl QEF QWb QbnH QHf QbZ2 QbZ3 QSf QL7 Qbwv QE5 QbWs QEU Qas QZ QT Qag Qli Qaw QdX Qb1 Qan QaF Qap QbD Qah QaE Qfp QbFL QcB Q6b Qbo Qql QdJ QmL QQ Qba Qf2 Qac Qai Qaq QJ Qab Qaj QY QmQ QN QG Qar Qc2e Qc2f Qc2G Qc2J QcAJ Qc41 QcBM Qaz QcBg QcBh QcBS.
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
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Yhem head region tab input ctxt s0 k sys d lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yj h=Yj s ->evaluate(QbdE.creation_cut early second,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ye0 ev rec watch ->Yfq ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcA bs tx msg fence first s ev ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->Live ev rec watch pre/\record_words s pre rec/\ band_state head bs tx msg fence first region tab log buf pre.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target Outer KeyGap LogBuf EndBuf Prior.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(reached_trans _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
assert(Out:YgbU s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(YgbY s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second Mh _ Floor Ygbx Ygbz).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yaf _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yaf _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb5;rewrite A,B;exact Scratch.
}
pose proof(Yhel s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout head region tab h early second Outer KeyGap EndBuf Mh Out)as Pair.
set(LayoutAt:=fun x=>band_state head bs tx msg fence first region tab log buf x).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x/\Tables x/\YmS s x ev msg) ->(Links ev z/\Tables z/\YmS s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YrG s x z ev msg Saved(YTF x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YAQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\YmS s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(YheL head x z bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ylt s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\YZ pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YgaY s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h early second Mh _ Pair h r pre(reached_root _ _)_ Run Flow).
2:{
split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H Prior)|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yze _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YEd s h H));split;auto|].
exact(YO5 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z -> ((Ylt s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\YZ z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x/\YJ q f args).
{ destruct early;[exact(Yg4 YOB _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeU(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(Ygeg s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YgiI s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body)as(Lz&W&_).
apply Join;[exact Lz|exact(YrM s x z rec Rx W)|].
pose proof Layout as(ws&item&items&Work&PW&Placed&Loc&Cx&_).
destruct(Yk9 s ws bs item(proj1 Cx)Placed)as(Low&End).
exact(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab ws input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body Low End Work Outer KeyGap LogBuf EndBuf Lx0). }
subst f.
{ destruct(Yg4 YjM _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YheU head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Outer(proj2 Order)EndBuf Lx0). }
2:{ exact(YrM s x z rec Rx(Y8z start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(Y0O start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y8m _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YrG s x z ev msg Saved(conj Low High))).
- exact(proj2(YHO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
Qed.
End Loss.
End QcBi.
Module QcBj.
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
Import QCi QfZ QGK Qbl5 Qbl6 Qzv Qbnm Qbnj QDs Qbni Qdl QbZ QE5 Qas QZ QT QcS Qca QcK Qil Qan Qaa QaG Qah QaE QbP QQ QbF Qac Qai Qy5 Qaf QJ Qab QY QN Qc5 QG QcBX QcBZ QbWw Qc41 QcAI QaR QcAK QcAH Qk1 QdX Qap Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YoI origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma creation_child_band region tab sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->YeK(w2n cr)(globals entry) ->Yhy entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yl entry cm 16=panSem.Word sender ->Yl entry cm 32=panSem.Word recipient ->Ycp bs tx msg fence first entry sender ->Yci entry bs tx msg fence first recipient ->Yge origin bs pl rows n bo arr tx log buf address msg fence first lo -> (exists e,YF origin e) ->YgA pre bs tab ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->w2n(YE bs)+64<=w2n log ->Y7 pre bs tx msg fence first(band_owns region bs buf) ->YpH pre entry bs tab log buf ->YpH pre final bs tab log buf.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Logs Current SeedPre BaseBS AboveBuf EndBuf KeyGap Rt0 OpenKeep.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
pose proof SeedPre as(_&_&Bt0&Tk).
pose proof(proj1(proj1 Init))as(h0&_&_&_&_&_&Lim0&_&TF&FM&Top&FH&_).
change(w2n h0<=scratchStart)in Lim0.
intros a0 Inside.
assert(Span:w2n bs<=w2n a0/\w2n a0+8<=w2n tx).
{ destruct Inside as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
assert(Away:Yfq child cr a0).
{ pose proof(proj2 Fr)as(Roof&_).
change scratchEnd with 2965299200 in Roof.
split;[intros i I|];intro Eq;subst a0.
- cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;rewrite Yq in Span by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq in Span by(change(dimword 64)with 18446744073709551616;lia);lia. }
transitivity(memory entry a0).
2:exact(OpenKeep a0 Inside).
refine(proj2(Y4x entry final child cr a0 out Mi Empty Ev Cur Fr Gap Away _ Run)).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YR5 pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yj p)child);now rewrite E).
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yca entry p _ _ _ _ _ _(Ya0 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yghk input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
assert(Old:YpH pre p bs tab log buf).
{ intros q I;rewrite(f_equal memory E:memory p=memory entry);exact(OpenKeep q I). }
pose proof(transfer_switch_band tab region origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main Pro)Layout Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A) (or_intror Key)Logs Current(YyX _ _ _ _ _ _ SeedPre Old)BaseBS AboveBuf EndBuf(proj1(proj2 Seed)_ Rt0))as KeepLayout.
transitivity(memory pre a0);[|symmetry;exact(Old a0 Inside)].
refine(proj2(Yhee pre bs pl rows n bo arr tx log buf msg fence first a0 Span input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed(Old a0 Inside))Body Flow Cut _(Yheb pre bs pl rows n bo arr tx log buf msg fence first a0 Span Low input ctxt s0 k p child D Visit Act Fr))).
- change(Yhy(Yj p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qca.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(YfuO input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:{ rewrite(KeepLayout site s args b ls rt Reach Here Enter outcome t Call Good a0 Inside);exact(Old a0 Inside). }
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End QcBj.
Module QcBk.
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
Import QCi Qbnz Qbo0 QGk QbzG Qbg3 QGl Qbg2 Qbl6 QbWw Qxd Qbgn QbZ Qbnh Qag Qb4 Qab Qae Qar QfZ QbgD Qbyy Qbo1 QbzF Qbfu QbmJ Qbl5 Qzv Q18 Qdl QE5 QbWs Qas QZ Qhw QT QU Qb1 Qan QaF Qaa QbQ Qap Qbk QbJ QaE QQ Qbu Qai QzN QJ QaU QY Qc5 QG Qaz Qbb Qc2l QH8 QcBj QcAJ QcAK Qc41 QcAH Qc2m.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yhen(head:S) (region:word 64->N->Prop) (tab:word 64) (start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached Yz s YeQ z/\evaluate(YeQ,z)=(Some(panSem.Return v),last) /\ mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ Yiz z(strlit "csnap"::YfL) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yl z m 16=panSem.Word sender/\Yl z m 32=panSem.Word ca/\ Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ycp bs tx msg fence first z sender/\Yci z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ scratchStart<=w2n rec/\YaE a ev rec/\YaE z ev rec/\ Yqc a ev rec/\Yl a ev 216=panSem.Word(n2w 0) /\ (exists tail root stack,YaC a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\ storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YoI s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->band_state head bs tx msg fence first region tab log buf z ->band_state head bs tx msg fence first region tab log buf last.
Theorem Yheo head region tab input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycs s ->YgA head bs tab ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->w2n(YE bs)+64<=w2n log ->Yhen head region tab boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good Placed Outer BaseBS AboveBuf EndBuf KeyGap.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
unfold Yhen.
pose proof(YhPf input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb D U P Sys Dispatch Clock Floor Front Before After Layout Good Placed)as Rel.
intros a z last ev rec ca sender sp m v Data(X&Old).
split;[exact(proj1(proj2(Rel a z last ev rec ca sender sp m v Data)_ X))|].
destruct Placed as(parent&pr&_&_&_&E0&_).
destruct Data as(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Yghf Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YWY input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YVu op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YO4 bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YVt op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbH _ _ _ _ At)(eq_sym(YbH _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:You z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya0 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yl;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycp bs tx msg fence first entry sender).
{ exact(YgB z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key Yr3 ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)YVv key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&BT0x&TF0&FM0&Top0&FH0&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:YoI s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(YgyN s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al(conj(N.le_refl _)Lim) (eq_trans(YbH _ _ _ _ At)(eq_sym(YbH _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
assert(Mem:YpH z entry bs tab log buf).
{ pose proof Outer as(_&_&BT0&TK).
intros q I;apply Lower.
destruct I as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log s buf address lo kb msg fence first region tab sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke Good(ex_intro _ parent E0) (YyX _ _ _ _ _ _ Outer Old)BaseBS AboveBuf EndBuf KeyGap X Mem)as Final.
intros q I;rewrite(f_equal fst End:memory last=memory final), (Final q I);exact(Old q I).
Qed.
End QcBk.
Module QcBl.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeO QaB QfZ QZ QT QU QQ Qab Qc5 Qat QaT Qae QbE Qa0 QaA QcAc.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yep 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem Yhep {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr ->Yci s bs tx msg fence first addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->88<=w2n bs ->forall a,w2n bs<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaG created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Yqg in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybv s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yn s hp)in Ptr.
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yo stored=Yo row)by(pose proof(proj2 Slot)as Stored;change(Yl s tx 56=Word(Yo stored))in Stored;change(Yl s tx 56=Word(Yo row))in Cell;congruence).
rewrite Val in Slot.
destruct(Ymj s mid 56 "addr" tx(Yo row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
intros Base.
pose proof(proj1(proj2(proj2 Ready))created_row _ Member Cell)as Bound.
refine(YhdK s mid hp row addr bs tx Map Ptr Hi Live Base ltac:(lia)ltac:(lia)ltac:(lia)_).
right;exists en,fin,value;exact(conj Entry(conj Exit(conj T(conj K(conj V Body))))).
Qed.
End QcBl.
