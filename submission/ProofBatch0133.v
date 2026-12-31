From Candidate Require Import ProofBatch0132 ProofBatch0054 ProofBatch0104 ProofBatch0103 ProofBatch0067 ProofBatch0069 ProofBatch0080 ProofBatch0079 ProofBatch0057 ProofBatch0040 ProofBatch0047 ProofBatch0011 ProofBatch0114 ProofBatch0105 ProofBatch0093 ProofBatch0077 ProofBatch0068 ProofBatch0072 ProofBatch0076 ProofBatch0006 ProofBatch0000 ProofBatch0023 ProofBatch0002 ProofBatch0071 ProofBatch0058 ProofBatch0085 ProofBatch0024 ProofBatch0007 ProofBatch0074 ProofBatch0059 ProofBatch0046 ProofBatch0090 ProofBatch0051 ProofBatch0018 ProofBatch0070 ProofBatch0055 ProofBatch0115 ProofBatch0078 ProofBatch0075 ProofBatch0034 ProofBatch0039 ProofBatch0001 ProofBatch0056 ProofBatch0049 ProofBatch0065 ProofBatch0013 ProofBatch0003 ProofBatch0025 ProofBatch0052 ProofBatch0083 ProofBatch0036 ProofBatch0021 ProofBatch0029 ProofBatch0012 ProofBatch0112 ProofBatch0126 ProofBatch0062 ProofBatch0129 ProofBatch0020 ProofBatch0073 ProofBatch0063 ProofBatch0120 ProofBatch0128 ProofBatch0125 ProofBatch0043 ProofBatch0113 ProofBatch0044 ProofBatch0089 ProofBatch0111 ProofBatch0095 ProofBatch0014 ProofBatch0042 ProofBatch0022 ProofBatch0004 ProofBatch0131 ProofBatch0035 ProofBatch0081 ProofBatch0066 ProofBatch0084 ProofBatch0121 ProofBatch0127 ProofBatch0082 ProofBatch0092 ProofBatch0123 ProofBatch0122 ProofBatch0100 ProofBatch0124 ProofBatch0094 ProofBatch0053 ProofBatch0091 ProofBatch0009 ProofBatch0019 ProofBatch0041 ProofBatch0045 ProofBatch0026 ProofBatch0010 ProofBatch0038 ProofBatch0032 ProofBatch0064 ProofBatch0031 ProofBatch0028 ProofBatch0088 ProofBatch0118 ProofBatch0086 ProofBatch0106 ProofBatch0108 ProofBatch0096 ProofBatch0097 ProofBatch0130 ProofBatch0098 ProofBatch0087 ProofBatch0102 ProofBatch0099 ProofBatch0060 ProofBatch0109 ProofBatch0119 ProofBatch0116 ProofBatch0117 ProofBatch0037 ProofBatch0061 ProofBatch0005.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation SubmissionModel NatE Challenge Observations.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.list.src.list Require extra.
From InitE Require Parameters.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
Module Qcf2.
Import Qcf1 Qcem.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QyE Qat QbS QzB Qar Qau Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import Qc8s QeY Qtr.
Import Qcv Qcy.
  Lemma Yilc {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item st:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YkK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yila cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item -> (forall p k,YdI cut item p k ->forall q l,Ydd sources q l ->YU q l p k) ->Y2j cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Proof.
intros owns(Reg&_) (Name&_&Ready&_&Apart&_&Rt&hp&parts&records&zones&old&fresh&index&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect&Ix) &IX)Peer.
split.
- intros p k High;split.
+intros q l[S|(h&r&Ptr&N0&Rd&Seg)];[exact(Peer p k High q l S)|].
rewrite Name in N0;injection N0 as Eq.
assert(r=st)by(exact(Ya8 s h h r st(YaQ s h r Rd) (YaQ s h st(Ready h Ptr))(eq_sym Eq))).
subst r;exact(Apart q l p k Seg(proj1 High)).
+intros h r Ptr N0 Rd q l S.
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ix r N0 Rd p k q l(or_intror High)S);[now right|now left].
- split.
+exact(Yet s bs tx msg fence first _ _ Rt(fun _ _ A=>or_intror(or_intror A))).
+apply(YhYp s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _ Reg).
split;[exact(proj1 Reg)|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact IX].
intros p k High;exact(Protect p k(or_intror High)).
Qed.
End Qcf2.
Module Qcf3.
Import Qlr Qcf1 QbpC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QbpB Qbp8 Qbk Qbp7 QYd Qat QZ QT Qag QU QbS Qaa QI0 QQ QbC Qar Qau QqV QayE QaT Qae Qa7.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem Yild {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(pieces:word 64->N->Prop): (forall p k,Yh0b cut st item p k ->pieces p k) ->mapped s ->YilZ cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->YilZ cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces.
Proof.
intros Incl M(Named&Size&Live&Loc&Gap&Order&Both)Early Late Gl Dom Byte Words.
set(base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=Yau pieces).
assert(Buf:both buf 64).
{ left;left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
destruct(Yh0Y s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both pieces avoid M Both Early Late Buf Gl Dom Byte Words)as(Rt&Rest).
refine(conj _(conj Size(conj _(conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- now rewrite Gl.
- intros h H;unfold Yn in H;rewrite Gl in H.
destruct(Live h H)as(Base&W&Wide&R);refine(conj Base(conj W(conj Wide _))).
refine(Yf3 s t h h _ _ _(table_lanes st)_ R(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J[L U];apply Words;destruct(Order b len(Incl b len(or_introl J)))as(_&_&_&Of);unfold YU in Of;lia.
Qed.
Lemma Yile {F}(s t:state 64 F)(bs cut buf:word 64)item:w2n bs<=w2n buf ->(forall b len,YV item b len ->w2n cut+176<=w2n b ->YU buf 64 b len) ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->scan_words s t bs cut item.
Proof.
intros A B G D E Keep;refine(conj D(conj E(conj _(conj _ _)))).
- intros;apply Keep;lia.
- intros b len a Seg L C;specialize(B b len Seg L);apply Keep;unfold YA in C;unfold YU in B;lia.
- intros h top P Q;unfold Yn in*;rewrite G,P in Q;now injection Q as<-.
Qed.
Theorem Yilf {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item tab aw key ret(pieces:word 64->N->Prop): (forall p k,Yh0b cut st item p k ->pieces p k) ->mapped s ->YilZ cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces ->Yj s bs 72=Word tab ->Yj s tx 32=Word aw ->Yiz s aw key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YilZ cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces/\ scan_words s t bs cut item/\Ycd pieces s t.
Proof.
intros Incl M(Named&Size&Live&Loc&Gap&Order&Both)D S I Tk K V Run.
set(base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=Yau pieces).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
assert(Q:YemG s tx YaJ both key).
{ right;exists(Build_record_table 32 20 24 8),aw;split;[right;right;right;left;reflexivity|auto]. }
destruct(Yh0X s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaJ tab key(n2w 1)ret both pieces avoid(fun _ _ X=>or_introl X)M Both Member D Q Tk K V Run)as((Rt&Rest) &Keep).
split.
2:{ split;[|intros p k a J C;exact(Keep p k a(or_intror J)C)].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(conj Dom(conj Byte(conj _(conj _ _)))).
- intros a L U;apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;left;do 5 right;auto.
+unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
- intros b len a J H;exact(Keep b len a(or_intror(Incl b len(or_intror(conj J H))))).
- intros h top P Qtop;pose proof(proj1 Both)as(h0&_&_&_&Ptr&A&Lim&_).
assert(h0=h)by(unfold Yn in P,Ptr;rewrite P in Ptr;now injection Ptr);subst h0.
destruct(YpM s t h ret M P A Lim Run)as(_&u&Pu&_&Grow&_).
unfold Yn in Qtop,Pu;rewrite Qtop in Pu;now injection Pu as<-. }
refine(conj _(conj Size(conj _(conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- rewrite(Yap _ _(proj1 storage_index_global_closed)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- intros top Pt;pose proof(proj1 Both)as(h&_&_&_&Ptr&A&Lim&_).
destruct(YpM s t h ret M Ptr A Lim Run)as(_&h0&P&_&Grow&Cap).
assert(h0=top)by(unfold Yn in P,Pt;rewrite Pt in P;now injection P);subst h0.
destruct(Live h Ptr)as(Base&W&Wide&R);refine(conj Base(conj W(conj Wide _))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yf3 s t h top _ _ _(table_lanes st)_ R Grow W eq_refl Dom Byte _).
intros b len a J WordAt;exact(Keep b len a(or_intror(Incl b len(or_introl J)))WordAt).
Qed.
End Qcf3.
Module Qcf4.
Import Qlr QbpB Qcf1 Qcf3 Qae.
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
Import QaC Qbp4 Qat QT QU QbS QboW QQ Q6B QJ Qab Qar SiteTracker.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.
Import Qbp5 Qbp6 Q8E Qew QbC Qaa ProtectedGlobal.
Import Qqa QbA Qbk QZ Qau QbpC QbpB QbpD QjQ QaQ.
Theorem Yilg {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item(pieces:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reserve:=fun u=>YilZ cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces in let Cache:=fun u=>Reserve u/\scan_words s u bs cut item/\Ycd pieces s u in(forall p k,Yh0b cut st item p k ->pieces p k) ->mapped s ->Ya s(strlit "addr")addr ->FLOOKUP(globals s)Ybt=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YnD s tx addr ->Reserve s ->reached index_body s Ycs y ->Cache y.
Proof.
intros owns Reserve Cache Incl M Key KB Before After Ix R0 At.
assert(Ptr:forall u,Reserve u ->exists h,Yn u h).
{ intros u(_&_&_&_&_&_&_&h&_&_&_&_&_&_&H&_);eauto. }
assert(High:forall b len,YV item b len ->w2n cut+176<=w2n b ->YU buf 64 b len).
{ destruct R0 as(_&_&_&_&_&Order&_).
intros b len S L;exact(proj2(proj2(proj2(Order b len(Incl b len(or_intror(conj S L))))))). }
assert(C:Cache s).
{ split;[exact R0|split;[|intros p k a J C0;reflexivity];exact(Yile s s bs cut buf item ltac:(lia)High eq_refl eq_refl eq_refl(fun _ _=>eq_refl))]. }
assert(Scratch:forall a b,mapped a ->Cache a ->globals b=globals a ->memaddrs b=memaddrs a ->be b=be a -> (forall z,w2n z+8<=w2n buf \/w2n buf+64<=w2n z ->memory b z=memory a z) ->Cache b).
{ intros a b Ma(Ra&Wa&Ka)G D B W;split.
- exact(Yild cut a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces Incl Ma Ra Before After G D B W).
- split.
2:{ intros p k z J C0;rewrite<- (Ka p k z J C0);apply W.
destruct Ra as(_&_&_&_&_&Order&_).
destruct(Order p k J)as(_&_&_&Apart).
unfold YU in Apart;unfold YA in C0;lia. }
exact(scan_words_trans s a b bs cut item(Ptr a Ra)Wa(Yile a b bs cut buf item ltac:(lia)High G D B W)). }
assert(Frame:forall a b,mapped a ->Yl b=Yl a ->Cache a ->Cache b).
{ intros a b Ma E Ca;exact(Scratch a b Ma Ca(f_equal(@globals 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E) (fun z _=>f_equal(fun st=>memory st z)E)). }
destruct(Yh0U s y addr(proj1 M)Key At)as(x&en&fin&rv&L&Entry&Addr&Run&Exit).
assert(Base:forall u,Cache u ->YZ u bs tx msg fence first owns).
{ intros u((_&_&_&_&_&_&R&_) &_).
exact(YdZ u bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)R). }
pose(P:=fun u=>mapped u/\YnD u tx addr/\Cache u).
assert(Px:P x).
{ refine(Yh0W s x buf P M KB _ _(conj M(conj Ix C))L).
- intros a b E(Ma&Ia&Ca).
refine(conj _(conj(YgzP a b tx addr E Ia)(Frame a b Ma E Ca))).
change(mapped(Yl b));rewrite E;exact Ma.
- intros p a b Piece Ma K Ev(_&Ia&Ca).
destruct(YMe a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(YgzQ a b bs tx msg fence first owns buf addr(Base a Ca)Buf After Ia D Words)as Ib.
refine(conj Loc(conj(YI _ _ _ _ Ev Ma)(conj Ib(Scratch a b Ma Ca _ D B Words)))).
apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YvL k 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct Px as(Mx&I&Cached).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mx).
pose proof(Frame x en Mx Entry Cached)as Ce.
apply(Frame fin y(YI _ _ _ _ Run Me)Exit).
pose proof(Base en Ce)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo en bs _ _ YaJ Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YpK en fin bs(Yq q)rv(proj1 Me)Bs Slot Run)as(u&z&ret&key&Eu&Ez&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Eu;exact Me).
apply(Frame z fin(YI _ _ _ _ Body Mu)Ez).
destruct(YgzP x u tx addr(eq_trans Eu Entry)I)as(aw&Cell&Index).
assert(D:Yj u bs 72=Word(Yq q))by(change(Yj(Yl u)bs 72=Word(Yq q));rewrite Eu;exact(proj2 Slot)).
destruct(Frame en u Me Eu Ce)as(Ru&Wu&Ku).
destruct(Yilf cut u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Yq q)aw addr ret pieces Incl Mu Ru D Cell Index T K V Body)as(Rz&Wz&Kz).
refine(conj Rz(conj(scan_words_trans s u z bs cut item(Ptr u Ru)Wu Wz)_)).
intros p k a J C0;exact(eq_trans(Kz p k a J C0)(Ku p k a J C0)).
Qed.
Theorem Yilh {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reserve:=fun u=>Yila cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item in let Cache:=fun u=>Reserve u/\scan_words s u bs cut item in mapped s ->Ya s(strlit "addr")addr ->FLOOKUP(globals s)Ybt=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YnD s tx addr ->Reserve s ->reached index_body s Ycs y ->Cache y.
Proof.
intros owns Reserve Cache M Key KB Before After Ix R0 At.
destruct(Yilg cut s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item _(fun _ _ J=>J)M Key KB Before After Ix R0 At)as(R&W&_).
exact(conj R W).
Qed.
End Qcf4.
Module Qcf5.
Import Qlr Qcf4 Qcf1 Qcf3.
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
Import QaC Qbp4 Qat QT QU QbS QboW QQ Q6B QJ Qab Qar SiteTracker.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.
Import Qbp5 Qbp6 Q8E Qew ProtectedGlobal.
Import Qau QbpC QbpB QbpD Qzv.
Theorem Yili {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item(pieces:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reserve:=fun u=>YilZ cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces in let Cache:=fun u=>Reserve u/\scan_words s u bs cut item/\Ycd pieces s u in(forall p k,Yh0b cut st item p k ->pieces p k) ->mapped s ->Ya s(strlit "addr")addr ->FLOOKUP(globals s)Ybt=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YnD s tx addr ->Reserve s ->reached index_body s(YhT true)y ->Cache y \/exists before last v,reached index_body s Ycs before/\Cache before/\ evaluate(Ycs,before)=(Some(panSem.Return v),last) /\Yl y=Yl last.
Proof.
intros owns Reserve Cache Incl M Key KB Before After Ix R0 At.
destruct(Yh0l s y addr(proj1 M)Key At)as(x&L&Cases).
destruct Cases as[E|(en&fin&before&last&rv&v&Entry&Addr&Run&Exit&At0&Ev&E)].
2:{ right;exists before,last,v;refine(conj At0(conj _(conj Ev E))).
exact(Yilg cut s before bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item pieces Incl M Key KB Before After Ix R0 At0). }
left.
pose(P:=fun u:state 64 F=>globals u=globals s/\memaddrs u=memaddrs s/\be u=be s/\ forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory u a=memory s a).
assert(Py:P y).
{ change(P(Yl y));rewrite E;change(P x).
refine(Yh0W s x buf P M KB _ _ _ L).
- intros a b Frame Pa;change(P(Yl b));rewrite Frame;exact Pa.
- intros p a b Piece Ma K Ev(G&D&B&W).
destruct(YMe a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
refine(conj Loc(conj _(conj(eq_trans Dom D)(conj(eq_trans Byte B)_)))).
+rewrite<- G;apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YvL k 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity.
+intros z J;exact(eq_trans(Words z J)(W z J)).
- unfold P;repeat split;intros;reflexivity. }
destruct Py as(G&D&B&W).
split;[exact(Yild cut s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces Incl M R0 Before After G D B W)|].
destruct R0 as(_&_&_&_&_&Order&_).
split.
- refine(Yile s y bs cut buf item ltac:(lia)_ G D B W).
intros p k S L0;exact(proj2(proj2(proj2(Order p k(Incl p k(or_intror(conj S L0))))))).
- intros p k z J C;apply W;destruct(Order p k J)as(_&_&_&Apart).
unfold YU in Apart;unfold YA in C;lia.
Qed.
Theorem Yilj {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reserve:=fun u=>Yila cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item in let Cache:=fun u=>Reserve u/\scan_words s u bs cut item in mapped s ->Ya s(strlit "addr")addr ->FLOOKUP(globals s)Ybt=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YnD s tx addr ->Reserve s ->reached index_body s(YhT true)y ->Cache y \/exists before last v,reached index_body s Ycs before/\Cache before/\ evaluate(Ycs,before)=(Some(panSem.Return v),last) /\Yl y=Yl last.
Proof.
intros owns Reserve Cache M Key KB Before After Ix R0 At.
destruct(Yili cut s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item _(fun _ _ J=>J)M Key KB Before After Ix R0 At)as[(R&W&_)|(u&z&v&A& (R&W&_) &Run&E)].
- left;exact(conj R W).
- right;exists u,z,v;exact(conj A(conj(conj R W)(conj Run E))).
Qed.
End Qcf5.
Module Qcf6.
Import Qcf1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qboz QbW Qat Qeo Qeh QbS Qcv Qk3 QjQ QpU Qbi Qar Qau Qlr QayG Qae Qcy.
Open Scope N_scope.
Import alignment.
Import QbpB Qc9p QMw.
Theorem Yilk {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Y:word 64->N->Prop): (forall p k,Yh0b cut st item p k ->Y p k) ->88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s h ->YilZ cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Y6m s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun X=>YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun p k=>owns p k \/Y p k)(YhbV s dir X Y) /\YBc s h buf X/\Yau X item/\Yau(YV st)item).
Proof.
intros Subset L PL B O A K F0 H(Named&Size&Live&Loc&Gap&Order&Runtime&hp&parts&records&zones&old&fresh&index&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Shield&Clear) &Last).
assert(hp=h)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
intros owns.
pose proof(YdZ s bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)Runtime)as Base.
split;[exact Base|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R.
pose proof Runtime as(top&os&fs&ws&P&_&_&Bt&Tf&Fm&_&_&_&_&Block&Tx&Warm&Gr&_).
assert(top=h)by(unfold Yn in P,H;rewrite H in P;now injection P);subst top.
set(X:=Yh0D s h bs tx msg pl bo owns dir parts records zones ix).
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
pose proof(YCL s h dir parts records zones p k Cat Cov Rec Lists b len D);unfold YU in*;lia.
- pose proof(Clear ix N R p k b len J I);unfold YU in*;lia.
- assert(oo=os)by(apply(YhR s h h bs _ _ _ B0 Block);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(YhR s h h tx _ _ _ T0 Tx);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws)by(apply(YhR s h h msg _ _ _ W0 Warm);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(proj2(proj1 Gr q InQ)p k b len(or_intror J)S);unfold YU in*;lia. }
split;[|split;[|exact Gap]].
- exists st;refine(conj Named(conj Size(conj(Live h H)_))).
intros b len p k[C|(-> & ->)]Seg;[exact(Disjoint b len p k C(Subset p k(or_introl Seg)))|exact(proj2(proj2(proj2(Order p k(Subset p k(or_introl Seg)))))) ].
- intros b len p k C Seg;destruct(Loc p k Seg)as[(StartP&EndP)|High].
+assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
assert(index=ix)by(apply(Ya8 s h h index ix(YaQ s h index Ready)(YaQ s h ix R));rewrite N in Name;now injection Name).
subst ix.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YU;lia.
*pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(Yvq s h dir parts records zones floor Cat Floor b len D);right;lia.
*pose proof(YQK s h index R b len I);right;lia.
*pose proof(proj2(proj1 Gr0 q InQ)_ _ b len Q S)as Away.
destruct(proj1(proj1 Gr0 q InQ))as(Bq&_&Wq&Rq).
pose proof(YcF s h _ _ _ _ Rq Bq Wq b len S).
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Away;lia.
+exact(Disjoint b len p k C(Subset p k(or_intror(conj Seg High)))).
Qed.
Theorem Yill {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s h ->Yila cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Yh0b cut st item in Y6m s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun X=>YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun p k=>owns p k \/Y p k)(YhbV s dir X Y) /\YBc s h buf X/\Yau X item/\Yau(YV st)item).
Proof.
exact(Yilk cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Yh0b cut st item)(fun _ _ J=>J)).
Qed.
Lemma Yilm {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Y:word 64->N->Prop): (forall p k,Yh0b cut st item p k ->Y p k) ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in 88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s h ->YilZ cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y ->exists X,YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun p k=>owns p k \/Y p k)(YhbV s dir X Y) /\ YBc s h buf X/\Yau X item/\ (forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\w2n pl<=w2n b/\YU b len buf 64) /\ YjX s bs tx msg owns X/\ (forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s h ix ->forall b n,YV ix b n ->X b n).
Proof.
intros Subset owns L PL B O A K F0 H R.
destruct(Yh0H s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K F0 H(Yilk cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y Subset L PL B O A K F0 H R))as(X& (Reg&Live&Gap&_) &Bounds&Cover&_&Ic&_).
exists X;exact(conj Reg(conj Live(conj Gap(conj Bounds(conj Cover Ic))))).
Qed.
End Qcf6.
Module Qcf7.
Import QyE Qk3.
Import list.
Import pan_commonProps.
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
Import Qbk Qat QZ Qbow Qcv Qg2 QpU Qas3 Qay1 Qar Qau Qay QboD QaT Qcf1 Qcem Qcel Qae.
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
Import QaC Qqb Qat QT QbS Qa9 QJ Qcv QwL Qcf6 QboC.
Open Scope N_scope.
Theorem Yiln {F}(cut:word 64)(en:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item r st:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Ydf en bs tx buf arr msg owns X ->Yal bs tx ->w2n(YD bs)+64<=w2n arr+128 ->88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Yn en hp ->Ypj en hp bo bo bs r ->Yhy en ws bs pl cut X item ->Y2j cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item -> (forall p k,YdI cut item p k ->YLZ buf tx packet p k) ->Yila cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->Yh08 en hp bs tx arr buf msg dir packet X(YvB en sources)r item.
Proof.
intros owns Work(Lo&Hi)End L PL B0 O Floor Buf Tx0 H Ret(_&_&_&_&_&_&Loc&Owned) (HighPeer&_&Group)Bands Res.
assert(Reg:YdW en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ygz0 en bs dir packet X item)).
{ destruct Group as(Runtime&h&ps&rs&zs&os&fs&ix&P&D&Bl&Tr&G&Strong&Sep&Name&Width&Low&Ready&Apart&Scratch&Safe&Fl&Bound&Regions& (Heat&Own&Far) &Last).
split;[exact Runtime|exists h,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|split;[exact Own|]]|exact Last].
intros p k J;destruct(Loc p k J)as[(_&E)|U];[now left|right].
exact(conj(Owned p k(conj J U))(Far p k(conj J U))). }
pose proof(Ygz1 en hp bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X r item Reg Work ltac:(lia)Floor ltac:(lia)H Ret)as Private.
pose proof(Yill cut en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B0 O Buf Tx0 ltac:(lia)H Res)as((h&os&fs&warm&Ptr0&_&_&Bt&Tf&Fm&_&_&_&_&Bl&Tr&Wa&Gr&_) &top&ps&rs&zs&os0&fs0&ix&P&_&_&_&_&_&_&Name&_&_&Ready0&_&_&_&_&_&_& (_&Protect) &_).
assert(h=hp)by(unfold Yn in Ptr0,H;rewrite H in Ptr0;now injection Ptr0);subst hp.
assert(top=h)by(unfold Yn in P,H;rewrite H in P;now injection P);subst top.
destruct(Protect ix Name Ready0)as(_&_&Away&_).
destruct Ret as(_& (_&Field) &_&_&_&R&_).
destruct Res as(_&_&_&_&_&Order&_).
assert(Band:forall b len,w2n bs<=w2n b ->w2n b+len<=w2n buf+64 ->forall p k,YV item p k ->YU b len p k).
{ intros b len L0 U p k Seg;destruct(Loc p k Seg)as[(_&E)|High];[right;lia|].
pose proof(proj1(Bands p k(conj Seg High)));left;lia. }
assert(Rows:forall q,List.In q((os++fs)++warm) ->Yau(YV q)item).
{ intros q I b len p k S J;apply(Away b len p k);[do 7 right;exists os,fs,warm,q;exact(conj Bl(conj Tr(conj Wa(conj Gr(conj I S)))))|exact J]. }
right.
split.
{ destruct(YEH _ _ _ 6%nat YaJ Bl eq_refl)as(q&J& ((_&Slot) &_)).
change(Yj en bs 72=Word(Yq q))in Slot.
assert(I:List.In q((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact J).
assert(q=r)by(apply(Ya8 en h h q r(proj1(proj1 Gr q I))R);congruence).
subst q;exact(YCG _ _(Rows r I)). }
split;[intros b len p k(-> & ->)J;apply Band;[lia|lia|exact J]|split].
- intros b len p k[Peer|(h0&q&Ready&Slot&Seg)]Piece.
+destruct(Ygz2 en bs tx msg os fs warm ix b len Bl Tr Wa Name Peer)as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I& -> & -> &_)]]]];try solve[apply Band;[lia|lia|exact Piece]].
*apply(Away _ _ p k);[right;left;auto|exact Piece].
*apply(Away _ _ p k);[right;right;left;auto|exact Piece].
*apply(Away _ _ p k);[do 6 right;left;left;auto|exact Piece].
*apply(Rows q I _ _ p k);[left;auto|exact Piece].
+destruct(YEH _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&Tx) &_)).
change(Yj en tx 32=Word(Yq src))in Tx.
assert(I:List.In src((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
assert(q=src)by(apply(Ya8 en h0 h q src Ready(proj1(proj1 Gr src I)));congruence);subst q.
exact(Rows src I _ _ _ _ Seg Piece).
- split;[|exact Private].
intros b len Lower[Scope|[(-> & ->)|(h0&old&r72&fresh&Ptr&B&B72&T&Rd&Keep)]]p k Piece.
+destruct(Loc p k Piece)as[(_&E)|U];[right;lia|exact(proj1(HighPeer p k(conj Piece U))b len Scope)].
+apply Band;[lia|unfold Ydk;lia|exact Piece].
+assert(E:old++[r72]=os).
{ refine(YhR en h0 h bs(block_rows++[YaJ]) (old++[r72])os _ Bl _ _).
- apply List.Forall2_app;[exact B|constructor;[exact B72|constructor]].
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
assert(G:fresh=fs).
{ apply(YhR en h0 h tx _ _ _ T Tr).
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
destruct Keep as[(-> & ->)|[(-> & ->)|(q&I&Seg)]];try solve[apply Band;[lia|lia|exact Piece]].
1:apply(Away _ _ p k);[right;left;auto|exact Piece].
refine(Rows q _ b len p k Seg Piece).
rewrite<-E,<-G;repeat rewrite in_app_iff in*;tauto.
Qed.
End Qcf7.
Module Qcf8.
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
Import Qdr QaC QbpF QbpG Qqb QyE QbpP Qc9m Qboz Qbqs Qbqu Qbqv QbpI Q6V QGF QbpH QbpE Qc9t QbpL Qew Qat QCr QfA QT Qag QU Qboc QbS Qan Qah Qbou Qbow QzB QboW Qm0 QQ Qa9 Qac Qai Q6B QJ QaW Qab Qcv Qcel Qcf5 Qcf1 Qcem QY QN Qau QG QnX Qay QwL QbOB QayN QayP QzN QayG Qtr QfD Qae Qa7 Qcy Qd2 Qcx Qcf7 Qcf4 Qcf6 QbpN.
Open Scope N_scope.
Import alignment.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Theorem Yilo(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->aligned 3 buf ->Ydf en bs tx buf arr msg(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->FLOOKUP(globals en)Ybt=Some(ValWord buf) -> (exists addr,Ya en(strlit "addr")addr/\YnD en tx addr) ->YjC en bs tx buf arr ->YlS en bs bo buf(Ydd sources) ->YkK en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->Ymh en msg ->Yhy en ws bs pl cut X item ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) -> (forall p len,YdI cut item p len ->YLZ buf tx packet p len) ->Yal bs tx ->w2n(YD bs)+64<=w2n arr+128 ->Y2j cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->Yh12 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygt pl bo)X sources.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Above Below Fit Room Align Workspace KB(addr&Key&ArgIx)Prot Peers LoopU Heads Data World Band Ord KeyBound Old.
split;[exact Heads|].
intros hp r H Ret.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(Floor:w2n bs<=floor)by lia.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yh0x input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End&Work).
destruct(Yilb cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item Fit ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Data Band Old)as(st&Res).
pose proof(YwM en ws bs pl cut X(YdI cut item)item Data(fun p l J _=>J))as Exact.
assert(PacketBounds:w2n tx<=w2n packet/\w2n packet+96<=w2n hp).
{ pose proof(proj1(proj1 LoopU))as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(proj2(proj2(Limits packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia. }
assert(Cache:YbY en hp ws item).
{ refine(YVS en ws bs pl cut _ item hp Exact World ltac:(lia)_).
pose proof(proj1(proj2 Old))as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros p len J;exact(proj2(proj2(Limits p len J))). }
pose proof(Yiln cut en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item r st Workspace Ord KeyBound L PL B O ArrFloor A K H Ret Data Old Band Res)as Safe.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
assert(Marked:forall u,reached index_body en Ycs u ->exists h,Yn u h/\YbY u h ws item/\ Y6m u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yau Y item)).
{ intros u Hit.
destruct(Yilh cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)as(Ru&Words).
pose proof Ru as(_&_&_&_&_&_& (h&_&_&_&Ptr&_) &_).
exists h;split;[exact Ptr|split].
- refine(proj2(Yh3d en u ws bs pl cut X item hp h L End H Ptr _ Data Cache Words)).
exact(proj2(Yaj _ _(proj1 decoder_keeps_ws)index_body en Ycs u(proj1 Me)ltac:(vm_compute;reflexivity)Hit)).
- destruct(Yill cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Ru)as(Runtime&top&ps&rs&zs&os&fs&ix&P&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
split;[exact Runtime|exists top,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros q N Q;exact(proj1(proj2(proj2(Protect q N Q)))). }
exists ws,item;split;[|split;[|split;[|split;[pose proof(proj1 Work)as Low;change(w2n YG)with 2701132496 in Low;unfold sourceBase;lia|exact(conj Cache(conj(conj End Safe)Work))]]]].
- intros u h Hit Tables Hu.
destruct(Marked u Hit)as(top&Ptr&Ready&Regions).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
destruct(Yh0H u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K Floor Hu Regions)as(Y&Away&Bounds&Look&RC&Ix&Early).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(Yj3 input ctxt s0 k sys Ycs u D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
exists nib,Y;split;[now rewrite Eq|split;[intros b len C;pose proof(Bounds b len C);lia|split;[|exact(conj Look(conj RC(conj Ix Early)))]]].
destruct(proj1 Tables)as(top&os&fs&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
exact(YDJ input ctxt s0 k sys u h ws item lower Y D Sys Site U Pair Hu Limit Work Ready Away(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))).
- intros u h Hit Tables Hu.
destruct(Yilj cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)as[(Here&_)|(before&last&v&Seen& (Before&_) &Run&Exit)].
+destruct(Yh0H u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K Floor Hu(Yill cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Hu Here))as(Y& (_&Live&_) &Bounds&Look&RC&Ix&Early).
exists Y;split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
+destruct(Marked before Seen)as(top&Ptr&Ready&_).
destruct(Yh0H before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K Floor Ptr(Yill cut before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Before))as(Y& (_&Live&Away&Gap) &Bounds&Look&RC&Ix&Early).
destruct Before as(Named&Size&St&Loc&_&Order& (hp0&_&_&_&P&Al&Lim&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp0=top)by(unfold Yn in Ptr,P;rewrite Ptr in P;now injection P);subst hp0.
specialize(St top Ptr).
assert(Parts:forall b len,Yh0p before top Y b len ->Y b len \/YV st b len).
{ intros b len[C|(q&Nq&Rq&S)];[now left|right].
assert(st=q)by(apply(Ya8 before top top st q(YaQ before top st St)(YaQ before top q Rq));rewrite Nq in Named;now injection Named).
now subst q. }
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(Yj3 input ctxt s0 k sys Ycs before D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))as Clock.
assert(Low:sourceBase<=w2n top)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia).
exists Y;refine(Yh0q input ctxt s0 k sys before last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top nib lower v Y(Ygt pl bo)D Sys Site U Pair Ptr Al Low Lim ltac:(now rewrite Eq)_ _ _ Run _ u h Exit Hu).
*split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
*intros b len C;destruct(Parts b len C)as[J|J];[pose proof(Bounds b len J);lia|].
destruct St as(Base&_&Str&R).
pose proof(YhH before top _ _ _ _ R Base Str b len J).
pose proof(Order b len(or_introl J));lia.
*refine(YDJ input ctxt s0 k sys before top ws item lower _ D Sys Site U Pair Ptr Lim Work Ready _ Clock).
intros b len p w C J;destruct(Parts b len C)as[T|T];[exact(Away b len p w T J)|exact(Gap b len p w T J)].
*rewrite Run in Clock;exact Clock.
- intros u mid q Hit Row Eq.
destruct(Marked u Hit)as(h&Hu&Ready&Runtime&top&ps&rs&zs&os&fs&ix&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof Runtime as(top&os0&fs0&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
refine(YDJ input ctxt s0 k sys u h ws item lower _ D Sys Site U Pair Hu Limit Work Ready _(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))).
intros b len p w C J;apply(Protect ix Name R b len p w);[|exact J].
exact(Yh17 u h bs tx msg pl bo _ dir ps rs zs ix fence first mid q Runtime Hu Row b len C).
Qed.
End Qcf8.
Module Qcf9.
Import Qcf1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QbW Qat QbS Qcv Qk3 Qar Qau Qlr Qae Qcy.
Open Scope N_scope.
Import alignment.
Import QbpB Qc9p QMw Qcf6.
Definition YR6(cut:word 64)st item(extra:word 64->N->Prop)p k:=Yh0b cut st item p k \/extra p k.
  Definition Yilp {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:=YilZ cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(YR6 cut st item extra) /\ Yau extra st/\Yau extra item/\ (forall p k,extra p k ->w2n buf+64<=w2n p/\w2n p+k<=w2n tx).
Lemma Yilq {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=YR6 cut st item extra in 88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s h ->Yilp cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->exists X:word 64->N->Prop,(forall p k,extra p k ->X p k) /\YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun p k=>owns p k \/Y p k)(YhbV s dir X Y) /\ YBc s h buf X/\Yau X item/\ (forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\w2n pl<=w2n b/\YU b len buf 64) /\ YjX s bs tx msg owns X/\ (forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s h ix ->forall b n,YV ix b n ->X b n).
Proof.
intros owns Y L PL B O A K F0 H(Res&St&Cache&Band).
destruct(Yilm cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y(fun _ _ J=>or_introl J)L PL B O A K F0 H Res)as(X& (Rt&hp&parts&records&zones&old&fresh&index&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Read&Shield) &Last) & (r&Named&Size&Live&Gap) &Away&Bounds&Cover&Ic).
destruct Res as(Nst&_&Sready&_).
assert(r=st).
{ refine(Ya8 s h h r st(YaQ _ _ _ Live) (YaQ _ _ _(Sready h H))_);rewrite Nst in Named;now injection Named. }
subst r.
exists(fun p k=>X p k \/extra p k).
split;[intros;now right|split].
- split;[exact Rt|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
split;[intros p k J;left;exact(Read p k J)|exact Shield].
- split.
{ exists st;refine(conj Nst(conj Size(conj Live _))).
intros p k c l[[J|J]|J]S;[exact(Gap p k c l(or_introl J)S)|exact(St p k c l J S)|exact(Gap p k c l(or_intror J)S)]. }
split;[intros p k c l[J|J];[exact(Away p k c l J)|exact(Cache p k c l J)]|split].
+intros p k[J|J];[exact(Bounds p k J)|].
destruct Rt as(top&_&_&_&Pt&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
assert(top=h)by(unfold Yn in Pt,H;rewrite H in Pt;now injection Pt);subst top.
specialize(Fits p k(or_intror(or_intror J)));specialize(Band p k J).
repeat split;try lia;right;lia.
+split.
*intros h0 os fs ws P V T W Gr a Cell.
destruct(Cover h0 os fs ws P V T W Gr a Cell)as(p&k&J&C).
exists p,k;exact(conj(or_introl J)C).
*intros ix N R p k J;left;exact(Ic ix N R p k J).
Qed.
End Qcf9.
Module QcfA.
Import Qcf9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat Qar Qau Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import Qlr QQ Qb4t Qa7 Qcy Qcv.
Import list.
Import Qc9p Qb4s Qzv Qac QU QG QJ Qag Qb6c Qb7Z Qcx.
Import SourceSemantics.
Open Scope N_scope.
Theorem Yilr {F}(cut:word 64)(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)h ws st item ret extra:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhT true)s ->88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s h ->sourceBase<=w2n h ->aligned 3 buf ->Ya s(strlit "kb")buf ->Yilp cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->YbY s h ws item ->evaluate(YhT true,s)=(Some(panSem.Return ret),t) ->exists next,Yilp cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop next item extra/\Ycd extra s t.
Proof.
intros M Base Root L PL B O A K F0 H Low Align KB Res Cache Run.
destruct(Yilq cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra L PL B O A K F0 H Res)as(X&Adds&Reg& (ix&Name&Width&R&Gap) &_&Bounds&Cover&Ic).
destruct Res as((Nst&Size&Live&Loc&Apart&Order&_) &St&CacheGap&Band).
assert(ix=st)by(apply(Ya8 s h h ix st(YaQ s h ix R)(YaQ s h st(Live h H)));rewrite Name in Nst;now injection Nst).
subst ix.
pose proof(proj1 Reg)as(hp&_&_&_&H0&Al&Max&_&Tx&FM&MF&FH&_).
assert(hp=h)by(unfold Yn in H0,H;rewrite H in H0;now injection H0);subst hp.
assert(Entry:YerO st h buf X s).
{ exists h,st;exact(conj H(conj Al(conj(conj(N.le_refl _)Max)(conj Name(conj Width(conj R(conj Gap(conj eq_refl(or_introl eq_refl))))))))). }
destruct(YerQ initial(YhT true)s h buf X M Base Root ltac:(intros p k J;pose proof(Bounds p k J);lia) (fun p k J=>proj2(proj2(proj2(proj2(Bounds p k J)))))ltac:(lia)ltac:(lia)Align Low st s t ret(reached_root _ _)KB Entry Run)as((top&next&Ptr&Atop&Span&Named&SizeN&Ready&NextGap&Addr&Orig) &Kept).
assert(Origin:forall p k,YV next p k ->YV st p k \/ (88<=w2n p/\24<=k/\w2n h<=w2n p/\w2n p+k<=w2n top)).
{ intros p k Seg.
destruct(Yexd s t h top(YV st)st next H Ptr Ready Addr Orig(fun _ _ S=>S)p k Seg)as[J|(J&Wide&From&To)].
- now left.
- right;exact(conj J(conj Wide(conj(From h H)(To top Ptr)))). }
exists next;split;[|intros p k a J C;exact(Kept p k a(Adds p k J)C)].
split.
2:{ split;[|exact(conj CacheGap Band)].
intros p k a l J S;exact(NextGap p k a l(or_introl(Adds p k J))S). }
split;[exact Named|split;[exact SizeN|split]].
- intros x P;unfold Yn in P,Ptr;rewrite Ptr in P;injection P as<-;exact Ready.
- split;[exact Loc|split].
+intros p k q l Seg S;destruct(Origin p k Seg)as[J|(_&_&Fresh&_)].
*exact(Apart p k q l J S).
*destruct Cache as(_&_&_&_&Rd);right;exact(N.le_trans _ _ _(YerS s h item Rd q l S)Fresh).
+split.
*intros p k[[Seg|J]|J];[|exact(Order p k(or_introl(or_intror J)))|exact(Order p k(or_intror J))].
destruct(Origin p k Seg)as[J|(_&_&Fresh&_)].
-- exact(Order p k(or_introl(or_introl J))).
-- unfold YU;lia.
*destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YhbW s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h top X(YR6 cut st item extra)(YR6 cut next item extra)Ms Reg H Ptr Atop Span Cover Ic _ D Byte Kept _).
-- intros key In;pose proof Qb6c.storage_allocation_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
-- intros p k[[Seg|J]|J];[|left;left;now right|left;now right].
destruct(Origin p k Seg)as[S|S];[left;left;now left|now right].
Qed.
End QcfA.
Module QcfB.
Import Qcf9.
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
Import Qat QT Qag Qan Qah QQ QcR Qac Qai Q6B QJ Qab QY Qar Qau QG Qb9f Qae Qad.
Open Scope N_scope.
Import QbOB Qb0 Qqb QyE Qb7Z Qa7 Qcx.
Import Qc9p QbpP Qbqt QbpG Qlr.
Theorem Yils(cut:word 64)input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret ws item X st extra:w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycs s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya5 start ws ->YbY s hp ws item ->Yhy s ws bs pl cut X item ->Yilp cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->evaluate(Ycs,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yilp cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next extra/\ YbY t top ws next/\Yhy t ws bs pl cut(Yg0 s t X)next/\Ycd extra s t.
Proof.
intros Above Below Decl start Sys At U Pair H Al Low Limit Nib NB SB PL B O A K F0 Bs Work Ready Data Res Run Time.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in SB;lia).
destruct(Yilq cut s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra L PL B O A K F0 H Res)as(Y&Adds&Reg&_&Away&Bounds&Cover&Ic).
destruct Res as((Named&Size&Live&Loc&Gap&Order&_) &St&CacheGap&Band).
pose proof(proj1 Reg)as(h&_&_&_&Ptr&_&_&_&Tx&FM&MF&FH&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(YwM s ws bs pl cut X(YdI cut item)item Data(fun p l J _=>J))as Exact.
destruct(Yh3e input ctxt s0 k sys s t bs pl cut hp nib lower ret ws item _ st Decl Sys At U Pair H Al Low Limit Nib ltac:(lia)ltac:(lia)Bs ltac:(lia)ltac:(lia)Named(Live hp H)ltac:(intros p l J;pose proof(proj1(Order p l(or_introl(or_introl J))));lia)Work Ready Exact Gap Run Time)as(top&next&P&Al' &Span&Name' &Live' &Gap' &WC&DM).
assert(Keep:Ycd Y s t).
{ pose proof(YDJ input ctxt s0 k sys s hp ws item lower Y Decl Sys At U Pair H Limit Work Ready Away ltac:(rewrite Run;exact Time))as Sites.
intros p l a J C;pose proof C as(Q&E);destruct(Bounds p l J)as(F&W&End&Front&_).
apply(Yf39 input ctxt s0 k sys s t ret nib hp a lower Y Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists p,l;auto|exact Sites|exact Run|exact Time]. }
exists top,next;split;[exact P|split;[exact Al'|split;[exact Span|split]]].
2:{ split;[exact WC|split;[|intros p len a J C;exact(Keep p len a(Adds p len J)C)]].
pose proof Data as(_&_&_&_&_&_&_&InX).
refine(YwM t ws bs pl cut _ _ next DM _).
intros p l _[J|J];[left;exact(InX p l J)|now right]. }
destruct DM as(_&_&_&_&_&_&Loc' &Origin).
split.
2:{ split;[exact St|split;[|exact Band]].
intros p len c l J S;specialize(Band p len J).
destruct(Loc' c l S)as[LowC|High];[right;lia|].
destruct(Origin c l(conj S High))as[Old|(_&_&From&_)].
- exact(CacheGap p len c l J(proj1 Old)).
- pose proof(From hp H);destruct(Bounds p len(Adds p len J))as(_&_&End&_);left;lia. }
split;[exact Name'|split;[exact Size|split]].
- intros x Pt;unfold Yn in Pt,P;rewrite P in Pt;injection Pt as<-;exact Live'.
- split;[exact Loc'|split;[exact Gap'|split]].
+intros p l[[J|J]|J];[exact(Order p l(or_introl(or_introl J)))| |exact(Order p l(or_intror J))].
destruct(Origin p l J)as[Old|(_&_&From&_)].
*exact(Order p l(or_introl(or_intror Old))).
*pose proof(From hp H);unfold YU;lia.
+assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(YhbW s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top Y(YR6 cut st item extra)(YR6 cut st next extra)Ms Reg H P Al' Span Cover Ic _ D Byte Keep _).
*intros key In;pose proof ProofBatch0104.QbpG.storage_witness_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|cbn in In|-*;tauto].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
*intros p l[[J|J]|J];[left;left;now left| |left;now right].
destruct(Origin p l J)as[Old|(Q&W&From&To)];[left;left;now right|].
right;exact(conj Q(conj W(conj(From hp H)(To top P)))).
Qed.
End QcfB.
Module QcfC.
Import QcfA QcfB Qcf9 Qlr Qcf5 Qcf3 Qcf0 QyE.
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
Import Qqb QbpP Qbqs QbpE QbpC Qew QT Qag Qb7Z QU Qaw Qan Qah QboW Qm0 QQ Qac Qai Q6B QJ QaW Qb0 Qab QY QN Qar Qau QG QnX QayN QayG Qae Qd2 Qcx.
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
Import Qc9m.
Theorem Yilt {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:mapped s ->Yilp cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->Yilp cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra.
Proof.
intros M(R&Other)A B G D E Keep.
split;[|exact Other].
exact(Yild cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(YR6 cut st item extra)(fun _ _ J=>or_introl J)M R A B G D E Keep).
Qed.
Theorem Yilu(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t extra:w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->aligned 3 buf ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->Ya en(strlit "addr")addr ->YnD en tx addr ->Yilp cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->Yhy en ws bs pl cut X item ->Yn en hp ->YbY en hp ws item ->w2n ws+40<=w2n bs ->Ya5 start ws ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->exists next st',Yhy t ws bs pl cut(Yg0 en t X)next/\ Yilp cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra/\Ycd extra en t.
Proof.
intros Above Below D start root Sys At Time U Pair Nib Front PL B O A K F0 Align KB Key ArgIx(R&Static)Data Ptr Cache End Work Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(Yab _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(Clear:forall p l,YdI cut item p l ->YU buf 64 p l).
{ destruct R as(_&_&_&_&_&Order&_).
intros p l J;exact(proj2(proj2(proj2(Order p l(or_introl(or_intror J)))))). }
destruct(YhbS en addr buf Me ltac:(pose proof(w2n_lt tx);lia)t rv Key KB Run)as[(Gl&Scratch)|(u&last&Hit&LocalK&Ev&E&Cl)].
- pose proof(YilY en t ws bs pl cut X item buf L ltac:(lia)Clear Data Scratch)as AtT.
exists item,st;split.
{ exact(YwM t ws bs pl cut X _ item AtT(fun p l _ J=>or_introl J)). }
destruct Scratch as(Dom&Byte&Keep).
split.
2:{ intros p len a J C;apply Keep;pose proof(proj2(proj2 Static)p len J);unfold YA in C;lia. }
exact(Yilt cut en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra Me(conj R Static)ltac:(lia)K Gl Dom Byte Keep).
- pose proof(reached_trans _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->Yn z h ->scan_words en z bs cut item ->Yhy z ws bs pl cut X item/\YbY z h ws item).
{ intros p z h Site H Words.
refine(Yh3d en z ws bs pl cut X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(Yaj _ _(proj1 decoder_keeps_ws)index_body en p z(proj1 Me)ltac:(vm_compute;reflexivity)Site)). }
destruct(Yili cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item(YR6 cut st item extra)(fun _ _ J=>or_introl J)Me Key KB ltac:(lia)K ArgIx R Hit)as[(R1&Words&K1)|(before&mid&val&Seen& (R1&Words&K1) &Mark&Exit)];pose proof R1 as(Named&Size&Live&Loc&Gap&Order& (h&os&fs&ws0&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&Bs&_) &_);assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia);assert(Floor:forall b len,YV st b len ->w2n bs<=w2n b/\YU buf 64 b len)by(intros b len J;destruct(Order b len(or_introl(or_introl J)))as(A0&_&_&Away);split;[lia|exact Away]).
+destruct(Prefix _ _ _ Hit H Words)as(DataU&CacheU).
destruct(YilX start u last h buf rv bs cut st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia)ltac:(lia)Clear Align LocalK DataU CacheU Named Size(Live h H)Floor Gap Ev)as(Final&_).
destruct(Yilr cut start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h ws st item rv extra M Base Root L PL B O A K F0 H Low Align LocalK(conj R1 Static)CacheU Ev)as(st' &New&K2).
exists item,st';split.
{ refine(YQN last t ws bs pl cut _ item L E _).
exact(YwM last ws bs pl cut X _ item Final(fun p l _ J=>or_introl J)). }
split.
2:{ intros p len a J C;change(memory(Yl t)a=memory en a);rewrite E;change(memory last a=memory en a).
rewrite(K2 p len a J C).
exact(K1 p len a(or_intror J)C). }
exact(Yilt cut last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' item extra(YI _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E) (f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
+destruct(Prefix _ _ _ Seen H Words)as(DataB&CacheB).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(Yj3 input ctxt s0 k sys Ycs before D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
pose proof(YaP _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd]in Clock.
destruct(Yils cut input ctxt s0 k sys before mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h nib lower val ws item X st extra Above Below D Sys Site U Pair H Al Low Lim ltac:(now rewrite Eq)ltac:(lia)Front PL B O A K F0 Bs Work CacheB DataB(conj R1 Static)Mark ltac:(lia))as(top&next&P&Al' &Grow&Rmid&WC&DM&Km).
assert(ClearNext:forall p l,YdI cut next p l ->YU buf 64 p l).
{ destruct(proj1 Rmid)as(_&_&_&_&_&OrderM&_).
intros p l J;exact(proj2(proj2(proj2(OrderM p l(or_introl(or_intror J)))))). }
pose proof(proj1 Rmid)as(Name' &_&Ready' &_&Gap' &_).
pose proof(Ready' top P)as Live'.
pose proof(Yilt cut mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next extra(YI _ _ _ _ Mark(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site)))Rmid ltac:(lia)K(f_equal(@globals 64 _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit) (fun a _=>f_equal(fun z=>memory z a)Exit))as Ru.
assert(Pu:Yn u top)by(change(Yn(Yl u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal(@globals 64 _)Exit);rewrite<-Gu in Name'.
destruct(YilX start u last top buf rv bs cut st ws pl(Yg0 before mid X)next M Base Root Pu Al' (proj2 Grow)ltac:(lia)L PL ltac:(lia)ltac:(lia)ClearNext Align LocalK(YQN mid u ws bs pl cut _ next L Exit DM)(Yxv mid u top ws next Exit WC)Name' Size(QayG.ready_frame mid u top st Exit Live')Floor Gap' Ev)as(Final&G).
destruct(Yilr cut start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top ws st next rv extra M Base Root L PL B O A K F0 Pu ltac:(lia)Align LocalK Ru(Yxv mid u top ws next Exit WC)Ev)as(st' &New&K2).
exists next,st';split.
{ refine(YQN last t ws bs pl cut _ next L E _).
refine(YwM last ws bs pl cut _ _ next Final _).
intros b len _[J|(J&Wide&From&To)];[now left|right].
split;[exact J|split;[exact Wide|split]].
- intros q Q;exact(N.le_trans _ _ _(proj2(proj2(proj2(proj2 Words)))q h Q H)(From h H)).
- intros q Q;apply(N.le_trans _ _ _(To top P));apply G.
change(Yn(Yl last)q);rewrite<-E;exact Q. }
split.
2:{ intros p len a J C;change(memory(Yl t)a=memory en a);rewrite E;change(memory last a=memory en a).
rewrite(K2 p len a J C).
change(memory(Yl u)a=memory en a);rewrite Exit;change(memory mid a=memory en a).
rewrite(Km p len a J C).
exact(K1 p len a(or_intror J)C). }
exact(Yilt cut last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra(YI _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E) (f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
Qed.
End QcfC.
Module QcfD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qc8q Qc8r Qdr Qk3 Qae QeJ.
Open Scope N_scope.
  Lemma Yilv {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns other(lefts rights:word 64->N->Prop):let Guard:=fun area:word 64->N->Prop=>fun _:word 64=>fun ps rs zs=>forall p l,area p l ->YcI ps rs zs p l in YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Guard lefts) ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first other(Guard rights) ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Guard(fun p k=>lefts p k \/rights p k)).
Proof.
intros Guard(T&hp&parts&records&zones&old&fresh&index&A&D&B&Y&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Warm) &Less) &IX) (_&h&b&t&y&_&_&_&H&Dir&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&More) &_).
assert(h=hp)by(unfold Yn in A,H;rewrite A in H;now injection H);subst h.
pose proof(YhYo s hp dir parts b records t zones y D Dir)as Joint.
pose proof(YhYl parts b records t zones y)as Both.
assert(Ret:forall p l,YcI parts records zones p l ->YcI(joined_parts parts b)(YhYj records t)(YhYf zones y)p l).
{ intros p l P;apply Both;now left. }
split;[exact T|exists hp,(joined_parts parts b),(YhYj records t),(YhYf zones y),old,fresh,index].
do 18(split;[shelve|]);exact IX.
Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Floor as(L&M&N0);split;[exact L|split].
+intros ad[R _];exact(M ad R).
+intros ad k p l[R _] [(q&i&Z&U&V)_];pose proof(N0 ad k q i R Z);lia.
- destruct Regions as(Bs&Tr&Cell&Buf&Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[exact(Ret _ _ Packet)|]|].
+destruct Warm as(M&warm&Rows&Peers);split;[exact(Ret _ _ M)|exists warm;split;[exact Rows|]].
intros r I;destruct(Peers r I)as(R&P);split;[exact R|intros p len S;exact(Ret _ _(P p len S))].
+intros p k[L|R];[exact(Ret _ _(Less p k L))|apply Both;right;exact(More p k R)].
Qed.
End QcfD.
Module QTg.
Import Qcf1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QbW Qat QeJ QbS Qk3 Qar Qau Qae.
Open Scope N_scope.
Import alignment.
Import QbpB.
Import QcfD Qcf9 QeY Q70.
Definition Yilw {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)item(extra:word 64->N->Prop) :=YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first extra(fun _ ps rs zs=>forall p l,extra p l ->YcI ps rs zs p l) /\ (forall flag h r,Yn s h ->FLOOKUP(globals s)(Yaf flag)=Some(ValWord(Yq r)) ->YaC s h r ->Yau extra r) /\ Yau extra item/\ (forall p k,extra p k ->w2n buf+64<=w2n p/\w2n p+k<=w2n tx).
Lemma Yilx {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:w2n arr+128<=w2n buf ->Yila cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->Yilw s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra ->Yilp cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra.
Proof.
intros Low(Name&Size&Live&Loc&Gap&Order&Reg) (Watch&Index&Cache&Band).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(Y:=Yh0b cut st item).
set(both:=fun b len=>owns b len \/Y b len).
assert(Base:YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both(fun _ ps rs zs=>forall p l,Y p l ->YcI ps rs zs p l)).
{ destruct Reg as(T&hp&parts&records&zones&old&fresh&ix&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect&Ix) &IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,ix];do 17(split;[assumption|]).
exact(conj(conj Heat Protect)IX). }
pose proof(proj1 Reg)as(h&_&_&_&Ptr&_&_&_&TF&FM&_).
split;[|exact(conj(Index true h st Ptr Name(Live h Ptr))(conj Cache Band))].
refine(conj Name(conj Size(conj Live(conj Loc(conj Gap(conj _ _)))))).
- intros p k[J|J];[exact(Order p k J)|specialize(Band p k J);unfold YU;lia].
- split.
+refine(Yet s bs tx msg fence first _ _(Yrg s bs tx msg fence first both extra(proj1 Reg)(proj1 Watch))_).
intros p k[J|[J|J]];[left;now left|left;now right|now right].
+destruct(Yilv s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both extra Y extra Base Watch)as(_&hp&parts&records&zones&old&fresh&ix&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect) &IX).
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat(conj Protect _))IX).
destruct Reg as(_&h0&_&_&_&_&_&_&H0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&_&Apart) &_).
assert(h0=hp)by(unfold Yn in H,H0;rewrite H in H0;now injection H0);subst h0.
intros q Nq Ready p k a l[S|S];[exact(Apart q Nq Ready p k a l S)|exact(Index false hp q H Nq Ready p k a l S)].
Qed.
End QTg.
Module QcfE.
Import Qcf1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat Qcv Qau Qae Qcy.
Open Scope N_scope.
Import alignment.
Import Qcf9 QeY.
Import QTg.
Lemma Yily {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:Yilp cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->Yila cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item/\ Yilw s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra.
Proof.
intros((Name&Size&Live&Loc&Gap&Order&Rt&hp&parts&records&zones&old&fresh&ix&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect&Ix) &IX) &St&Cache&Band).
split.
- refine(conj Name(conj Size(conj Live(conj Loc(conj Gap(conj(fun p k S=>Order p k(or_introl S))_)))))).
split.
+refine(Yet s bs tx msg fence first _ _ Rt _).
intros p k[S|S];[now left|right;now left].
+exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ _))IX).
*intros p k A;exact(Protect p k(or_introl A)).
*intros r Nr Ready p k a len A;exact(Ix r Nr Ready p k a len(or_introl A)).
- split;[split|split;[|exact(conj Cache Band)]].
+exact(Yet s bs tx msg fence first _ _ Rt(fun _ _ A=>or_intror(or_intror A))).
+exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
exact(conj(conj Heat(fun p k A=>Protect p k(or_intror A)))IX).
+intros flag h r Ptr Nr Ready.
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct flag.
*assert(r=st).
{ apply(Ya8 s hp hp r st(YaQ s hp r Ready) (YaQ s hp st(Live hp H)));rewrite Name in Nr;now injection Nr. }
now subst r.
*intros p k a len A;exact(Ix r Nr Ready p k a len(or_intror A)).
Qed.
End QcfE.
Module QTH.
Import Qcf1 Qcem QcfC QTg QcfE Qlr Qcf2 QH5 Qcel Qae.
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
Import QaC Qqb Qbqu Q6V QGF QbpL Qew Qat QCr QT Qb7Z QU QbS Qan Qbou QzB QboW Qai QJ QN QG QwL QzN Qtr Qd2 Qcx.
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
Import Qc9t Qbqv QyE QbpP.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Definition Yilz {F}(cut:word 64)(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources extra:=88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\ Yhy s ws bs pl cut X item/\ ((forall p k,YdI cut item p k ->YLZ buf tx packet p k) /\ Yil0 mid ws bs pl cut tx item) /\ Y2j cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item/\ Yilw s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra.
Theorem Yim0(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item rv t extra:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->aligned 3 buf ->Ydf en bs tx buf arr msg(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->FLOOKUP(globals en)Ybt=Some(ValWord buf) -> (exists addr,Ya en(strlit "addr")addr/\YnD en tx addr) ->YjC en bs tx buf arr ->YlS en bs bo buf(Ydd sources) ->YkK en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->Ymh en msg ->Yhy en ws bs pl cut X item ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) -> (forall p len,YdI cut item p len ->YLZ buf tx packet p len) ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->Y2j cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->YkK t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (Yg0 en t X) ->forall mid:state 64 HostMemory.HostMemory,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->Yil0 mid ws bs pl cut tx item ->Yilw en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra ->Ycd extra en t/\ Yilz cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Yg0 en t X)sources extra.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Above Below Fit Room Align Workspace KB(addr&Key&ArgIx)Prot Peers LoopU Heads Data World Band Run Old Post mid Wmid FromMid Watch.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
destruct(YWP en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X(proj1 LoopU)Workspace ltac:(lia)ArrFloor ltac:(lia)B ltac:(pose proof(w2n_lt arr);lia))as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hp&r&ix&Named&Width& (Ix&_) &H&_&_&_&_&_&_&_&_&_&_&_&_&Ret&_).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yh0x input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End&Work).
destruct(Yilb cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item Fit ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Data Band Old)as(st&Res).
pose proof(YwM en ws bs pl cut X(YdI cut item)item Data(fun p l J _=>J))as Exact.
assert(Bounds:w2n tx<=w2n packet/\w2n packet+96<=w2n hp).
{ pose proof(proj1(proj1 LoopU))as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(proj2(proj2(Limits packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia. }
assert(Cache:YbY en hp ws item).
{ refine(YVS en ws bs pl cut _ item hp Exact World ltac:(lia)_).
pose proof(proj1(proj2 Old))as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros p len J;exact(proj2(proj2(Limits p len J))). }
pose proof(Yilx cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra A Res Watch)as Watched.
destruct(Yilu cut input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YdI cut item)ws item st addr hp rv t extra Above Below D Sys At Time U Pair Nib Front PL B O A K ltac:(lia)Align KB Key ArgIx Watched Exact H Cache End Work Run)as(next&st' &Result&Returned&Keep).
split;[exact Keep|].
destruct(Yily cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra Returned)as(New&PostWatch).
split;[exact L|exists ws,next;split;[exact Wmid|split]].
- pose proof Data as(_&_&_&_&_&_&_&Owned).
refine(YwM t ws bs pl cut _ _ next Result _).
intros p len _[J|J];[left;exact(Owned p len J)|now right].
- split.
{ split.
- destruct(Yiky en t ws bs pl cut item next hp buf tx packet H(proj2 Bounds)K(proj1 Bounds)Band Result)as(_&_&_&_&_&_&_&NextBand).
exact NextBand.
- intros original Seed p width0 High Early.
destruct Result as(_&_&_&_&_&_&_&Origin).
destruct(Origin p width0 High)as[J|(_&_&Fresh&_)].
+exact(FromMid original Seed p width0 J Early).
+pose proof(Fresh hp H);lia. }
split;[|exact PostWatch].
apply(Yilc cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ sources next st' Post New).
destruct Result as(_&_&_&_&_&_&_&Origin).
intros p len High q l S;destruct(Origin p len High)as[J|(_&_&Fresh&_)].
+exact(proj1(proj1 Old p len J)q l(or_introl S)).
+pose proof(proj1(Peers hp r ix H Ret Named Width Ix)q l S)as(_&_&Bound&_).
left;exact(N.le_trans _ _ _ Bound(Fresh hp H)).
Qed.
End QTH.
Module QcfF.
Import Qc8s QTH QTg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qqb QyE QbW Qat QeJ QbS QzB QCB Qk3 Qar Qau Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import QZA Qcy QwL Qlr.
  Import Qc9S.
Lemma Yim1 {F}(cut:word 64)(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u extra=>YdW u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra in Yilz cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->YkK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydf s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 -> (forall h p,Yn s h ->Yn t p ->w2n h<=w2n p) ->memaddrs t=memaddrs s ->be t=be s ->Ycd X s t -> (forall flag,FLOOKUP(globals t)(Yaf flag)=FLOOKUP(globals s)(Yaf flag)) -> (forall extra:word 64->N->Prop,(forall h,Yn s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Reg s(fun h a b c=>Yms X s dir packet h a b c/\ forall p k,extra p k ->YcI a b c p k) ->Reg t(fun h a b c=>Yms X t dir packet h a b c/\ forall p k,extra p k ->YcI a b c p k)) ->Yilz cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
Proof.
intros owns Reg(L&w&item&W&Data&Clear& (Peer&Rt&C) & (Watch&IndexGap&Cache&Band)) (Initial&Cov&_)Work Order Grow D B Keep Name Post.
assert(Bounds:forall h,Yn s h ->forall p l,YdI cut item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yn in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
pose proof(Post _ Bounds C)as Next.
assert(Carry:Yilw t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched).
{ split;[|split;[|exact(conj Cache Band)]].
- assert(Old:Reg s(fun _ a b c=>forall p l,watched p l ->YcI a b c p l)).
{ split;[exact(proj1 Initial)|exact(proj2 Watch)]. }
assert(Max:forall h,Yn s h ->forall p l,watched p l ->w2n p+l<=w2n h).
{ destruct(proj1 Watch)as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yn in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
destruct(Post watched Max(YhYp s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X watched Initial Old))as(_&hp&parts&records&zones&old&fresh&ix&H&B0&C0&D0&E&F1&G&I&J&K&L0&M&N1&O&P&Q&R& (Heat&_&Protect) &IX).
split;[exact(Yhak s t bs tx msg fence first buf arr owns X _(proj1 Initial)(proj1 Next)(proj1 Watch)Work Grow D B Keep)|].
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
exact(conj(conj Heat Protect)IX).
- destruct Initial as(_&hp&parts&records&zones&old&fresh&ix&H&_&_&_&_&_&_&Nm&_&_&Ready&_&_&_&_&_&_& (_&_&st&Nx&_&Rst&_) &_).
intros flag top r P N0 R;rewrite Name in N0;destruct flag.
+rewrite Nx in N0;injection N0 as Eq.
assert(r=st)by(apply(YGU s t hp top st r(YaQ s hp st Rst)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(IndexGap true hp st H Nx Rst).
+rewrite Nm in N0;injection N0 as Eq.
destruct Work as(_&_&_&Index&_).
assert(r=ix)by(apply(YGU s t hp top ix r(YaQ s hp ix Ready)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Index hp ix H Ready(or_intror Nm)_ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(IndexGap false hp ix H Nm Ready). }
split;[exact L|exists w,item;split;[exact W|split]].
- refine(Yh1B s t w bs pl cut X item L D B Keep _ Data).
destruct Work as(_&_&Prefix&_).
intros a A E;apply(Keep _ _ a Prefix);unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
- split;[exact Clear|split;[split|exact Carry]];[|exact(conj(Yhak s t bs tx msg fence first buf arr owns X _(proj1 Initial)(proj1 Next)Rt Work Grow D B Keep)Next)].
destruct Initial as(_&hp&parts&records&zones&old&fresh&ix&H&_&_&_&_&_&_&Nm&_&_&Ready&_&_&_&_&_&_& (_&_&st&Nx&_&Rst&_) &_).
intros p k High;destruct(Peer p k High)as(Away&Accounts);split.
+intros q l[I|(top&r&P&N0&R&S)];[exact(Away q l(or_introl I))|].
rewrite Name,Nx in N0;injection N0 as Eq.
assert(r=st)by(apply(YGU s t hp top st r(YaQ s hp st Rst)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;apply Away;right;exists hp,st;auto.
+intros top r P N0 R;rewrite Name,Nm in N0;injection N0 as Eq.
destruct Work as(_&_&_&Index&_).
assert(r=ix)by(apply(YGU s t hp top ix r(YaQ s hp ix Ready)(YaQ t top r R));[congruence|intros a J;exact(Keep _ _ a(Index hp ix H Ready(or_intror Nm)_ _(or_introl(conj eq_refl eq_refl)))J)]).
subst r;exact(Accounts hp ix H Nm Ready).
Qed.
End QcfF.
Module QcfG.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaX QaI Qat Qbs QbS QaC QbW Qab QJ.
Open Scope N_scope.
Import Qae Qbi QlA QaL Qau QbW Qwj Qk3 QeJ.
  Lemma Yim2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(extra:word 64->N->Prop):Yl t=Yl s ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>forall p l,extra p l ->YcI parts records zones p l) ->YdW t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>forall p l,extra p l ->YcI parts records zones p l).
Proof.
intros Frame[Tables(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &SlabE) &IX)].
assert(Move:forall h reg rs,Ydc s h reg rs ->Ydc t h reg rs).
{ intros h reg rs G;eapply Yls;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
split.
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with|- (_/\ YBO _ _ _ _ _ _) /\ _=>split;[|exact SlabE]end.
all:try match goal with|- _/\ YBO _ _ _ _ _ _=>split;[exact Packet|eapply YeYf;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(YuO s t hp dir parts records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
Qed.
Import QcfF QTH.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaC Qqb QyE QbW Qat QlA QeJ Qwj QbS Qbow QzB QaX QaI QJ Qab QCB Qk3 Qbi QaL Qau QwL Qlr QKm Qae Qbs Qc9Q.
Open Scope N_scope.
Lemma Yim3 {F}(cut:word 64)(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched:Yl t=Yl s ->Yilz cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->Yilz cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
Proof.
intros E(L&w&item&W&Data&Band& (Peer&Rt&Reg) &Watch&Index&Cache&Bounds).
split;[exact L|exists w,item;split;[exact W|split;[exact(YQN s t w bs pl cut X item L E Data)|]]].
split;[exact Band|split].
2:{ split;[exact(Yim2 s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first watched watched E Watch)|].
split;[|exact(conj Cache Bounds)].
intros flag h ix Pt Name R.
change(Yn(Yl t)h)in Pt.
change(FLOOKUP(globals(Yl t))(Yaf flag)=Some(ValWord(Yq ix)))in Name.
change(YaC(Yl t)h ix)in R;rewrite E in Pt,Name,R.
exact(Index flag h ix Pt Name R). }
split.
- intros p k High;destruct(Peer p k High)as(A&B);split.
+intros q l J;apply(A q l);change(YvB(Yl t)sources q l)in J;rewrite E in J;exact J.
+intros h ix Pt Name R.
change(Yn(Yl t)h)in Pt.
change(FLOOKUP(globals(Yl t))(Yaf false)=Some(ValWord(Yq ix)))in Name.
change(YaC(Yl t)h ix)in R;rewrite E in Pt,Name,R.
exact(B h ix Pt Name R).
- split;[exact(YvA s t bs tx msg fence first _ E Rt)|].
exact(Yhah s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X(YdI cut item)E Reg).
Qed.
Definition Yim4 {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:=forall mid sources watched,Yilz cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->Yilz cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
Lemma Yim5 {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u(extra:word 64->N->Prop)=>YdW u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h a b c=>Yms X u dir packet h a b c/\ forall p k,extra p k ->YcI a b c p k)in YkK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydf s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->memaddrs t=memaddrs s ->be t=be s ->Ycd X s t -> (forall extra:word 64->N->Prop,(forall h,Yn s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->Reg s extra -> (forall h p,Yn s h ->Yn t p ->w2n h<=w2n p) /\ (forall flag,FLOOKUP(globals t)(Yaf flag)=FLOOKUP(globals s)(Yaf flag)) /\ Reg t extra) ->Yim4 cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X.
Proof.
intros owns Reg Loop Work Order D B Kept Step mid sources watched Payload.
pose proof Payload as(_&ws&item&_&_&_& (_&Rt&C) &_).
assert(Bounds:forall h,Yn s h ->forall p l,YdI cut item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yn in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
destruct(Step _ Bounds C)as(Grow&Name&_).
exact(Yim1 cut mid s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched Payload Loop Work Order Grow D B Kept Name(fun e H R=>proj2(proj2(Step e H R)))).
Qed.
End QcfG.
Module QUC.
Import QcfG QTH QCP.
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
Import QaC QUd QGF Qc9R Qbk QbW Qew Qc4c Qat Qkb QayA QCr QfA QZ QT Qag Qb7Z QU Qaw QbS Qan Qaa QJv Qah QgN QgI QAg Qb6Y QI0 Qc4n Qc4d Qc4o Qbou Qbow Qc4p QzB QboW QQ Qno Qbh Qc59 Qai QdZ QbC Qaf QJ QaW Qab Qcv QcfG Qg2 Qk3 QpU Qas3 QeP QayV QY QaL QN Qar Qau QG QB6 Qay QwL Qc4v QayB QayP Qlr QzN Qbov QayG Qc4q Qbpz Qc4s Qvp Qtr Qc4r QwX Qc4t Qc9X QiW Qc9V Qc5C QtL Quu Qae Qcy.
Open Scope N_scope.
Definition Yim6 {F}(cut:word 64)(scan u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(X:word 64->N->Prop)sources(watched:word 64->N->Prop) :=Yilz cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\ (forall p k,watched p k ->X p k) /\Ycd watched scan u.
Theorem Yim7 {F}(cut:word 64)(initial scan last baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv(Carry:(word 64->N->Prop)->state 64 F->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydf u bs tx buf arr msg owns X/\Carry X u) /\YbG u msg) /\YmW baseline u tx wanted/\Yj4 scan u tx in(forall X u v,Yl v=Yl u ->Carry X u ->Carry X v) -> (forall X u v,memaddrs v=memaddrs u ->be v=be u ->Ycd X u v ->Tables X u ->Tables X v ->Ydf u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yaf true)=FLOOKUP(globals u)(Yaf true) ->Yim4 cut u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbH scan ->Inv scan ->w2n bs<=w2n arr+128 ->(forall a,wanted a ->Yfd owns lo bs arr buf a) -> (forall inner x s X key slot,reached YbH scan Ygz inner ->Inv inner ->reached Ygz inner Yh0 x ->Inv x ->reached Yh0 x(Yh guestFn_add_storage_write)s ->Inv s ->Tables X s ->Carry X s ->Ydf s bs tx buf arr msg owns X ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Yca 32 X slot) -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached YbH scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->YnD s tx a) ->Inv t) ->evaluate(YbH,scan)=(Some(panSem.Return rv),last) ->Inv last.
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
destruct ProofBatch0112.Qc4n.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yap _ _ Checked(_,s)(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:Yim4 cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(Yim5 cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhai initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more(fun _=>False)M Base(reached_trans _ _ _ _ _ _ Root R)Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)A K I V Shape Q Qs O E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yu2 baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YJr scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps&sh&Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YhSh initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc4o.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yap _ _ Checked(_,s)(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:Yim4 cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(Yim5 cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhaj initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more(fun _=>False)M Root R Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yu2 baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YJr scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yl last)last(eq_sym(Id last))).
exact(YhSj initial scan Inv(proj1 M)Root Calls scan last _(reached_root _ _)Run Logic.I(Frames scan _(Id scan)AtStart)).
Qed.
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
Theorem Yim8(cut:word 64)(initial scan last baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv hp outer sources(wlo:N)(watched:word 64->N->Prop):let Carry:=fun X u=>YhC u hp sources X/\YlS u bs bo buf(Ydd sources) /\(YqN scan u bs tx sources/\mark_step scan u bs tx) /\(YbD scan msg ->Ymh u msg) /\Yim6 cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcM bentry bs ->YcM u bs) /\(Yoo bentry bs bo arr tx buf wlo u/\(forall a,YA tx 72 a ->memory u a=memory bentry a))in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydf u bs tx buf arr msg owns X/\Carry X u) /\YbG u msg) /\YmW baseline u tx wanted/\Yj4 scan u tx in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbH scan ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->Yfd owns lo bs arr buf a) ->YhW scan tx hp outer sources ->88<=w2n(YD bs) ->w2n bo+88<=w2n arr -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached YbH scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->YnD s tx a) ->Inv t) ->evaluate(YbH,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index Run.
refine(Yim7 cut initial scan last baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv Carry _ _ M Base Root Start Order Selected _ Index Run).
- intros X u v E(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YUH u v hp sources X E R)|split;[exact(YXO u v bs bo buf _ E P)|split;[exact(conj(Yhb2 scan u v bs tx sources E St)(YF2 scan u v bs tx Mark(YLC u v bs tx E)))|]]].
split;[intro Seed;exact(Yh3h u v msg E(Hdr Seed))|split;[exact(conj(Yim3 cut scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched E Payload) (conj Includes(fun p k a J C=>eq_trans(f_equal(fun z=>memory z a)E)(Past p k a J C))))|split;[intro I;exact(YnZ u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YNM u v bs tx buf arr E Q)|split;[exact(YqI u v bs _ E Rw)|split]].
+intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YgH5 u v hp sources X R D B W)|split].
+refine(YhSW u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row&Member&Width&Seg);exact(proj2(R row Member Width)b len Seg).
+assert(MarkV:mark_step scan v bs tx).
{ refine(YF2 scan u v bs tx Mark _).
exact(YiQL u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))W). }
split;[exact(conj(Yhb1 scan u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)MarkV)|].
split;[intro Seed;exact(Yh3k u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(conj(Effect scan sources watched Payload) (conj Includes(fun p k a J C=>eq_trans(W p k a(Includes p k J)C)(Past p k a J C))))|]].
split;[intro I;exact(Yhap u v bs tx msg fence first owns X(proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work))))W D B(Link I))|].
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
Import panLang.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
    Theorem Yim9(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YbH scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydf u bs tx buf arr msg owns X/\YhC u hp0 sources X/\YlS u bs bo buf(Ydd sources) /\(YqN scan u bs tx sources/\mark_step scan u bs tx) /\(YbD scan msg ->Ymh u msg) /\Yim6 cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcM bentry bs ->YcM u bs) /\(Yoo bentry bs bo arr tx buf wlo u/\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbG u msg) /\YmW baseline u tx wanted/\Yj4 scan u tx in FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YhW scan tx hp0 outer sources ->88<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YD bs) -> (forall s X,reached YbH scan(Yh guestFn_idx_start_storage)s ->Inv s ->Tables X s ->Ydf s bs tx buf arr msg owns X ->Yim6 cut scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->FLOOKUP(globals s)Ybt=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->YnD s tx addr) ->YUA start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YvB s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Tables(Yg0 s t X)t ->Ydf t bs tx buf arr msg owns(Yg0 s t X) ->YhC t hp0 sources(Yg0 s t X) ->Yim6 cut scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Yg0 s t X)sources watched) ->evaluate(YbH,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(Yim8 cut start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo watched M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _ Run).
intros vs p ls rt Look s t v Here E Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof Live as(((X&Ts&Work&Rows&G& (St&Mark) &Hdr&Cache&Link& ((Prot&Rws&Wy&W24) &TxS)) &Stable) &Obs&Snap).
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
assert(MarkT:mark_step scan t bs tx).
{ refine(YF2 scan s t bs tx Mark _).
exact(YiQK input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YvB s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room KeyAt S E ltac:(lia)). }
assert(StT:YqN scan t bs tx sources).
{ refine(Yhb0 scan s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:YbD scan msg ->Ymh t msg).
{ intro Seed.
refine(Yh11 s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0&oss&fss&wss&PtrR&_&_&_&_&_&MFR&FHR&_).
apply(Yh3j s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:YcM bentry bs ->YcM t bs).
{ intro InitialIndex.
pose proof(Yhar input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YvB s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _(Yg0 s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj(conj StT MarkT)(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(Yu2 baseline s t tx wanted Obs Observed)(YJr scan s t _ _ tx Snap E Outer))).
Qed.
End QUC.
Module QVD.
Import QeY Qau QCP.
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
Import QaC QGF QbpN Qew Qat QCr QfA QT Qag QbS Qan QJv Qah QgN QgI QAg QzB QQ Qa9 Qno Qai Qaf QJ Qcf8 QTH QUC QH5 QY QN Qar QG QB6 QnX Qay QwL QayP Qvp Qtr QwX QfD Qd2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem YimA(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YbH scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let wanted:=Ygt pl bo in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydf u bs tx buf arr msg owns X/\YhC u hp0 sources X/\YlS u bs bo buf(Ydd sources) /\(YqN scan u bs tx sources/\mark_step scan u bs tx) /\(YbD scan msg ->Ymh u msg) /\Yim6 cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcM bentry bs ->YcM u bs) /\(Yoo bentry bs bo arr tx buf wlo u/\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbG u msg) /\YmW baseline u tx wanted/\Yj4 scan u tx in FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YhW scan tx hp0 outer sources ->88<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YD bs) ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yal bs tx ->w2n(YD bs)+64<=w2n arr+128 ->YbD scan msg ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(YbH,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Nib SP PL Above Below Room Size Ord KeyBound Warm Time Run Cut.
refine(Yim9 cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv lower hp0 outer sources wlo watched D Sys At U Pair Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey _ Run Cut).
intros u X Hit Live Ts Work((L&ws&item&W&Data& (Band&FromMid) &High&Watch) &Inc&Past)KB ScanIx.
destruct Live as(((Y&_&_&_&Peers&_&Hdr&_&_& ((Prot&_) &_)) &_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as ToMid.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
destruct(YeMF start scan u(proj1 M)ToMid Hit)as(call0&addr&slot&_&_&_&Addr&_).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)YbH scan _ _(YJ _ _(proj1 M)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
split.
- refine(Yh13 start scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources(proj1 M)ToMid Hit ltac:(lia)Ts Prot _).
exact(Yilo cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item D Sys Site Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band Ord KeyBound High).
- intros t v RunIdx Post _ _.
destruct(Yim0 cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item v t watched D Sys Site Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band RunIdx High Post scan W FromMid Watch)as(Kept&New).
split;[exact New|split].
+intros p k0 J;left;exact(Inc p k0 J).
+intros p k0 a J C0;exact(eq_trans(Kept p k0 a J C0)(Past p k0 a J C0)).
Qed.
Theorem YimB(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YbH scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let wanted:=Ygt pl bo in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydf u bs tx buf arr msg owns X/\YhC u hp0 sources X/\YlS u bs bo buf(Ydd sources) /\(YqN scan u bs tx sources/\mark_step scan u bs tx) /\(YbD scan msg ->Ymh u msg) /\Y2k cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources/\(YcM bentry bs ->YcM u bs) /\(Yoo bentry bs bo arr tx buf wlo u/\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbG u msg) /\YmW baseline u tx wanted/\Yj4 scan u tx in FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YhW scan tx hp0 outer sources ->88<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YD bs) ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yal bs tx ->w2n(YD bs)+64<=w2n arr+128 ->YbD scan msg ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(YbH,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Nib SP PL Above Below Room Size Ord KeyBound Warm Time Run Cut.
pose proof(YimA cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo(fun _ _=>False)D Sys At U Pair Key)as Step.
assert(Start:Inv scan)by exact Entry.
destruct Start as(((X&Ts&Work&Rows&Peers&Marks&Hdr& (L&w&item&W&Data&Band&High) &Rest) &Sep) &Obs).
specialize(Step ltac:(split;[split;[exists X|exact Sep]|exact Obs];refine(conj Ts(conj Work(conj Rows(conj Peers(conj Marks(conj Hdr(conj _ Rest)))))));split;[|split;[intros p k0 J;contradiction|intros p k0 a J;contradiction]];split;[exact L|exists w,item];refine(conj W(conj Data(conj Band(conj High _))));split;[|split;[intros flag h r P N R b l c m J;contradiction|split;[intros b l c m J;contradiction|intros b l J;contradiction]]];destruct High as(_&Rt&_&hp&parts&records&zones&old&fresh&ix&H&B&C&D0&E&F1&G&I&J&K&L0&M&N1&O&P&Q&R& (Heat&_) &IX);split;[exact(Yet scan bs tx msg fence first _ _ Rt(fun _ _ A=>False_rect _ A))|exists hp,parts,records,zones,old,fresh,ix];do 17(split;[assumption|]);split;[split;[exact Heat|intros p l A;contradiction]|exact IX])Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Nib SP PL Above Below Room Size Ord KeyBound Warm Time Run Cut).
destruct Step as(((Y&Ty&Wy&Ry&Py&My&Hy& ((Ly&wy&next&World&Dy&By&HighY&_) &_) &RestY) &SepY) &ObsY).
split;[split;[exists Y|exact SepY]|exact ObsY].
refine(conj Ty(conj Wy(conj Ry(conj Py(conj My(conj Hy(conj _ RestY))))))).
split;[exact Ly|exists wy,next;exact(conj World(conj Dy(conj By HighY)))].
Qed.
End QVD.
Module QXA.
Import QCP Qab.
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
Import QaC QGF Qew Qat QCr QfA QT QbS Qan QJv QgN QgI QAg QzB Qa9 Qno Qai QJ QH5 QN Qar QG QB6 Qay QwL Qvp Qtr QwX QfD Qd2 QVD QGZ Qcel Qqb.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem YimC input ctxt s0 k sys scan last final ws baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YbH scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let cut:=YdB arr in let wanted:=Ygt pl bo in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydf u bs tx buf arr msg owns X/\YhC u hp0 sources X/\YlS u bs bo buf(Ydd sources) /\(YqN scan u bs tx sources/\mark_step scan u bs tx) /\(YbD scan msg ->Ymh u msg) /\Y2k cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources/\(YcM bentry bs ->YcM u bs) /\(Yoo bentry bs bo arr tx buf wlo u/\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbG u msg) /\YmW baseline u tx wanted/\Yj4 scan u tx in FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->Inv scan ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YhW scan tx hp0 outer sources ->Yal bs tx ->w2n(YD bs)+52<=w2n bo ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YbD scan msg ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(YbH,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->Yl final=Yl last ->Inv last/\exists next,Yhy final ws bs(n2w 88)cut(fun p k=>YU p k packet 96)next.
Proof.
intros D start Sys At U Pair cut wanted owns Tables Inv Key Entry Floor BoArr ArrBuf BufTx Al Selected Directory Ord KeyBo Nib SP PL Room Size Warm Time Run Cut W Exit.
pose proof Ord as(BsKey&_).
assert(Min:sourceBase<=w2n bs/\88<=w2n pl).
{ unfold sourceBase;change(w2n YG)with 2701132496 in SP;lia. }
assert(End:w2n cut+176=w2n arr+128)by(apply Y9V;lia).
pose proof(YimB cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo D Sys At U Pair Key Entry ltac:(lia)Floor(proj1 Min)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)ltac:(lia)BufTx Al Selected Directory ltac:(lia)KeyBo BoArr ArrBuf BsKey Nib SP PL ltac:(lia)ltac:(lia)Room Size Ord ltac:(lia)Warm Time Run Cut)as Done.
split;[exact Done|].
destruct Done as(((X&Ts&_&_&_&_&_& (Low&w&item&W0&Data& (Band&_) &_) &_) &_) &_).
rewrite W in W0;injection W0 as<-.
pose proof(proj1(proj1 Ts))as(h&_&_&_&_&_&_&_&TF&FM&_).
pose proof(YQN last final ws bs pl cut X item Low Exit Data)as Post.
exists item;refine(Yikz final ws bs(n2w 88)cut item buf tx packet ltac:(lia)_).
destruct Post as(Start&Place&Slot&Width&Header&Ready&Loc&_).
split;[change(w2n(n2w 88:word 64))with 88;lia|].
refine(conj Place(conj Slot(conj Width(conj Header(conj Ready(conj _ Band)))))).
intros p len J;specialize(Loc p len J);change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QXA.
Module QVY.
Import QCP.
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
Import QaC Qqb QUd QGF Qew Qat QCr QfA QT QbS Qan QJv QgN QgI QAg QzB Qa9 Qno Qai QJ Qab QGZ QB6 QXA QH5 QaQ QN Qar QG Qay QwL Qvp Qtr QwX QfD Qd2 QSQ QJo QPb Qbk QbA Qcv Qau QZ QaT Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Lemma YimD {F}(s:state 64 F)bs tx msg fence first bo buf dir(owns X:word 64->N->Prop):YZ s bs tx msg fence first(fun b n=>owns b n \/X b n) ->YOl s dir tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx -> (forall p k,X p k ->w2n fence<=w2n p) ->YlS s bs bo buf X.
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
  Theorem YimE input ctxt s0 k sys scan last final ws(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YbH scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let cut:=YdB arr in let wanted:=Ygt pl bo in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydf u bs tx buf arr msg owns X/\YhC u hp0 sources X/\YlS u bs bo buf(Ydd sources) /\(YqN scan u bs tx sources/\mark_step scan u bs tx) /\(YbD scan msg ->Ymh u msg) /\Y2k cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources/\(YcM bentry bs ->YcM u bs) /\(Yoo bentry bs bo arr tx buf wlo u/\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbG u msg) /\YmW scan u tx wanted/\Yj4 scan u tx in FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->forall reserve X,YqM reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydf scan bs tx buf arr msg owns X ->YhC scan hp0 sources X ->YZ scan bs tx msg fence first(fun b n=>owns b n \/Ydd sources b n) -> (forall p k,Ydd sources p k ->w2n fence<=w2n p) ->Y2k cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources -> (YcM bentry bs ->YcM scan bs) ->Yoo bentry bs bo arr tx buf wlo scan -> (forall a,YA tx 72 a ->memory scan a=memory bentry a) ->YbG scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YhW scan tx hp0 outer sources ->Yal bs tx ->w2n(YD bs)+52<=w2n bo ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YbD scan msg ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(YbH,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->Yl final=Yl last ->Inv last/\exists next,Yhy final ws bs(n2w 88)cut(fun p k=>YU p k packet 96)next.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X(Reg&Window&Sep&Read&Cover)Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Time Run Cut Name Exit.
pose proof(YiQQ scan dir buf tx reserve Window)as Span.
assert(HeadFloor:Y2y scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd(Yq ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(YimD scan bs tx msg fence first bo buf dir owns(Ydd sources)Rt Span Before Hi Above)as Peers.
pose proof(Yhb3 scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:YbD scan msg ->Ymh scan msg).
{ destruct Rt as(h&os&fs&ws0&_&_&_&_&Bound&FM&_).
exact(Yh3i scan msg dir tx Span ltac:(lia)). }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj(conj St(YLC scan scan bs tx eq_refl))(conj Hdr(conj Payload(conj Link(conj Carry Tx))))))))).
- exact(conj(YE0 scan scan tx wanted eq_refl)(YTi scan tx)). }
exact(YimC input ctxt s0 k sys scan last final ws scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo D Sys Path U P Key Initial Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Time Run Cut Name Exit).
Qed.
End QVY.
Module QRC.
Import Qda QCP QyE QZ Qaa Qar QNn.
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
Import QaC QhU QcC Qqb QyE Qb7 Qew Qat QfA QT Qag QU QbS Quw Qan QJv QgN QgI QAg QJo Qey Qa9 Qno QcR Qai Qaf QJ Qb0 Qab Qqx QeG QD6 QrH QA8 QGZ QBi QB6 QVY QCv QY QN Qar Qau QG Qay QwL QzN Qvp Qtr QfD Quu QcA QbT Qae Qd2 QIg QCx QzB QCr QwX QH5.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem YimF input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM(YdI(YdB arr)item)u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->YjC b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya5 start ws ->YbD b msg ->Yl b=Yl en ->Ykj en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->YlZ bs arr tx packet q/\Yiq bs buf q) ->Ylv en dir ->Yaz en ws item ->YlD tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yoc en dir tx ->96<=w2n stop-w2n packet ->Yoe tailfin en tx packet ->YCS item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->evaluate(Ybp,b)=(None,final) ->let High:=YdI(YdB arr)item in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yba en ->FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Ygt pl bo a ->Yfd owns lo bs arr buf a) ->exists mid,reached Ybp b YbH mid/\ prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first/\ Yj mid bs 32=Yj b bs 32/\account_snapshot b mid bs tx/\ Yhy mid ws bs pl(YdB arr) (YdI(YdB arr)item)item/\ exists X,(forall p k,seed p k ->X p k) /\Reg mid X/\Ydf mid bs tx buf arr msg owns X/\ exists hp0 outer sources hp old fresh warm,Yn tailfin hp0/\YhW tailfin tx hp0 outer sources/\ YhC tailfin hp0 sources(Ydd sources) /\ (forall w q,Yaz en w q ->Yau(Ydd sources)q) /\ (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) /\ (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) /\ YgV tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\ (forall row,List.In row sources ->Yav row=32 ->Yau(YHd(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row) /\ YhW mid tx hp0 outer sources/\ ((forall row,List.In row sources ->Yav row=32 ->w2n packet+96<=w2n(Yq row)) /\ exists last rv,evaluate(YbH,mid)=(Some(panSem.Return rv),last) /\ Yl final=Yl last/\clock final=clock last/\ (YcM b bs ->YcM last bs) /\ Yoo b bs bo arr tx buf lo last/\ (forall a,YA tx 72 a ->memory last a=memory b a) /\ (YqN mid last bs tx sources/\mark_step mid last bs tx) /\ Yj4 mid last tx/\ (exists Z,YkK last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\ Ydf last bs tx buf arr msg owns Z/\YhC last hp0 sources Z/\ YlS last bs bo buf(Ydd sources) /\ Y2k(YdB arr)mid last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources) /\ exists next,Yhy final ws bs(n2w 88) (YdB arr) (fun p k=>YU p k packet 96)next).
Proof.
intros owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run High.
intros RootSys ToEn Key Time Input Sponge DirFloor Words.
assert(HighSeed:forall p k,High p k ->seed p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YeAA b final CodeB Run)as(first_head&mid&_&_&_&Site&_).
exists mid;split;[exact Site|].
destruct(history_account_scan input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin seed D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run Site)as(Transport&StableB&_&SepMid&_&Link&Carry&Tx& (last&rv&Eval&Exit&Clock) &KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
split;[exact Transport|].
split.
{ unfold Yj;apply KeepBlock;right;unfold YA.
rewrite Yo by(pose proof(w2n_lt buf);lia);lia. }
split;[exact StableB|split;[exact MidData|]].
exists X;refine(conj Ext(conj RegX(conj WorkX _))).
exists h0,outer,sources,hp,old,fresh,warm.
refine(conj Ptr(conj Dir(conj Rows(conj Peer(conj Floor(conj Pair(conj Look(conj Sep(conj Directory _))))))))).
destruct Use as(Above&Use);split;[exact Above|].
destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Ydd sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(YnM tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)Ybp b _ _(YJ _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
destruct(YimE input ctxt s0 fuel sys mid last final ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower h0 outer sources lo D RootSys(reached_trans _ _ _ _ _ _ ToEn(reached_trans _ _ _ _ _ _ Build Site))U P Key(YdI(YdB arr)item)X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align Words Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Time Eval ltac:(lia)Name Exit)as((((Z&Post&WorkZ&RowsZ&Geo&St&_&PayloadZ&LinkZ&CarryZ&TxZ) &_) &_&Snap) &Data).
exists last,rv;do 8(split;[assumption|]).
split;[exists Z;exact(conj Post(conj WorkZ(conj RowsZ(conj Geo PayloadZ))))|exact Data].
Qed.
End QRC.
Module QWD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qat Qab QA8 QcXw Qau Qae Qc5c.
Open Scope N_scope.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QBi QNn QrH QGZ Qo5 QcC Qar Qcy.
Lemma YimG(t en b:S)bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws:YCS item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->Yl b=Yl en ->Yaz en ws item ->YlD t en bs pl rows n bo arr tx log buf msg fence first packet stop ->YlZ bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->forall p len,seed p len ->88<=w2n p/\24<=len/\(forall hp,Yn b hp ->w2n p+len<=w2n hp) /\ w2n arr+128<=w2n p/\YU p len packet 96/\ (w2n p+len<=w2n tx \/w2n packet+96<=w2n p).
Proof.
intros(h&outer&src&hp&old&fresh&warm&Parts&Ptr&_&Rows&_&_&_&_&Both)Frame Live(_&_&_&_&Keys)Bands Arr Bs Tx Order p len Part.
assert(Top:forall q,Yn b q ->q=h).
{ intros q H;change(Yn(Yl b)q)in H;rewrite Frame in H.
unfold Yn in H,Ptr;rewrite Keys in H by(cbn;tauto);rewrite Ptr in H;now injection H. }
destruct(proj1(Parts p len)Part)as[(Seg&Low)|Source].
- pose proof(Y9V arr Arr)as Cut.
destruct Live as(q&H&_&_&_&_&_&_&_&Ready).
pose proof(YJa en q item p len(YaQ en q item Ready)Seg)as(_&Wide&Fit).
assert(E:q=h)by(apply Top;change(Yn(Yl b)q);now rewrite Frame).
pose proof(Bands p len Seg)as Range.
split;[lia|split;[exact Wide|split]].
+intros top At;rewrite(Top top At),<-E;exact Fit.
+unfold YU;lia.
- pose proof(YhTq t h src _ Rows Ptr p len Source)as(Start&Wide&Fit).
destruct Source as(r&I&W&J).
pose proof(YJa t h r p len(proj1(Rows r I W))J).
pose proof(proj1(Both r I W)).
refine(conj Start(conj Wide(conj _ _))).
+intros top At;rewrite(Top top At);exact(Fit h Ptr).
+unfold YU;lia.
Qed.
End QWD.
Module QVE.
Import Qar QqH QwL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import Parameters.
Import QNn Qm9 QA8 QcC Qo5 QxP QkZ Qeh QrE QQl QEE QtO Qau QJ Qab.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YimH(t en b:S)bs pl rows n bo arr tx log buf msg fence first(packet:word 64)dir seed item ws:YCS item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->Yl b=Yl en ->Yaz en ws item ->YLn en dir ->Yoc en dir tx ->w2n tx<=w2n packet ->forall hp parts c k,YU4 b hp dir 20 24 parts c k ->forall p len,seed p len ->YU c k p len.
Proof.
intros(h&outer&src&top0&old&fresh&warm&Parts&_&_&Rows&_&_&_&_&Both)Frame Live(top&ps&rs&zs&ix&Dir&_&_&Gap) ((bound&other&recs&zones&Catalog&Limit&_) &_)Low hp pieces c k Piece p len InSeed.
pose proof(f_equal(@memory 64 _)Frame:memory b=memory en)as Same.
destruct(proj1(Parts p len)InSeed)as[(Seg&_)|(r&I&W&J)].
- refine(Gap ws item Live c k(or_introl _)p len Seg).
refine(YwD en b top hp dir ps pieces rs zs Dir _ c k(or_introl Piece)).
intros;now rewrite Same.
- assert(Read:YeE en bound dir other recs zones c k).
{ refine(YwD en b bound hp dir other pieces recs zones Catalog _ c k(or_introl Piece)).
intros;now rewrite Same. }
pose proof(Limit c k Read);pose proof(proj1(Both r I W)).
pose proof(YJa t h r p len(proj1(Rows r I W))J).
left;lia.
Qed.
Lemma YimI(s:S)hp dir registry R X(seed:word 64->N->Prop):YjD s hp dir registry R X -> (forall parts c k,YU4 s hp dir 20 24 parts c k ->forall p len,seed p len ->YU c k p len) ->YjD s hp dir registry R(fun p len=>X p len \/seed p len).
Proof.
intros(Name&Low&A)Clear.
destruct(YKo _ _ _ _ _ A)as(ks&ns&ord&half&AT).
refine(conj Name(conj Low(Y4L _ _ _ _ _ ks ns ord half _))).
refine(Y85 s s hp hp dir _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)_(fun _ V=>V)).
apply YeLO;intros p len Own c k Seg.
pose proof(YXD s hp dir _ _ ks ns ord half c k AT Seg)as Piece.
destruct Own as[Private|[[Old|New]|Member]].
- exact(YKn _ _ _ _ _ _ _ _ _ _ A Piece(or_introl Private)).
- exact(YKn _ _ _ _ _ _ _ _ _ _ A Piece(or_intror(or_introl Old))).
- exact(Clear _ c k Piece p len New).
- exact(YKn _ _ _ _ _ _ _ _ _ _ A Piece(or_intror(or_intror Member))).
Qed.
Lemma YimJ(s origin:S)hp registry R packet X seed:Yfi X origin s hp registry R packet ->YeKg seed hp registry R ->Yfi(fun p len=>X p len \/seed p len)s s hp registry R packet.
Proof.
intros((Group&Old&_) &Regions)New.
refine(conj(conj Group(conj _(fun _ _ _ _ _=>eq_refl)))Regions).
intros p len[O|Nw];[exact(Old p len O)|exact(New p len Nw)].
Qed.
Lemma YimK(s:S)bs tx buf arr msg owns X(seed:word 64->N->Prop):Ydf s bs tx buf arr msg owns X ->Ydf s bs tx buf arr msg owns(fun p len=>X p len \/seed p len).
Proof.
intros((K&Mark) &B&L&I&Look).
refine(conj(conj(or_introl K)_) (conj(or_introl B)(conj(or_introl L)(conj _ _)))).
- intros h r H R A p len P;left;exact(Mark h r H R A p len P).
- intros h r H R A p len P;left;exact(I h r H R A p len P).
- intros h old fresh warm H Bl Tx Msg G a C.
destruct(Look h old fresh warm H Bl Tx Msg G a C)as(p&len&Part&At).
exists p,len;exact(conj(or_introl Part)At).
Qed.
End QVE.
Module QXq.
Import Qar QqH QwL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import Parameters.
Import QNn Qm9 QA8 QcC QkZ QtO Qau QJ Qab QWD QVE QBi QrH Qk3 QFs QAj QbW QQf QDm QSQ QJo QGZ QyE QV7 QdS.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YimL(t en b:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws:YCS item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->Yl b=Yl en ->Yaz en ws item ->YlD t en bs pl rows n bo arr tx log buf msg fence first packet stop ->YlZ bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->YLn en dir ->Yoc en dir tx ->Yyd b dir buf tx(YdI(YdB arr)item) ->YsU b bs ->Yb6 b tx ->named_storage_index_covered b X ->Ydf b bs tx buf arr msg owns X ->YdW b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=> (exists origin registry regions,Yfi X origin b hp registry regions packet/\YjD b hp dir registry regions X/\ Ylr registry regions records zones/\ forall p len,seed p len -> (forall c k,regions c k ->YU p len c k) /\ forall ad r,registry ad r -> (forall c k,YV r c k ->YU p len c k) /\YU p len ad 24) /\ exists ix,FLOOKUP(globals b)(Yaf true)=Some(ValWord(Yq ix)) /\ Yav ix=60/\Yrt b hp parts records zones ix) ->exists Y,(forall p k,seed p k ->Y p k) /\ YqM(YdI(YdB arr)item)b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y/\ Ydf b bs tx buf arr msg owns Y.
Proof.
intros Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Span Sep Name Index Work(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q& (Heat& (origin&registry&regions&Group&Accounts&Private&Away) &Named) &IX).
pose proof(YhUw b bs tx msg fence first owns tx Runtime Name(N.le_refl _))as ReadBound.
exists(fun p len=>X p len \/seed p len).
refine(conj(fun _ _ H0=>or_intror H0) (conj _(YimK b bs tx buf arr msg owns X seed Work))).
refine(conj _(conj Span(conj Sep(conj ReadBound _)))).
2:{ intros h r H0 Key R p len Part;left;exact(Index h r H0 Key R p len Part). }
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists b,registry,regions;refine(conj(YimJ b origin hp registry regions packet X seed Group _) (conj _ Private)).
- intros p len Part.
destruct(YimG t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(Low&Width&Bound&_).
exact(conj Low(conj Width(conj(Bound hp A)(Away p len Part)))).
- exact(YimI b hp dir registry regions X seed Accounts(YimH t en b bs pl rows n bo arr tx log buf msg fence first packet dir seed item ws Seed Frame Live Cache Limits Order hp)).
Qed.
End QXq.
Module QXr.
Import Base.
Import words.
Import panSem.
Import QaQ QZ Qau QbA Qcv Qcy QaT Qar Qae Qbk QE1.
Open Scope N_scope.
Import finite_map.
Import QaL QSQ QzN QQf QbW QBz Qa7 QQm.
  Lemma YimM {F}(s:state 64 F)bs tx msg fence first owns buf arr:YZ s bs tx msg fence first owns ->YjC s bs tx buf arr ->YzG s ->YsU s bs/\ forall hp ix,Yn s hp ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq ix)) ->YaC s hp ix ->forall b len,YV ix b len ->YU b len buf 64.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_)Prot Pair.
assert(R:forall r,List.In r(old++fresh) ->Ybj s top r).
{ intros r J;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl J)))). }
split.
- split;[exact Pair|].
intros hp ix row P Name Si Ready Eq.
unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
destruct(Ybo s bs _ _ YaJ Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&ListEq& (_&Field) &_).
change(Yj s bs 72=Word(Yq q))in Field.
change(Yq row=theWord(Yj s bs 72))in Eq;rewrite Field in Eq;cbn in Eq.
assert(Member:List.In q(old++fresh))by(apply in_or_app;left;rewrite ListEq;apply in_elt).
assert(row=q)by(exact(Ya8 s top top row q(YaQ s top row Ready)(R q Member)Eq)).
subst row;intros b len c k B C.
exact(proj1(proj2(Prot top old fresh ix Ptr Bl Tr R Name Si))b len c k(or_intror(or_intror(ex_intro _ q(conj Member B))))C).
- intros hp ix P Name Si b len Seg.
unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
destruct(proj2(proj2(Prot top old fresh ix Ptr Bl Tr R Name Si))buf 64 b len(conj eq_refl eq_refl)Seg);[now right|now left].
Qed.
  Theorem YimN {F}(prior s:state 64 F)bs tx msg fence first owns buf arr dir(keep:word 64->N->Prop):YZ s bs tx msg fence first owns ->YjC s bs tx buf arr ->YzG s ->YrB prior s -> (forall h,Yn prior h ->w2n h<=w2n tx) -> (forall h ix,Yn prior h ->FLOOKUP(globals prior)(Yaf true)=Some(ValWord(Yq ix)) ->YaC prior h ix ->w2n dir<=w2n(Yq ix) /\ Yau(fun p k=>keep p k/\w2n p<w2n h)ix) ->Yyd s dir buf tx keep/\YsU s bs.
Proof.
intros Rt Prot Pair Origin Limit Old.
destruct(YimM s bs tx msg fence first owns buf arr Rt Prot Pair)as(Sep&Buf).
split;[|exact Sep].
intros hp ix H N I b len Seg.
destruct(Origin hp ix H N I)as(h&P&G&R).
destruct(Old h ix P G R)as(Low&Away).
pose proof(Yue prior h ix b len(YaQ prior h ix R)Seg).
destruct R as(Base&Width&Wide&Live).
pose proof(YhH _ _ _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
specialize(Limit h P).
unfold YiQO;split;[lia|split;[lia|split;[exact(Buf hp ix H N I b len Seg)|]]].
intros p k K;destruct(N.lt_ge_cases(w2n p)(w2n h))as[Earlier|Later];[|left;lia].
destruct(Away p k b len(conj K Earlier)Seg);[now right|now left].
Qed.
End QXr.
Module QQy.
Import Qar QqH QwL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import Parameters.
Import QNn Qm9 QA8 QcC Qo5 QkZ QtO Qau Qae QJ Qab QWD QVE QBi QrH Qk3 QFs QAj QbW QDm QJo QGZ QyE QdS.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXq QXr QzN QBz Qa7 QE1.
  Definition Ymc(tx:word 64)prev(p:word 64)len:=88<=w2n p/\16<=len/\w2n p+len<=w2n tx/\ forall c k,YV prev c k ->YU p len c k.
Lemma YimO(t en:S)bs pl rows n bo arr tx log buf msg fence first(packet:word 64)seed item prev:YCS item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->YoX tx prev item ->forall p len,seed p len ->forall c k,Ymc tx prev c k ->YU p len c k.
Proof.
intros(h&outer&src&hp&old&fresh&warm&Parts&Ptr&_&Rows&_&Floor&_)Step p len Part c k(L&W&End&Clear).
destruct(proj1(Parts p len)Part)as[(Seg&_)|(r&I&Width&Seg)].
- destruct(Step c k L W End Clear p len Seg);[now right|now left].
- pose proof(YJa t h r p len(proj1(Rows r I Width))Seg).
specialize(Floor r I);right;lia.
Qed.
Theorem YimP(sys t en b:S)prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws:YCS item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->Yl b=Yl en ->Yaz en ws item ->YlD t en bs pl rows n bo arr tx log buf msg fence first packet stop ->YlZ bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->YLn en dir ->Yoc en dir tx ->Yaz sys v prev -> (forall w0 i w q,Yaz sys w0 i ->Yaz en w q ->YoX tx i q) ->YjC b bs tx buf arr ->YzG b ->YrB sys b ->(forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yaf true)=Some(ValWord(Yq ix)) ->YaC sys h ix ->w2n dir<=w2n(Yq ix) /\Yau(YV ix)prev) ->Yb6 b tx ->named_storage_index_covered b X ->Ydf b bs tx buf arr msg owns X ->YdW b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=> (exists origin registry regions,Yfi X origin b hp registry regions packet/\YjD b hp dir registry regions X/\ Ylr registry regions records zones/\ (forall c k,regions c k ->(c=packet/\ k=96) \/Ymc tx prev c k) /\ forall ad r,registry ad r -> (forall c k,YV r c k ->Ymc tx prev c k) /\Ymc tx prev ad 24) /\ exists ix,FLOOKUP(globals b)(Yaf true)=Some(ValWord(Yq ix)) /\ Yav ix=60/\Yrt b hp parts records zones ix) ->exists Y,(forall p k,seed p k ->Y p k) /\ YqM(YdI(YdB arr)item)b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y/\ Ydf b bs tx buf arr msg owns Y.
Proof.
intros Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits OldCache Reloc Prot Pair Origin Limit Old Name Index Work Input.
pose proof(Reloc v prev ws item OldCache Live)as Move.
destruct(YimN sys b bs tx msg fence first owns buf arr dir(YdI(YdB arr)item) (proj1 Input)Prot Pair Origin Limit)as(Window&Sep).
{ intros h ix H N R.
destruct(Old h ix H N R)as(Dir&Away).
split;[exact Dir|].
intros p k c len((Seg&_) &_)Part.
destruct R as(Base&W&Wide&Content).
destruct(YhH _ _ _ _ _ _ Content Base Wide c len Part)as(L&Size&End).
specialize(Limit h H).
destruct(Move c len L ltac:(lia)ltac:(lia) (fun q l J=>Away c len q l Part J)p k Seg);[now right|now left]. }
refine(YimL t en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Window Sep Name Index Work _).
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q& (Heat& (origin&registry&regions&Group&Accounts&Private&Earlier&Slots) &Named) &IX).
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists origin,registry,regions;refine(conj Group(conj Accounts(conj Private _))).
intros p len Part.
pose proof(YimO t en bs pl rows n bo arr tx log buf msg fence first packet seed item prev Seed Move p len Part)as Clear.
split.
- intros c k Z;destruct(Earlier c k Z)as[(-> & ->)|Pre];[|exact(Clear c k Pre)].
destruct(YimG t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(_&_&_&_&Apart&_).
exact Apart.
- intros ad r Member;destruct(Slots ad r Member)as(Segs&RecordRange).
split;[intros c k Z;exact(Clear c k(Segs c k Z))|exact(Clear ad 24 RecordRange)].
Qed.
End QQy.
Module QRy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import Parameters.
Import Qqb QqH QQy Qo5 Qar Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
  Theorem YimQ(s origin:S)hp registry regions out X ws bs pl msg prev(tx arr:word 64):Yfi X origin s hp registry regions out ->Yhy s ws bs pl msg X prev ->X(n2w 88)(w2n arr+128-88) ->w2n bs<=w2n arr ->w2n hp<=w2n tx -> (forall c k,regions c k ->Ymc tx prev c k) /\ forall ad r,registry ad r -> (forall c k,YV r c k ->Ymc tx prev c k) /\Ymc tx prev ad 24.
Proof.
intros(((Group&_) &Sep&_) &Bound&_) (_&_&_&_&_&_&Loc&High)Front Ord Hp.
assert(Clear:forall c k,88<=w2n c ->24<=k ->w2n c+k<=w2n hp -> (forall p len,X p len ->YU p len c k) ->Ymc tx prev c k).
{ intros c k L Wide End Apart.
unfold Ymc;split;[exact L|split;[lia|split;[lia|]]].
intros p len Part;destruct(Loc p len Part)as[(_&E)|After].
- specialize(Apart _ _ Front);unfold YU in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart;right;lia.
- destruct(Apart p len(High p len(conj Part After)));[now right|now left]. }
split.
- intros c k Z;destruct(Bound c k Z)as(L&W&End).
refine(Clear c k L W End _);intros p len Part.
destruct(Sep p len Part)as(_&_&_&A&_);exact(A c k Z).
- intros ad r Member.
destruct(Group ad r Member)as(_&_& (_& (Live&_) &_) &_&Low&Limit).
split.
+intros c k Seg.
destruct(YJa s hp r c k Live Seg)as(Start&Width&End).
pose proof(proj1 Live)as Base.
refine(Clear c k ltac:(unfold sourceBase in Base;lia)Width End _).
intros p len Part;destruct(Sep p len Part)as(_&_&_&_&Rows).
exact(proj1(Rows ad r Member)c k Seg).
+refine(Clear ad 24 Low(N.le_refl _)Limit _).
intros p len Part;destruct(Sep p len Part)as(_&_&_&_&Rows).
exact(proj2(Rows ad r Member)).
Qed.
End QRy.
Module QcfH.
Import QD6 Qda QCP QyE QZ Qar.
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
Import QaC QcC Qqb QyE Qb7 QbW Qew Qat QCr QfA QT QU QtO QbS Quw Qan QJv QgN QgI QAg QDm QzB Qey Qa9 Qno QcR Qai QqH QJ Qb0 Qab Qqx QeG QrH QRC QQy QA8 QGZ QRy Qu0 QNn QBi QB6 QCv QH5 Qo5 QJo Qk3 QN Qar Qau QG Qay QwL QAj QBz QzN Qvp Qtr QwX QfD Quu QcA QbT QE1 Qae QdS Qd2 QFs.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Theorem YimR input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM(YdI(YdB arr)item)u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->YjC b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya5 start ws ->YbD b msg ->Yl b=Yl en ->Ykj en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->YlZ bs arr tx packet q/\Yiq bs buf q) ->Ylv en dir ->Yaz en ws item ->YlD tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yoc en dir tx ->96<=w2n stop-w2n packet ->Yoe tailfin en tx packet ->YpC(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yaz sys v prev -> (forall w0 i w q,Yaz sys w0 i ->Yaz en w q ->YoX tx i q) ->YzG b ->YrB sys b ->(forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yaf true)=Some(ValWord(Yq ix)) ->YaC sys h ix ->w2n dir<=w2n(Yq ix) /\Yau(YV ix)prev) ->Yb6 b tx ->named_storage_index_covered b initialX ->Ydf b bs tx buf arr msg owns initialX ->YdW b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=> (exists origin registry regions,Yfi initialX origin b hp registry regions packet/\YjD b hp dir registry regions initialX/\ Ylr registry regions records zones/\ exists(last:state 64 HostMemory.HostMemory)prior hp0 oldRegions oldPacket oldX oldWS oldMsg oldPl,Yfi oldX prior last hp0 registry oldRegions oldPacket/\ Yhy last oldWS bs oldPl oldMsg oldX prev/\ oldX(n2w 88)(w2n arr+128-88) /\w2n hp0<=w2n tx/\ forall c k,regions c k ->(c=packet/\k=96) \/oldRegions c k) /\ exists ix,FLOOKUP(globals b)(Yaf true)=Some(ValWord(Yq ix)) /\ Yav ix=60/\Yrt b hp parts records zones ix) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->evaluate(Ybp,b)=(None,final) ->let High:=YdI(YdB arr)item in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yba en ->FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Ygt pl bo a ->Yfd owns lo bs arr buf a) ->exists seed,YCS item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first/\ exists mid,reached Ybp b YbH mid/\ prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first/\ Yj mid bs 32=Yj b bs 32/\account_snapshot b mid bs tx/\ Yhy mid ws bs pl(YdB arr) (YdI(YdB arr)item)item/\ exists X,(forall p k,seed p k ->X p k) /\Reg mid X/\Ydf mid bs tx buf arr msg owns X/\ exists hp0 outer sources hp old fresh warm,Yn tailfin hp0/\YhW tailfin tx hp0 outer sources/\ YhC tailfin hp0 sources(Ydd sources) /\ (forall w q,Yaz en w q ->Yau(Ydd sources)q) /\ (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) /\ (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) /\ YgV tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\ (forall row,List.In row sources ->Yav row=32 ->Yau(YHd(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row) /\ YhW mid tx hp0 outer sources/\ ((forall row,List.In row sources ->Yav row=32 ->w2n packet+96<=w2n(Yq row)) /\ exists last rv,evaluate(YbH,mid)=(Some(panSem.Return rv),last) /\ Yl final=Yl last/\clock final=clock last/\ (YcM b bs ->YcM last bs) /\ Yoo b bs bo arr tx buf lo last/\ (forall a,YA tx 72 a ->memory last a=memory b a) /\ (YqN mid last bs tx sources/\mark_step mid last bs tx) /\ Yj4 mid last tx/\ (exists Z,YkK last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\ Ydf last bs tx buf arr msg owns Z/\YhC last hp0 sources Z/\ YlS last bs bo buf(Ydd sources) /\ Y2k(YdB arr)mid last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources) /\ exists next,Yhy final ws bs(n2w 88) (YdB arr) (fun p k=>YU p k packet 96)next).
Proof.
intros owns Reg D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run High.
intros RootSys ToEn Key Time InputOrder Sponge DirFloor Words.
destruct(YT0 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
exists seed;split;[exact Seed|].
refine(YimF input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg _ KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Run RootSys ToEn Key Time InputOrder Sponge DirFloor Words).
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
refine(YimP sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns initialX seed item ws Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)Order ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace _).
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&E&F1&G&H&J&K&M&N1&O&Q&R&T&V&W& (Heat& (origin&registry&regions&Group&Accounts&Private&last&prior&hp0&oldRegions&oldPacket&oldX&oldWS&oldMsg&oldPl&PrevGroup&Data&Front&Hp&Sub) &Named) &IX).
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists origin,registry,regions;refine(conj Group(conj Accounts(conj Private _))).
destruct(YimQ last prior hp0 registry oldRegions oldPacket oldX oldWS bs oldPl oldMsg prev tx arr PrevGroup Data Front Order Hp)as(Earlier&Slots).
split;[|exact Slots].
intros c k Z;destruct(Sub c k Z)as[Packet|OldRegion];[now left|right;exact(Earlier c k OldRegion)].
Qed.
End QcfH.
Module Q6M.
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
Import QaC Qbk Qat QCr QZ QT QbS QwS Qbh QB6 QN Qau Qay QwL Qtr Quu QdS.
Open Scope N_scope.
Import QVX QWK QaT Qar QZ Qau QwS Qtr Qlr QGZ QyE QQ QG QJ Qvp QdS Qab Qa7 QN QT.
Import HostMemory.
Import Q5x QzB QwX Qc4c QKm Qaa QH5 Qqb QJv Qcel.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YimS(initial b mid last final:S)ws bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X lo:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->Yb6 b tx ->FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->Yl final=Yl last ->Yoo b bs bo arr tx buf lo last -> (forall a,YA tx 72 a ->memory last a=memory b a) ->YhW mid tx hp0 outer sources ->Yj4 mid last tx ->YqN mid last bs tx sources -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) ->YkK last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydf last bs tx buf arr msg owns X ->YhC last hp0 sources X ->YlS last bs bo buf(Ydd sources) ->Y2k(YdB arr)mid last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->exists next,Yhy final ws bs(n2w 88) (YdB arr) (fun p k=>YU p k packet 96)next/\ Yil0 mid ws bs pl(YdB arr)tx next/\ forall(s z prev:S)ret h0 previous prior oldTx oldOwn,Yl s=Yl final ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yh1 prev h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->YtX prev h0 bs tx previous prior ->Yj s bs 32=Yj prev bs 32 ->memaddrs s=memaddrs prev ->be s=be prev -> (forall br,List.In br previous ->Yj prev bs 32=panSem.Word(Yq br) ->Ycd(YV br)prev s) -> (forall q,List.In q prior ->Yav q=32 ->YaC prev h0 q ->YAu prev bs(Yq q) ->Ycd(YV q)prev s) -> (forall q,List.In q prior ->YaC prev h0 q ->Yau(YdI(YdB arr)next)q) -> (forall h old,List.Forall2(YaU s bs)(block_rows++[YaJ])old -> (forall r,List.In r old ->YaC s h r) ->forall r,List.In r old ->forall b k,YV r b k ->Yiks h0 previous oldOwn b k) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists w h finalRows peers R,R(n2w 88:word 64)(w2n bs+80-88) /\ (forall c k,YdI(YdB arr)next c k ->R c k) /\ Ycd R s z/\Yl w=Yl z/\Yh1 w h R bs tx arr finalRows peers.
Proof.
intros owns M Order Front Small Before Fit K L T Packet Fields Name Exit(_&Rows&_)Tx Directory Snap St Floor Pair Loop Work R Peers(Min&w&item&W&Data& (Band&FromMid) &High).
rewrite Name in W;injection W as<-.
exists item;split.
- pose proof(YQN last final ws bs pl(YdB arr)X item Min Exit Data)as Post.
refine(Yikz final ws bs(n2w 88) (YdB arr)item buf tx packet Packet _).
destruct Post as(Start&Place&Slot&Width&Header&Ready&Loc&_).
split;[change(w2n(n2w 88:word 64))with 88;lia|].
refine(conj Place(conj Slot(conj Width(conj Header(conj Ready(conj _ Band)))))).
intros p len J;specialize(Loc p len J);change(w2n(n2w 88:word 64))with 88;lia.
- split;[exact FromMid|].
intros s z prev ret h0 previous prior oldTx oldOwn En At Prev Prefix Limit Registry Field Dom Byte Outer Targets Cache Blocks Run.
pose proof(eq_trans En Exit)as E.
pose proof(Y5o last s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as Post.
pose proof(proj1(proj1 Post))as(hp&os&fs&warm&_&_&_&_&TF&_&_&_&_&Ts&_).
assert(FieldsE:Yb6 s tx).
{ apply(Yh7 b s tx Fields).
intros spec I;pose proof(YC9 spec I).
transitivity(Yj last tx(record_offset spec));[exact(f_equal(fun x=>Yj x tx(record_offset spec))E)|].
unfold Yj;apply Tx;unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia. }
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
destruct High as(Apart&Runtime&_).
refine(Yiku initial mid s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X item prev h0 previous prior oldTx oldOwn M At Prev Prefix Limit Registry Field Dom Byte Outer Targets Cache Blocks(YL4 mid s tx hp0 outer sources Directory(YEv mid last s tx E Snap)Ts) (proj1 Post)(YxT last s bs tx buf arr msg owns X E Work) (Yhb2 mid last s bs tx sources E St)(YXO last s bs bo buf _ E Peers)Order Front Small Before Fit OB OT K L T(YqI last s bs _ E Rows)FieldsE(YUH last s hp0 sources X E R)Floor Pair(YvA last s bs tx msg fence first _ E Runtime)_ Run).
intros r I Width p k c len Hi Seg.
destruct(proj1(Apart p k Hi)c len(or_introl(ex_intro _ r(conj I(conj Width Seg)))))as[A|B];[now right|now left].
Qed.
End Q6M.
Module QcfI.
Import QD6 QCP QEd QB6 QfA.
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
Import QaC QcC Qqb QyE Qb7 QbW Qew Qat QfA QT QU QtO QbS Qan QgI QAg QDm Qa9 Qno QcR Qai QqH QJ Qb0 Qab Qqx QeG QrH QA8 QGZ Qu0 QBi QB6 QCv Qo5 Qk3 QN Qar Qau QG Qay QwL QAj QBz QzN QfD Quu QcA QbT QE1 Qae QdS Qd2 QFs QcfH Q6M QVX QWK Q5x QhU Qag Qaf QY Qah QQ Qbh QZ QwS Qlr QaT Qbk.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem YimT input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->YjC b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya5 start ws ->YbD b msg ->Yl b=Yl en ->Ykj en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->YlZ bs arr tx packet q/\Yiq bs buf q) ->Ylv en dir ->Yaz en ws item ->YlD tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yoc en dir tx ->96<=w2n stop-w2n packet ->Yoe tailfin en tx packet ->YpC(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yaz sys v prev -> (forall w0 i w q,Yaz sys w0 i ->Yaz en w q ->YoX tx i q) ->YzG b ->YrB sys b ->(forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yaf true)=Some(ValWord(Yq ix)) ->YaC sys h ix ->w2n dir<=w2n(Yq ix) /\Yau(YV ix)prev) ->Yb6 b tx ->named_storage_index_covered b initialX ->Ydf b bs tx buf arr msg owns initialX ->YdW b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=> (exists origin registry regions,Yfi initialX origin b hp registry regions packet/\YjD b hp dir registry regions initialX/\ Ylr registry regions records zones/\ exists(last:state 64 HostMemory.HostMemory)prior hp0 oldRegions oldPacket oldX oldWS oldMsg oldPl,Yfi oldX prior last hp0 registry oldRegions oldPacket/\ Yhy last oldWS bs oldPl oldMsg oldX prev/\ oldX(n2w 88)(w2n arr+128-88) /\w2n hp0<=w2n tx/\ forall c k,regions c k ->(c=packet/\k=96) \/oldRegions c k) /\ exists ix,FLOOKUP(globals b)(Yaf true)=Some(ValWord(Yq ix)) /\ Yav ix=60/\Yrt b hp parts records zones ix) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->evaluate(Ybp,b)=(None,final) ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yba en ->FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Ygt pl bo a ->Yfd owns lo bs arr buf a) ->exists next,Yhy final ws bs(n2w 88) (YdB arr) (fun p k=>YU p k packet 96)next/\ (forall p k,YdI(YdB arr)next p k ->w2n p<w2n tx ->YV item p k) /\ (exists mid sources,reached Ybp b YbH mid/\ prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first/\ Yj mid bs 32=Yj b bs 32/\YiQC b mid bs/\ YqN mid final bs tx sources/\mark_step b final bs tx) /\ forall(s z priorState:state 64 HostMemory.HostMemory)ret h0 previous prior oldTx oldOwn,Yl s=Yl final ->reached Yba en(Yh guestFn_merge_tx_into_block)s ->Yh1 priorState h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->YtX priorState h0 bs tx previous prior ->Yj s bs 32=Yj priorState bs 32 ->memaddrs s=memaddrs priorState ->be s=be priorState -> (forall br,List.In br previous ->Yj priorState bs 32=panSem.Word(Yq br) ->Ycd(YV br)priorState s) -> (forall q,List.In q prior ->Yav q=32 ->YaC priorState h0 q ->YAu priorState bs(Yq q) ->Ycd(YV q)priorState s) -> (forall q,List.In q prior ->YaC priorState h0 q ->Yau(YdI(YdB arr)next)q) -> (forall h old,List.Forall2(YaU s bs)(block_rows++[YaJ])old -> (forall r,List.In r old ->YaC s h r) ->forall r,List.In r old ->forall b k,YV r b k ->Yiks h0 previous oldOwn b k) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists w h finalRows peers R,R(n2w 88:word 64)(w2n bs+80-88) /\ (forall c k,YdI(YdB arr)next c k ->R c k) /\ Ycd R s z/\Yl w=Yl z/\Yh1 w h R bs tx arr finalRows peers.
Proof.
intros owns D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run.
intros RootSys ToEn Key Time InputOrder Sponge DirFloor Words.
destruct(YimR input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run RootSys ToEn Key Time InputOrder Sponge DirFloor Words)as(seed&_&mid&Site&Transport&SlotMid&StableB&MidData&X&_&_&_&hp0&outer&sources&hp&old&fresh&warm&_&_&_&_&Floor&Apart&_&_&Directory&_&last&rv&_&Exit&_&_&Carry&Tx& (St&MarkStep) &Snap& (Z&Loop&WorkZ&RowZ&Peers&Payload) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ RootSys ToEn)as At.
assert(W:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)Ybp b _ _(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At Build))eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_).
pose proof(proj1 Ord)as BsKey.
change(w2n YG)with 2701132496 in Sponge.
destruct(YimS start b mid last final ws bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources Z lo M ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)BOend ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Name W Exit Carry Tx Directory Snap St Floor Apart Loop WorkZ RowZ Peers Payload)as(next&Data&FromMid&Finish).
exists next;split;[exact Data|split].
{ intros p k High Early;exact(proj1(FromMid item MidData p k High Early)). }
split.
{ exists mid,sources;split;[exact Site|split;[exact Transport|split;[exact SlotMid|split;[exact(proj1 StableB)|]]]];split.
- exact(Yhb2 mid last final bs tx sources Exit St).
- exact(YF2 b mid final bs tx(proj2 StableB)(YF2 mid last final bs tx MarkStep(YLC last final bs tx Exit))). }
intros s z priorState ret h0 previous prior oldTx oldOwn E Path.
exact(Finish s z priorState ret h0 previous prior oldTx oldOwn E(reached_trans _ _ _ _ _ _ At Path)).
Qed.
End QcfI.
Module QN3.
Import Q9d Qtf QZa Qa7 QfA.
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
Import QaC QcC Qqb QyE QbW Qat QfA QT QtO QbS QJv QDm Qno QqH QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi Qo5 Qk3 QN Qau QwL QAj QBz QzN QfD QE1 QFs Q6M QVX QWK Q5x Qbh QZ QwS Qlr QaT Qbk QDo.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition history_cache_origin(sys:S) (tx arr:word 64)next:=forall w prev,Yaz sys w prev ->exists item,YoX tx prev item/\ forall b k,YdI(YdB arr)next b k ->w2n b<w2n tx ->YV item b k.
Definition YimU(s:S)bs tx arr next:=exists(priorState:S)h0 previous prior oldTx oldOwn,Yh1 priorState h0 oldOwn bs oldTx arr previous prior/\ oldOwn(n2w 88:word 64)(w2n bs+80-88) /\w2n h0<=w2n tx/\ YtX priorState h0 bs tx previous prior/\ Yj s bs 32=Yj priorState bs 32/\ memaddrs s=memaddrs priorState/\be s=be priorState/\ (forall br,List.In br previous ->Yj priorState bs 32=panSem.Word(Yq br) ->Ycd(YV br)priorState s) /\ (forall q,List.In q prior ->Yav q=32 ->YaC priorState h0 q ->YAu priorState bs(Yq q) ->Ycd(YV q)priorState s) /\ (forall q,List.In q prior ->YaC priorState h0 q ->Yau(YdI(YdB arr)next)q) /\ (forall h old,List.Forall2(YaU s bs)(block_rows++[YaJ])old -> (forall r,List.In r old ->YaC s h r) ->forall r,List.In r old ->forall b k,YV r b k ->Yiks h0 previous oldOwn b k).
Definition YimV(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first prev(ceiling:word 64):=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in exists initialX,YjC b bs tx buf arr/\ YbD b msg/\YzG b/\ YrB sys b/\ named_storage_index_covered b initialX/\ Ydf b bs tx buf arr msg owns initialX/\ YdW b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=> (exists origin registry regions,Yfi initialX origin b hp registry regions packet/\YjD b hp dir registry regions initialX/\ Ylr registry regions records zones/\ exists(last:state 64 HostMemory.HostMemory)prior hp0 oldRegions oldPacket oldX oldWS oldMsg oldPl,Yfi oldX prior last hp0 registry oldRegions oldPacket/\ Yhy last oldWS bs oldPl oldMsg oldX prev/\ oldX(n2w 88)(w2n arr+128-88) /\w2n hp0<=w2n ceiling/\ forall c k,regions c k ->(c=packet/\k=96) \/oldRegions c k) /\ exists ix,FLOOKUP(globals b)(Yaf true)=Some(ValWord(Yq ix)) /\ Yav ix=60/\Yrt b hp parts records zones ix).
Definition YimW(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first prev:=YimV sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev tx.
Import QuX Qc9P.
  Definition YimX(sys:S)bs(tx arr:word 64) (Post:table_instance ->Prop) :=forall z h0 previous prior oldTx oldOwn,Yh1 z h0 oldOwn bs oldTx arr previous prior ->w2n h0<=w2n tx ->(YhZg z bs arr/\YilS z sys bs h0/\YtX z h0 bs tx previous prior) ->Yj sys bs 32=Yj z bs 32 ->memaddrs sys=memaddrs z ->be sys=be z -> (forall q,List.In q(previous++prior) ->YaC z h0 q ->Ycd(YV q)z sys) -> (forall q,List.In q prior ->Yav q=32 ->YaC z h0 q ->YAu z bs(Yq q) ->target_clear sys bs tx arr q ->Post q).
End QN3.
Module QcfJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import FrameIterationWork Qa5 Qbr QaR QaI Qb8 QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QhE Qda.
  Definition YimY {F}(Live:state 64 F->Prop)head bs tx lower:=forall x y,live_history Live head x ->Qbr.driver_prefix head x ->Yan Yaq x=true ->Live x ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<clock y ->Live y ->account_snapshot x y bs tx.
Lemma Yeko {F}(Live:state 64 F->Prop)head bs tx lower:YimY Live head bs tx lower ->forall x,live_history Live head x ->Yan Yaq x=true ->lower<clock x ->account_snapshot head x bs tx.
Proof.
intros Step x Hist;induction Hist as[|a b P IH Past On Run A B];intros Next Cut.
- exact(Yd3 head head(Yc8 head)bs tx eq_refl(Yji head bs tx)).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
exact(Ycg head a b bs tx(IH On ltac:(lia)) (Step a b P Past On A Run Next Cut(B Next))).
Qed.
End QcfJ.
Module QcfK.
Import QuY QcTS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfR QaF FrameIterationWork QQ QaI Qac Qb9 QJ QcF QjV QN Qbs Qcu.
Import Qbr Qb8 QaR Qa5 QbU QjO QaB Qcp Qaf Qab Qao Qap QaA QhE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QlO QcfJ Qda QcTb Qcs Qau Qbi Qaa Qar QZ.
Import Qcn.
Definition YimZ {F}(Live:state 64 F->Prop)head bs tx lower:=forall x y,live_history Live head x ->Qbr.driver_prefix head x ->Yan Yaq x=true ->Live x ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<clock y ->Live y ->forall cost,YbE(dec_clock x)y cost ->account_snapshot x y bs tx.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Definition Yima(s:state 64 F)lower:= (YimZ L s bs tx lower) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YxG L s a b(lower-1) ->YdR L s a lower ->L a ->L b ->account_snapshot a b bs tx).
Lemma Yimb(s:state 64 F)lower:mapped s ->Yima s lower ->YimY L s bs tx lower.
Proof.
intros M(Finish&Other).
assert(Gf:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R&W);split;[exact(Ygs x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycb x y E W). }
assert(Lf:forall x y,Yl y=Yl x ->L x ->L y).
{ intros x y E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya6(Yl y)ev rec);now rewrite E]]]]. }
intros pre y History Prefix On0 Before Iter Enabled Cut After.
destruct(Ye8 pre On0)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck s pre Prefix) (while_body_run _ _ _ w Guard NZ Cl))as At.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1<=clock pre)by lia.
destruct(YiQ6 driver s(dec_clock pre)y(YJ _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&Select&Done&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
- destruct(YaD YF Ybq mid)as(j&Cost).
refine(Finish pre(YcU(dec_clock pre)fin(strlit "done"))History Prefix On0 Before Iter Enabled Cut After(12+j)_).
exists mid,fin,j;exact(conj Select(conj Done(conj Frame(conj End(conj Cost(conj eq_refl(or_introl eq_refl))))))).
- set(a:=Ybg(YaX(dec_clock pre))pc)in*.
pose proof(Lf pre a eq_refl Before)as La;destruct(YTW a out Body)as(op&Fetch).
assert(Origin:YdR L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
refine(Yd3 pre out(Ykr(dec_clock pre)out pc)bs tx eq_refl(Ycg pre a out bs tx(Yd3 pre pre a bs tx eq_refl(Yji pre bs tx))_)).
destruct(classic(Ye5 a op))as[Test|No].
2:{ assert(Edge:YxG L s a out(lower-1)).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj Enabled(conj(N.le_lt_trans _ _ _(N.le_sub_l lower 1)Cut)(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Site Fetch No Body Cut Edge Origin La(Lf(Ykr(dec_clock pre)out pc)out eq_refl After)). }
destruct La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&Limit&_&_&Bl&_&_&Gr&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YGE a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(Y5w a out bs tx hp os Dom Byte Bl _ _).
+intros i Bound;unfold Yj;apply W;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+intros q I.
pose proof(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))as Q.
split;[exact Q|];intros b k addr Seg Cell;apply W.
destruct Q as(Lo&_&Wide&Live).
pose proof(YcF a hp _ _ _ _ Live Lo Wide b k Seg).
unfold YA in Cell;lia.
Qed.
End Driver.
End QcfK.
Module QcfL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import Qb3 Qat Qja Qaw Qd5 QaF FrameIterationWork Qa5 QbU QbR QbI Qah Qcs Qbr QQ QaI QbF Qh3 Qai Qcj QJ QeG QiH Q6n QlL Qkf QcVp Qgw Qgz QwJ QfL Qda QeK QY QaQ QN QG Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yimc input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop)x pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let a:=Ybg(YaX(dec_clock x))pc in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->reached QG.entry_call start Yz a ->lower<=clock x ->Live x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yip bs pl rows n bo arr tx log buf msg fence first x ->exists ev rec root stack tail l ws kb X stamp,YaI x ev rec tail/\nested_frames root stack((ev,rec)::tail) /\ xinv ev rec tail l a/\Yad x ev/\Y7 a/\ FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) /\ Ydh stamp a bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros D start a U P At Past Site Time Lx Head Store.
pose proof(proj1(proj1 Head))as Bank.
destruct(proj1(proj2 Head))as(Full&Floor&Own&Order).
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_&_&Before&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(proj1(Yho start x bs tx msg fence first Full Floor Own))as Res.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Buf&_).
pose proof(proj1 Exec)as(E&Cur&_).
assert(C:YaI x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail C)as((l&X) &_).
assert(Xa:xinv ev rec tail l a)by exact(Ygw x a root stack ev rec tail l Nest eq_refl eq_refl X).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Ca:YaI a ev rec tail)by exact(conj E(conj Cur(YhJ x a ev rec _ eq_refl Spill))).
assert(Chain:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail C)as(owns&Rt&Ch).
exists owns;exact(conj(Ya3 x a bs tx msg fence first eq_refl owns Rt)Ch). }
destruct(Yim input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hb).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail C))as Entry.
destruct(YkC input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Entry)Key)as(_&ws&old&_&_&_&_&_&Cache&_).
assert(Init:Yjh a bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa a((ev,rec)::tail))).
{ refine(YEb a bs pl rows n bo arr tx log buf msg fence first _ ws old kb Entry _ Chain ltac:(lia)Cache).
destruct(YBY x a bs tx msg fence first eq_refl Own)as(owns&Rt&All).
exists owns;split;[exact Rt|].
intros p r J b len Item;exact(conj(All ev rec tail Ca p r J b len Item) (Yzm x a msg eq_refl Floor ev rec tail Ca p r J b len Item)).
}
destruct(YYB bs pl rows n bo arr tx log buf msg fence first ws kb _ a Init)as(stamp&Pin).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(Yma start x Yb7 lower M(Yab _ _ _ D)U P eq_refl Visit Time)as Arena.
exists ev,rec,root,stack,tail,l,ws,kb,(Yoa a((ev,rec)::tail)),stamp.
exact(conj C(conj Nest(conj Xa(conj Buf(conj Arena(conj Key Pin)))))).
Qed.
Lemma Yimd input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop)x pc u op owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let a:=Ybg(YaX(dec_clock x))pc in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->reached QG.entry_call start Yz a ->lower<=clock x ->Live x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yip bs pl rows n bo arr tx log buf msg fence first x ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->YZ u bs tx msg fence first owns ->Qda.account_snapshot a u bs tx.
Proof.
intros D start a U P At Past Site Time Lx Head Store Fetch Call Low Kind Rt.
destruct(Yimc input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live x pc D U P At Past Site Time Lx Head Store)as(ev&rec&root&stack&tail&l&ws&kb&X&stamp&C&N&Inv&Buf&Arena&Key&Pin).
exact(proj2(YiV4 stamp input ctxt s0 k lower x u u pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns D U P Site Fetch Call Low Kind eq_refl Rt(proj2(proj2(proj2 Head))Past Lx(dec_clock x)eq_refl)Store C N Inv Buf Arena Key Pin)).
Qed.
End QcfL.
Module QcfM.
Import QY QcW1 Qg8 QcOU QlL QiK Qb3 Q6n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import Qe5 QdU QaF Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaI QbF QjO Qai QaA Qb9 QJ QcfL QiH Qd7 QcW8 Qk0 Qgw Qjp Qj1 Qda QaQ QN Qht QG Qap QdY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yime input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop)x pc u(op:word 8)owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let a:=Ybg(YaX(dec_clock x))pc in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->reached QG.entry_call start Yz a ->lower<=clock x ->Live x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yip bs pl rows n bo arr tx log buf msg fence first x ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YB1 start lower ->YAV start lower ->Ym4 start lower ->Yjv head msg owns ->YZ x bs tx msg fence first owns -> ~Ye5 a op ->List.In(w2n op)YfP ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let y:=Ykr(dec_clock x)u pc in Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->(forall j,~YbE(dec_clock x)y j) -> ((w2n op=241 \/w2n op=242) \/ (w2n op=240 \/w2n op=245)) ->YZ u bs tx msg fence first owns ->Qda.account_snapshot a u bs tx.
Proof.
intros D start a U P At Past Site Time Lx Head Store Fetch Call Low Selected Cr WarmHead Query Tx No Writer Pc y On Run Next Cut NC Kind Rt.
destruct(Yimc input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live x pc D U P At Past Site Time Lx Head Store)as(ev&rec&root&stack&tail&l&ws&kb&X&stamp&C&N&Inv&Buf&Arena&Key&Pin).
destruct(YaD YF YR(dec_clock x))as(j&W).
pose proof(YCu(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail C(proj2(proj1 Head))Saved).
- exact(YuT head x bs tx msg fence first ev owns Query Tx(YuU head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))C Missing)). }
destruct Kind as[IsPaid|CreateByte].
2:{ pose proof(YiD5 input ctxt s0 k lower D U P WarmHead Cr head x y j At Past On Run Next Cut(proj1(proj1 Head))W pc u op AS(NC j)N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call eq_refl Fetch CreateByte Arena ev rec(proj1 Inv)Fr Gap(Yed x a ev eq_refl Buf))as Ready.
destruct(proj1(proj2 Head))as(Full&Floor&Own&Order).
pose proof(proj1(Yho start x bs tx msg fence first Full Floor Own))as Res.
destruct(proj2 Res ev rec tail C)as(extra&Rextra&Ch).
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj2(YiVX stamp input ctxt s0 k lower x u pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns D U P Site Fetch Call Low CreateByte Tx(proj2(proj2(proj2 Head))Past Lx a eq_refl)Store C N Inv Buf Arena Key(YfD bs tx msg fence first x a ev eq_refl Target) (ex_intro _ extra(conj(Ya3 x a bs tx msg fence first eq_refl extra Rextra)Ch))_ Pin)).
intros d e Kd Hit Eq;exact(proj1(proj2(Ready d e Kd Hit(reached_trans _ _ _ _ _ _ Site Hit)Eq))). }
destruct(Selected head x y j At Past On Run Next Cut(proj1(proj1 Head))W pc u op AS(NC j)N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call eq_refl Fetch IsPaid ev rec(proj1 Inv)Fr Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj2(YiVk stamp input ctxt s0 k lower x u u pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns D U P Site Fetch Call ltac:(lia)IsPaid eq_refl Rt(proj2(proj2(proj2 Head))Past Lx(dec_clock x)eq_refl)Store C N Inv Buf Arena Key(YfD bs tx msg fence first x a ev eq_refl Target)_ Pin)).
intros h AtH En pre Prefix Tpre.
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry(Yed x a ev eq_refl Buf)Arena h pre AtH En Prefix Tpre))).
Qed.
End QcfM.
Module Qtl.
Import Qcn.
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
Import HostMemory.
Import QZ6 QbVe QbVf QbVj Qb4n QbVd QoD Qg6 Qat Qag QvH QaF FrameIterationWork Qa5 QbU Qaz0 QyX QyM QaE Qbr Qey QaR QQ QaI Qac Qb9 QJ Qab QcTT QhE QvL Qb5k QY QN QgC QG Qay Qbx Qgb Qae QbEE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Simple.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(YhG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Lemma Yimf(start s t:S):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 64)) ->evaluate(Yz,s)=(None,t) ->Ycp s ->P s ->P t.
Proof.
intros Before After M0 Site Fetch Call(ev&rec&Fr&Lo&Gap&Stack)LiveS.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct LiveS as(prior& (rn&L&Facts) &Bound).
pose proof Facts as(_&_&_&_& (hp&old&fresh&warm&Lay) &_).
change(YgV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm)in Lay.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&_&_&_&_&Group&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgJH start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)as(St&G&Mem).
pose proof(YTN s t _ M Fetch YgJJ Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,YQy bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a B C;apply Mem;[exact B|lia]).
assert(Pt:Yn t hp)by(unfold Yn;rewrite G by(cbn;tauto);exact H).
pose proof(YgJI s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Lay Pt A(conj(N.le_refl _)Max)ltac:(apply G;cbn;tauto)ltac:(apply G;cbn;tauto)Dom Byte W)as Post.
destruct(YgJL s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L hp old fresh warm Before After G J Dom Byte W Lay Post(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.
Lemma Yimg input ctxt s0 k(s t:S) (op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n pl<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached QG.entry_call start Yz s ->Yk0 op ->eval s Yar=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->Yh6 start pl ->Ycp s ->P s ->P t.
Proof.
intros D start PL Before After M Site Test Fetch Run Digit Stack(prior& (rn&L&Facts) &Bound).
destruct(YgJR input ctxt s0 k s t op pl D M Site Test Fetch Run Digit Stack)as(_&G&_&J&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof Facts as(_&_&_&_& (hp&_&_&_&H&_&Max&_) &_).
change(w2n hp<=scratchStart)in Max.
assert(Keep:forall h a,Yn s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros h a Ptr Low High;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;apply W;lia. }
destruct(YgJG s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After G J Dom Byte(fun h a Ptr Low High _=>Keep h a Ptr Low High) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.
Lemma Yimh input ctxt s0 k(s t:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 92)) ->Ycp s ->evaluate(Yz,s)=(None,t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->P s ->P t.
Proof.
intros D start M0 Site Fetch(ev&rec&Fr&Lo&Gap&Stack)Call Before After(prior& (rn&L&Facts) &Bound).
pose proof Facts as(_&_&_&_& (hp&old&fresh&warm&Lay) &_).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(YfN input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key&_).
pose proof Facts as(_&_& (h0&o&rr&_&_&_& (_&_&_&_&_&_&Name&_) &_) &_).
pose proof(YwU input ctxt s0 k s bs tx log D M0 Site Bs Ts Name BT)as KeyGap.
change(w2n hp<=scratchStart)in Max.
destruct(YLx input ctxt s0 k s D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(YkZ input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)Yz s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y8P input ctxt s0 k s t ev rec kb(YD bs)D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia)ltac:(lia)Call)as(_&G&Mem).
pose proof(YTN s t _ M Fetch ltac:(vm_compute;reflexivity)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->YgJF bs log a ->memory t a=memory s a).
{ intros a Low End Safe;specialize(Safe Key KeyGap);apply Mem;[unfold YUK;lia|lia]. }
destruct(YgJG s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After G J Dom Byte ltac:(intros top x Ptr;pose proof(Yde s hp top H Ptr)as Eq;subst top;exact(W x)) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.
Definition Yimi(op:word 8):Prop:=YH2(w2n op).
  Context(head:S)(lower:N)(Live:S->Prop).
Definition Yimj(pending:word 8->Prop) :=forall x y,live_history Live head x ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<clock y ->Live x ->Live y ->P x -> (forall j,YbE(dec_clock x)y j ->P y) /\ (forall pc u,let a:=Ybg(YaX(dec_clock x))pc in reached driver head Yz a ->evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->lower<clock u ->YiQ8 x y u pc ->P a -> ~YetU a ->forall op:word 8,eval a Yar=Some(ValWord(w2w op)) ->Ycp a -> ~Ye5 a op ->pending op ->P u).
Theorem Yimk input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head ->Yh6 start pl ->w2n pl<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yimj Yimi ->YiQ9 head lower bs pl rows n bo arr tx log buf address msg fence first lo Live.
Proof.
intros D start M Visit Digit PL Before After Steps x y Past Site On Run Enabled Time Lx Ly Px.
destruct(Steps x y Past Site On Run Enabled Time Lx Ly Px)as(Child&Dispatch).
split;[exact Child|].
intros pc u a At Call Frame CutEnd Actual Pa Miss op Fetch Stack Rest.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Path.
destruct(classic(Yk0 op))as[Test|Other].
- exact(Yimg input ctxt s0 k a u op D PL Before After M Path Test Fetch Call Digit Stack Pa).
- destruct(N.eq_dec(w2n op)64)as[Hash|NotHash].
+unfold w2w in Fetch;rewrite Hash in Fetch.
exact(Yimf start a u Before After M Path Fetch Call Stack Pa).
+destruct(N.eq_dec(w2n op)92)as[Load92|Not92].
*unfold w2w in Fetch;rewrite Load92 in Fetch.
exact(Yimh input ctxt s0 k a u D M Path Fetch Stack Call Before After Pa).
*exact(Dispatch pc u At Call Frame CutEnd Actual Pa Miss op Fetch Stack Rest(YgAk a op Other NotHash Not92 Rest)).
Qed.
End Simple.
End Qtl.
Module Qty.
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
Import HostMemory.
Import Qb4n QbVl QbVd QoD QgG Qe5 Qat Qan Qa5 QaE QaR QQ QaI Qac Qai QJ Qab Qtl Qna QiH QhE QcSM QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Simple.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(YhG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Definition Yiml(op:word 8):Prop:=List.In(w2n op)YfP.
  Theorem Yimm input ctxt s0 k head lower(Live Base:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YkM head lower Live -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,Live x ->Base x) ->Yimj bs pl rows n bo arr tx log buf address msg fence first lo head lower Base Yiml ->Yimj bs pl rows n bo arr tx log buf address msg fence first lo head lower Live Yimi.
Proof.
intros D start M U Prior Root Front Before After Fuel Heads Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(classic(Yiml op))as[Writer|Reader].
{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest Writer). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Eq:Yl a=Yl pre)by reflexivity.
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ym8 a(w2n op)).
{ unfold Ym8.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- exact(False_rect _(Reader Bad)).
- destruct(YHi start a pre(proj1 M) (reached_trans _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
destruct Pa as(prior& (rn&L&Facts) &Bound).
pose proof Facts as(_&_&_&_& (hp&_&_&_&Ptr&_&Max&_) &_).
destruct(YiMN input ctxt s0 k head pre a b lower(w2n op)hp D M U Prior Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(_&G&W).
pose proof(YTN a b(n2w(w2n op)) (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))Fetch(YgJU a _ Kind)E)as J.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
destruct(YgJG a b bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After G J Dom Byte ltac:(intros top x H Low High _;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;apply W;lia) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.
End Simple.
End Qty.
Module QcfN.
Import QcTb Qda Qaa QZ Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qeb BBCopy Qb4n QoD QbSt Qrp QbSs QbSv Qb3 QcM Qat Qaw Qd5 Qan Qnn Qcq QaF Qa5 QbR QbI Qcs QaE QaR QQ QaI Qac Qh3 Qai Qcj QJ Qab Qaj QcXx Qty Qtl Qna QiH QhE Qp1 QlL QYA Qgw Qgz QeK QlS QY QN Qau QG Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Simple.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(YhG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Definition Yimn(op:word 8):Prop:=Yiml op/\ ~List.In(w2n op)YnS.
  Lemma Yimo(start x a u:S)(op:word 8):mapped start ->reached QG.entry_call start Yz a ->List.In(w2n op)YnS ->eval a Yar=Some(ValWord(w2w op)) ->Yl a=Yl x ->YbX start x ->payment_packet start bs tx msg fence first x ->Yip bs pl rows n bo arr tx log buf msg fence first x ->Y7 x ->Yem a ->w2n log+YP<=w2n tx ->evaluate(Yz,a)=(None,u) ->P a ->P u/\Qda.account_snapshot a u bs tx.
Proof.
intros M Site Hit Fetch Begin(ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_) (Full&Floor&Own&Order)Store Arena Ready After Call Pa.
pose proof(proj1 Exec)as(E&Cur&_).
assert(Chain:YaI x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X) &_).
pose proof(Ygw x a root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X)as Xa.
assert(C:YaI a ev rec tail).
{ destruct Chain as(E1&R1&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E1,R1.
exact(conj E1(conj R1(YhJ x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Range:160<=w2n op<=164).
{ generalize Hit;generalize(w2n op);clear;intros v H;cbn in H;lia. }
destruct(Yho start x bs tx msg fence first Full Floor Own)as(Res&Logs).
assert(R:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&Rt&All).
exists owns;split;[exact(Ya3 x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(YeP(Yl x)p b len);rewrite<-Begin;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Begin;exact Buf).
assert(Aa:Y7 a)by(change(Y7(Yl a));rewrite Begin;exact Arena).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x a _ Begin(Store ev rec tail Chain))as Old.
destruct(Yial a bs pl rows n bo arr tx log buf msg fence first _ lo Old(ex_intro _ address Pa))as(addr&high&prior&Low&High&Second&Bound&Gap).
destruct Pa as(other&Live&_).
assert(addr=address).
{ pose proof Live as(_&_&_&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_).
pose proof Second as(_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(Y9O a bs pl rows n bo arr tx log buf address msg fence first lo prior Second(fun p J=>N.le_trans _ _ _ High(Bound p J)))as(items&Rows&Reg).
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
destruct(Ext hp old fresh warm Lay)as(Group&_).
assert(Clear:forall q,List.In q items ->Yau(YcK a ev)q).
{ intros q I b len c k0 Part Seg.
refine(Gap hp q(proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)b len c k0(or_introl(conj R _))Seg).
exists ev,rec;exact(conj(or_introl eq_refl)Part). }
pose proof(Ys3 x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))as ReservedLog.
pose proof Xa as(_& (Act&_) &_&L88).
pose proof(YgCf a ev rec l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm items Act L88 ReservedLog Lay After Ext Clear)as Storage.
destruct(Yvr a ev Ba Aa(Ready ev(proj1(proj1(proj1 Xa)))))as(H32&H64&Gas&Align&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(Y7R start a u root stack ev rec tail l(w2n op)_ _ hp _ Storage M Site Range Fetch Ma Nest Xa Ba Aa(Ybs _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof(YTN a u _ Ma Fetch(YgCP _ Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split.
2:{ destruct Foot as(_&_&_&Keep&_).
pose proof Lay as(_&_&_&BT&_&_&_&_&_&_&Bl&_).
refine(Y5w a u bs tx hp old Dom Byte Bl _ _).
- intros i OffBound;unfold Yj;apply Keep;left;left;unfold YA.
rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
- intros q InOld.
assert(InAll:List.In q(items++(old++fresh)++warm)).
{ apply in_or_app;right;apply in_or_app;left;apply in_or_app;now left. }
split;[exact(proj1(proj1 Group q InAll))|].
intros bb len0 p Seg Cell;apply Keep;left;right;right;right;exists q,bb,len0;auto. }
destruct(YgCg a u ev rec bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp old fresh warm items Rows Lay After Dom Byte J Foot)as(next& (count&Result) &FloorNext).
exists next;split;[exists count,items;exact Result|exact FloorNext].
Qed.
Theorem Yimp input ctxt s0 k head lower(Live Base:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YkM head lower Live -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) -> (forall x,Live x ->Base x) ->Yimj bs pl rows n bo arr tx log buf address msg fence first lo head lower Base Yimn ->Yimj bs pl rows n bo arr tx log buf address msg fence first lo head lower Live Yiml.
Proof.
intros D start M U Prior Root Front Before After Fuel Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(classic(List.In(w2n op)YnS))as[InLog|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Eq:Yl a=Yl pre)by reflexivity.
assert(Cut:lower+1<=clock pre)by lia.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as((Bank&_) &Packet&_).
pose proof(proj1(YHi start a pre(proj1 M)Site Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Yma start pre Yb7 lower M(Yab guestAst _ s0 D)U Prior eq_refl(reached_trans _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as Arena.
exact(proj1(Yimo start pre a b op M Site InLog Fetch Eq Bank Packet(Chains pre History On ltac:(lia))Arena Copy After E Pa)).
Qed.
End Simple.
End QcfN.
Module QcfO.
Import Qda.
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
Import HostMemory.
Import QfR QoD QdU Qat Qja QbZ Qan QaF Qa5 QbR QaE QaR QaI QbF Qai QJ Qab QeG QcfN Qtl QiH QhE QTX Qk0 QcUc Qgw Qgz Qjp Qj1 QY QaQ QN QG Qcu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QcVE QQ.
Section Self.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(YhG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Lemma Yimq input ctxt s0 k lower(head x s t:S)owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->Yl s=Yl x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yjv head msg owns ->YZ x bs tx msg fence first owns ->Yaw x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yip bs pl rows n bo arr tx log buf msg fence first x ->lower<=clock t ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->P s ->P t/\Qda.account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Eq Sponge Before After Query Rt Cx(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &_&Targets&_)Store Time Fetch Run(prior& (rn&items&Facts) &Bound).
pose proof Facts as(_&_&_&_&R&_).
pose proof(Ycb x s Eq Cx)as Links.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Eq(Store ev rec tail Chain))as Old.
assert(Entry:YaB s ev rec)by(change(YaB(Yl s)ev rec);now rewrite Eq).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as((_&Top) &ws&item&_&Work&_&_&Place&Cache&_).
pose proof(Yvx s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first R Links ltac:(lia))as Ix.
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuT head x bs tx msg fence first ev owns Query Rt(YuU head bs msg x ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YfD bs tx msg fence first x s ev Eq Target)as T.
destruct(YiSq input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb first(n2w 0)address lo items D U Prior Site Fetch Run Time Entry Fr Gap Ix T Sponge Before After Work(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Place Cache)as(((next& (count&Result) &Floor) &_) &Snap).
split;[|exact Snap].
exists next;split;[exists count,items;exact Result|exact Floor].
Qed.
Definition Yimr(op:word 8):Prop:=Yimn op/\w2n op<>71/\w2n op<>93.
Theorem Yims input ctxt s0 k head lower owns(Live Base:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yjv head msg owns -> (forall x,Live x ->YZ x bs tx msg fence first owns/\Yaw x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) -> (forall x,Live x ->Base x) ->Yimj bs pl rows n bo arr tx log buf address msg fence first lo head lower Base Yimr ->Yimj bs pl rows n bo arr tx log buf address msg fence first lo head lower Live Yimn.
Proof.
intros D start U Prior Root Front Before After M Query Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec(w2n op)71)as[SelfOp|Other].
2:{ destruct(N.eq_dec(w2n op)93)as[Transient|Remain].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases(conj Other Remain))). }
unfold w2w in Fetch;rewrite Transient in Fetch.
destruct Stack as(ev&rec&Fr&Small&Gap&St).
destruct Pa as(prior& (rn&items&Facts) &Bound).
destruct(proj1(YiTn input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first first(n2w 0)address lo items D M(reached_trans _ _ _ _ _ _ Root At)After Fr Gap Small St(Ycb pre a eq_refl(proj2(Tables pre Lx))) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Fetch E))as(next& (count&Result) &Floor).
exists next;split;[exists count,items;exact Result|exact Floor]. }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
destruct(Tables pre Lx)as(Rt&Links).
unfold w2w in Fetch;rewrite SelfOp in Fetch.
exact(proj1(Yimq input ctxt s0 k lower head pre a b owns Live D U Prior(reached_trans _ _ _ _ _ _ Root At)eq_refl Front Before After Query Rt Links(Heads pre History On ltac:(lia))(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Pa)).
Qed.
End Self.
End QcfO.
Module Qtz.
Import Qda.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import BBCopy QoD Qb3 Qat Qja Qd5 Qan QaF Qa5 QbR QaG QbI Qah QaE Qbr QaR QQ QaI Qji Qai QJ Qab Qaj QcUD QeG QcfO Qtl Qna QiH QhE QlL Qgw Qgz QvL QeK QlS QY QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Simple.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(YhG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Definition Yimt(op:N):Prop:=((op=49 \/op=63 \/op=59) \/op=60).
Lemma Yimu input ctxt s0 k lower(head x a t:S)op(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->Yl a=Yl x ->Yimt op ->(op=60 ->Yem a) ->w2n YG<=w2n bs ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x ->Qbr.driver_prefix head x ->Live x ->Yip bs pl rows n bo arr tx log buf msg fence first x ->lower<=clock t ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,t) ->P a ->P t/\(Qda.account_snapshot a t bs tx).
Proof.
intros D start U Prior Site Begin Kind Ready Sponge(((ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_) &_) & (Full&Floor&Own&Order0) &_&JournalAt)Visit Lx Store Time Fetch Run(prior& (rn&items&Facts) &Bound).
destruct(JournalAt Visit Lx a Begin)as(_&_&_&After& (e&rr0&aa&ak&_&_&_&L) &Core&_&Journal&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X) &_).
pose proof(Ygw x a root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X)as Xa.
destruct(Yho start x bs tx msg fence first Full Floor Own)as(Res&Logs).
assert(R:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&Rt&All).
exists owns;split;[exact(Ya3 x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(YeP(Yl x)p b len);rewrite<-Begin;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Begin;exact Buf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x a _ Begin(Store ev rec tail Chain))as Old.
destruct(Yim input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(YkC input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(Order&ws&item&_&Work&_&_&Place&Cache&_).
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 Xa)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(YwU input ctxt s0 k a bs tx log D M Site Bs Ts Journal Fit)as GapKey.
destruct(YiSG input ctxt s0 k a t op lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak ws item kb first(n2w 0)address lo items D Kind Ready Ba Site U Prior Sponge Order Nest Xa R Handles(proj2 L)Fetch Run Time GapKey After Work(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)) (conj Place Cache))as(((next& (count&Result) &FloorNext) &_) &Snap).
split;[|exact Snap].
exists next;split;[exists count,items;exact Result|exact FloorNext].
Qed.
Definition Yimv(op:word 8):Prop:=Yimr op/\ ~Yimt(w2n op).
Theorem Yimw input ctxt s0 k head lower(Live Base:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YkM head lower Live ->mapped start -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) -> (forall x,Live x ->Base x) ->Yimj bs pl rows n bo arr tx log buf address msg fence first lo head lower Base Yimv ->Yimj bs pl rows n bo arr tx log buf address msg fence first lo head lower Live Yimr.
Proof.
intros D start U Prior Root Front Before After Fuel M Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(classic(Yimt(w2n op)))as[Kind|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
assert(Copy:w2n op=60 ->Yem a).
{ intro Need;exact(proj1(YHi start a pre(proj1 M)Site eq_refl(Fuel pre Prefix On ltac:(lia)History a op eq_refl At Fetch(or_intror(or_introl Need))))). }
exact(proj1(Yimu input ctxt s0 k lower head pre a b(w2n op)Live D U Prior Site eq_refl Kind Copy Front(Heads pre History On ltac:(lia))Prefix Lx(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Pa)).
Qed.
End Simple.
End Qtz.
Module QcfP.
Import QaT Qda.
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
Import HostMemory.
Import QoD Qfk QdU Qat Qja Qd5 QDz Qan QaF Qa5 QbR QaG QbI Qah QaE Qbr QaR QQ QaI QbF Qai QJ Qab Qaj QeG Qtz QcXx Qtl QiH QhE QcUX QYA Qk0 Qgw Qo5 Qgz Qjp Qj1 QvL QY QaQ QN Qau QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section LoadRows.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(YhG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Lemma Yimx input ctxt s0 k lower(head x s t:S)owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->Yl s=Yl x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yjv head msg owns ->YZ x bs tx msg fence first owns ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x ->Qbr.driver_prefix head x ->Live x ->Yip bs pl rows n bo arr tx log buf msg fence first x ->lower<=clock t ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->P s ->P t/\Qda.account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Begin Sponge Before After Query Rt(((ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_) &Keys) & (Full&_) &Targets&JournalAt)Visit Lx Store Time Fetch Run Pa.
destruct(JournalAt Visit Lx s Begin)as(_&_&_&_& (e&rr&aa&ak&_&_&_&L) &_&Links&Journal&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(Order&ws&item&WS&Work&Floor&_&Place&Cache&_).
pose proof L as((E&_) &Runtime&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
pose proof Runtime as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuT head x bs tx msg fence first ev owns Query Rt(YuU head bs msg x ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YfD bs tx msg fence first x s ev Begin Target)as T.
destruct(Yial s bs pl rows n bo arr tx log buf msg fence first _ lo Old(ex_intro _ address Pa))as(addr&high&prior&Low0&High&Second&Bound&Apart).
destruct Pa as(other&Was&_).
assert(addr=address).
{ pose proof Was as(_&_&_&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_).
pose proof Second as(_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(Y9O s bs pl rows n bo arr tx log buf address msg fence first high prior Second Bound)as(inner&Prev&Reg).
pose proof Old as((w&i&Gaps&_&OldCache&_) &Loc&_).
pose proof(proj1 Cache)as Curr.
destruct(live_cache_unique s ws item w i Curr OldCache)as(-> & ->).
pose proof Prev as(_& (_&_&_&_&_& (h&os&fs&hot&Lay) &_&Ext&_) &_).
assert(Inner:forall r,List.In r inner ->Yau(YV item)r).
{ intros r I b len c size Part Seg.
pose proof(proj1(YDQ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first inner r Ext I h os fs hot Lay))as Rq.
destruct(N.lt_ge_cases high(w2n b+len))as[Large|Small].
- exact(Apart h r(proj1 Lay)Rq(Reg r I)b len c size(or_intror(conj Large(ex_intro _ ws(ex_intro _ item(conj Curr Part)))))Seg).
- left;pose proof(Bound _(Reg r I))as Min.
pose proof(proj1(YJa s h r c size Rq Seg));lia. }
destruct(YiSj input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak ws item kb first(n2w 0)address high inner D Site Fetch Run X Fr Gap(proj2 L)U Prior Time Buf(proj1 Old)Links T Key Work WS Floor Before GapKey After(conj Place Cache)Prev Gaps(Loc ws item Curr)Inner)as(Snap& (next& (rn&Data) &Fl) &_).
split;[|exact Snap].
exists next;split;[exists rn,inner;exact Data|intros q J;exact(N.le_trans _ _ _ High(Fl q J))].
Qed.
Definition Yimy(op:word 8):Prop:=Yimv op/\w2n op<>84.
Theorem Yimz input ctxt s0 k head lower owns(Live Base:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yjv head msg owns -> (forall x,Live x ->YZ x bs tx msg fence first owns) -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) -> (forall x,Live x ->Base x) ->Yimj bs pl rows n bo arr tx log buf address msg fence first lo head lower Base Yimy ->Yimj bs pl rows n bo arr tx log buf address msg fence first lo head lower Live Yimv.
Proof.
intros D start U Prior Root Front Before After Query Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec(w2n op)84)as[LoadOp|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
unfold w2w in Fetch;rewrite LoadOp in Fetch.
exact(proj1(Yimx input ctxt s0 k lower head pre a b owns Live D U Prior(reached_trans _ _ _ _ _ _ Root At)eq_refl Front Before After Query(Tables pre Lx) (Heads pre History On ltac:(lia))Prefix Lx(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Pa)).
Qed.
End LoadRows.
End QcfP.
Module QcfQ.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcF FrameIterationWork Qao Qbs Qaq Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qat Qer.
Import ProtectedGlobal.
Import Qb5Y Qb5V Qbr Qa5 QaR QaI FrameIterationWork.
Import panLang.
Import QT QN Qfx QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork Qbd.
Import Qa3.
Import finite_map alist.
Import extra.
Import QN QT QJ QbH.
Import asm.
Import QO2 QPC Qof Qaq Qsu Q8C QbJ Qcw Qav.
Import FrameIterationWork Qer Qa5.
Import Qab Qj5 Qb5k Qb5l Qb5j.
Import SiteTracker.
Import panSem.
Import Qav Qc4 Qcg QoF QbH Qfa Qfm Qaq QaS QJ QN QT QdR.
Import lemmas.
Import QqB QbH Qc4 Qaq Qke Qav Qcg QN QT QJ.
Import list.
Import QN QJ ProtectedGlobal.
Import QoF Qav Qcg QKn.
  Definition Yin0(p:prog 64):bool:=QKn.invokes_name(strlit "set_storage")p.
Local Example driver_storage_heap_checks:check_marks[]driver=true/\Yg2 driver=true/\ excludes_site YmN YmT driver=true/\ List.forallb(YaG Yin0 writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem Yin1 {F}(en s:state 64 F)floor p:code en=Yi ->YaK floor(globals en) ->reached driver en p s ->Yin0 p=true ->YaK floor(globals s).
Proof.
intros Code Alloc Site Observer.
destruct driver_storage_heap_checks as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached driver en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaS _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(YnV driver en floor Code NoReset Yin0 Table Marks Pure Alloc p s Site Observer).
Qed.
End QcfQ.
Module QtA.
Import Qda.
Import QcfP Qtl QuY QhE FirstDirectRows Qd7 QaR Qa5 Qab QcTT.
Import Qaq SiteTracker Qae QcfQ QY.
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
Import HostMemory.
Import QoD QdU Qb3 Qat QcfQ QbZ Qd5 Qan Qnn QaF Qao QbR QaG QbI Qah QaE Qbr QQ QaI QbF Qai QpS QJ Qab Qaj QiH QlL Qk0 Qgw Qgz QcVA Qjp Qj1 QvL QaS QaL QaQ QN QG QoW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section StoreRows.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(YhG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Lemma Yin2 input ctxt s0 k lower(head x s t:S)owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->Yl s=Yl x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yjv head msg owns ->YZ x bs tx msg fence first owns ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x ->Qbr.driver_prefix head x ->Live x ->Yip bs pl rows n bo arr tx log buf msg fence first x ->lower<=clock t ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->code head=Yi ->YaK lo(globals head) ->reached driver head Yz s -> (forall p r,YaB s p r ->YH p ->w2n r+104<=w2n p ->YxL lower s p r) ->Yam t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->P s ->P t/\Qda.account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Begin Sponge Before After Query Rt(((ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_) &Keys) & (Full&Stack&Owned&_) &Targets&JournalAt)Visit Lx Store Time Fetch Run Code Alloc At Cells EndTables Pa.
destruct(JournalAt Visit Lx s Begin)as(_&_&_&_& (e&rr&aa&ak&_&_&_&L) &_&Links&Journal&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof L as((E&_) &Runtime&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
pose proof Runtime as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuT head x bs tx msg fence first ev owns Query Rt(YuU head bs msg x ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YfD bs tx msg fence first x s ev Begin Target)as T.
pose proof(proj1(Yho start x bs tx msg fence first Full Stack Owned))as AllRes.
pose proof(Yi3 x s bs tx msg fence first _(f_equal(@memory 64 _)Begin) (f_equal(@globals 64 _)Begin)(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
refine(proj1(YiTg input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak address lo D Site Fetch Run X Fr Gap(proj2 L)U Prior Links T Time(Cells ev rec(proj1 X)Fr Gap)Buf Before GapKey After Old _ Res Sponge EndTables _ Pa)).
- destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya3 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcK(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros h site u args Handler Lex Here q Ptr.
assert(Mark:Yin0 site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Yin1 head u lo site Code Alloc(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Handler(Yaa _ _ _ _ Lex)))Mark)as(top&Pt&Enough&_).
unfold Yn in Ptr;rewrite Ptr in Pt;now injection Pt as<-.
Qed.
Definition Yin3(op:word 8):Prop:=Yimy op/\w2n op<>85.
Theorem Yin4 input ctxt s0 k head high owns(Live Base:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->code head=Yi ->YaK lo(globals head) ->Yjv head msg owns ->Yrk start lower -> (forall x,Live x ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) -> (forall x,Live x ->YZ x bs tx msg fence first owns) -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) -> (forall x,Live x ->Base x) ->Yimj bs pl rows n bo arr tx log buf address msg fence first lo head lower Base Yin3 ->Yimj bs pl rows n bo arr tx log buf address msg fence first lo head lower Live Yimy.
Proof.
intros D start lower U Prior Root Front Before After Code Alloc Query Light Runtime Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec(w2n op)85)as[StoreOp|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Edge:YxG Live head a b high).
{ destruct Actual as(-> &Pc&NC).
exists pre,pc;refine(conj Prefix(conj History(conj On(conj Run(conj Enabled(conj _(conj eq_refl(conj Pc NC)))))))).
unfold lower in Time;lia. }
destruct Light as(_&_&_&_&_&Ready&_).
pose proof(YijA start head a b Live high op 85 _ Root(fun z Past0 O T=>proj1(proj1(Heads z Past0 O T)))Ready Edge At Fetch Rest(proj1(proj1(proj1(proj1 Cases))))E StoreOp)as Cells.
unfold w2w in Fetch;rewrite StoreOp in Fetch.
exact(proj1(Yin2 input ctxt s0 k lower head pre a b owns Live D U Prior(reached_trans _ _ _ _ _ _ Root At)eq_refl Front Before After Query(Tables pre Lx) (Heads pre History On ltac:(lia))Prefix Lx(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Code Alloc At Cells(Yhd y b _ _ _ _ _ _ _ _ _ _ _ _(Runtime y Ly) (f_equal(@memory 64 _) (eq_sym F))(f_equal(@globals 64 _) (eq_sym F)) (f_equal(@memaddrs 64 _) (eq_sym F))(f_equal(@be 64 _) (eq_sym F)))Pa)).
Qed.
End StoreRows.
End QtA.
Module QcfR.
Import QrB Qda.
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
Import HostMemory.
Import Qeb QoD Qrp Qe5 QdU Qb3 Qat Qja Qfb QbZ Qd5 Qan Qnn QaF Qa5 Qao QbR QaG QbI Qah QaE Qhy Qbr QaR QQ QaI QbF Qac Qh3 Qji Qai QpS QJ Qab Qaj QeG Qsx QmG QuY Qtz Qty Qtl QtA Qx0 QiH QhE Qd7 QlL Qk0 Qgw Qgz QfL Qjp Qj1 QY QaQ QN QG QlX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section DestroyRows.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(YhG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Lemma Yin5 input ctxt s0 k lower(head x s t:S)owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->Yl s=Yl x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yjv head msg owns ->YZ x bs tx msg fence first owns ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x ->Qbr.driver_prefix head x ->Live x ->Yip bs pl rows n bo arr tx log buf msg fence first x ->lower<=clock t ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) -> (forall p r,YaB s p r ->YH p ->w2n r+104<=w2n p ->Yva s p r) ->P s ->P t/\account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Begin Sponge Before After Query Rt(((ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_) &Keys) & (Full&Stack&Owned&_) &Targets&JournalAt)Visit Lx Store Time Fetch Run Cells Pa.
destruct(JournalAt Visit Lx s Begin)as(_&_&_&_& (e&rr&aa&ak&_&_&_&L) &Core&Links&Journal&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof L as((E&_) &Runtime&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuT head x bs tx msg fence first ev owns Query Rt(YuU head bs msg x ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YfD bs tx msg fence first x s ev Begin Target)as T.
pose proof(proj1(Yho start x bs tx msg fence first Full Stack Owned))as AllRes.
pose proof(Yi3 x s bs tx msg fence first _(f_equal(@memory 64 _)Begin) (f_equal(@globals 64 _)Begin)(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(YjQ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Yhc s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
pose proof(proj2(Yho start x bs tx msg fence first Full Stack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hb).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(Ca:YaI s ev rec tail).
{ destruct Chain as(Ev0&Cur0&Sp).
pose proof(f_equal(@globals 64 _)Begin)as G;change(globals s=globals x)in G.
unfold YaI;rewrite G;exact(conj Ev0(conj Cur0(YhJ x s ev rec _(f_equal(@memory 64 _)Begin)Sp))). }
assert(OwnerS:exists own,YZ s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcK s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya3 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcK(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YEb s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(_&item&addr&inner&Place&Gaps&Loc&High&Rows&Sep).
assert(addr=address).
{ pose proof Rows as(_& (_&_&_& (top&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_) &_).
pose proof Pa as(_& (_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(YiTN s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner Rows Pa)as(keep&Start&Sub).
assert(Writers:YiTs s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item keep Yz s lower).
{ refine(YiUH input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address keep lo D U Prior Site Fetch Run Time Layout(proj2(proj2(proj2 L)))T Journal(Cells ev rec(proj1 X)Fr Gap)Before After Ca Nest X Ptr Buf Res(Ys3 x s bs tx msg fence first ev Begin Log)Work Loc _ _).
- intros q I d size b len[Pkt|Part]Seg.
+apply(Sep q(Sub q I)d size b len);[left;exists ev,rec;split;[now left|exact Pkt]|exact Seg].
+exact(Sep q(Sub q I)d size b len(or_intror Part)Seg).
- intros b len Pkt;apply(High b len);exists ev,rec;split;[now left|exact Pkt]. }
destruct(tracked_return s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item keep Before After Yz s t lower ev rec(path_mapped _ _ _ _ M Site) (proj1(proj1 X)) (reached_root _ _)Fetch Fr Gap(YcS s ev rec(proj1 X))ltac:(rewrite Run;exact Time) (conj Start Place)Writers Run)as(((reg& (count&Result) &Floor) &_) &Snap).
split;[|exact Snap].
exists reg;split;[exists count,keep;exact Result|exact Floor].
Qed.
Definition Yin6(op:word 8):Prop:=List.In(w2n op)YoZ.
Theorem Yin7 input ctxt s0 k head high owns(Live Base:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yjv head msg owns ->Yrk start lower -> (forall x,Live x ->YZ x bs tx msg fence first owns) -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) -> (forall x,Live x ->Base x) ->Yimj bs pl rows n bo arr tx log buf address msg fence first lo head lower Base Yin6 ->Yimj bs pl rows n bo arr tx log buf address msg fence first lo head lower Live Yin3.
Proof.
intros D start lower U Prior Root Front Before After Query Light Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec(w2n op)255)as[DestroyOp|Other].
2:{ refine(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest _).
destruct Cases as(((((Writer&NotLog) &N71&N93) &NoAccount) &N84) &N85).
unfold Yiml,YfP in Writer;unfold YnS in NotLog.
unfold Yin6,YoZ;unfold Yimt in NoAccount.
cbn[List.In]in Writer,NotLog|-*.
clear - Writer NotLog N71 N93 NoAccount N84 N85 Other.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|exfalso;apply NoAccount;rewrite<-W;solve[auto 6]|tauto]|]);contradiction. }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Edge:YxG Live head a b high).
{ destruct Actual as(-> &Pc&NC).
exists pre,pc;refine(conj Prefix(conj History(conj On(conj Run(conj Enabled(conj _(conj eq_refl(conj Pc NC)))))))).
unfold lower in Time;lia. }
destruct Light as(_&_&Ready&_).
pose proof(YijA start head a b Live high op 255 _ Root(fun z Past0 O T=>proj1(proj1(Heads z Past0 O T)))Ready Edge At Fetch Rest(proj1(proj1(proj1(proj1(proj1 Cases)))))E DestroyOp)as Cells.
unfold w2w in Fetch;rewrite DestroyOp in Fetch.
exact(proj1(Yin5 input ctxt s0 k lower head pre a b owns Live D U Prior(reached_trans _ _ _ _ _ _ Root At)eq_refl Front Before After Query(Tables pre Lx) (Heads pre History On ltac:(lia))Prefix Lx(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Cells Pa)).
Qed.
End DestroyRows.
End QcfR.
Module QcfS.
Import QuY.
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
Import HostMemory.
Import QZ6 QbVe QbVj Qg6 Qat Qag QvH QaF FrameIterationWork Qa5 Qaz0 QyM Qbr QaR QQ QaI Qac Qb9 QJ Qab QcTT QhE Qb5k QY QN QgC QG Qay Qbx Qgb QbEE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaF FrameIterationWork QQ QaI Qac Qb9 QJ QcF QN Qbs Qcu.
Import Qbr QaR Qa5 QY Qab Qao QhE.
Open Scope N_scope.
Import QlO Qda Qau.
Import QaC QcfK QOR.
Section Readers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Definition Yin8(s:S)lower:= (YimZ L s bs tx lower) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->w2n op<>92 ->YH2(w2n op) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YxG L s a b(lower-1) ->YdR L s a lower ->L a ->L b ->account_snapshot a b bs tx).
Lemma Yin9 input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head ->Yh6 start pl ->w2n pl<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n tx -> (forall b k,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b k ->owns b k) ->Yin8 head lower ->Yima bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start M0 Visit Digit PL Key KeyGap LogEnd Sub(Finish&Other);split;[exact Finish|].
intros s t op At Fetch Miss Call Cut Edge Origin Seed Done.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(proj1(proj1(proj1 Seed)))as Tables.
pose proof Tables as(hp&os&fs&wm&Ptr&A&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
destruct(classic(Yk0 op))as[Test|No].
- destruct(YgJR input ctxt s0 k s t op pl D M0 Site Test Fetch Call Digit(proj2 Seed))as(_&_&_&_&W).
refine(Y3u s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Tables Sub Dom Byte _).
intros x Low End _ _;apply W;lia.
- pose proof(proj2 Seed)as(ev&rec&Fr&Lo&Gap&Stack).
destruct(N.eq_dec(w2n op)64)as[Hash|NotHash].
+unfold w2w in Fetch;rewrite Hash in Fetch.
destruct(YgJH start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)as(_&_&Mem).
refine(Y3u s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Tables Sub Dom Byte _).
intros x _ End Away _;apply Mem;[exact Away|lia].
+destruct(N.eq_dec(w2n op)92)as[Load92|Not92].
2:{ exact(Other s t op At Fetch Miss No NotHash Not92(YgAk s op No NotHash Not92 Miss)Call Cut Edge Origin Seed Done). }
unfold w2w in Fetch;rewrite Load92 in Fetch.
destruct(YLx input ctxt s0 k s D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(YkZ input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)Yz s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y8P input ctxt s0 k s t ev rec kb(YD bs)D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia)ltac:(lia)Call)as(_&GlobalsKept&Mem).
refine(Y3u s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Tables Sub Dom Byte _).
intros x Low End _ Safe;specialize(Safe Key KeyGap);apply Mem;[unfold YUK;lia|lia].
Qed.
End Readers.
End QcfS.
Module QcfT.
Import QcfK QuY.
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
Import HostMemory.
Import QgG Qe5 Qat Qan Qa5 QaR QQ QaI Qai QJ Qab Qtl Qna QiH QhE QcSM QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcfS QlO Qda QOR QcF Qcu Qb9 Qg6 QaF FrameIterationWork QaC.
Section Readers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Definition YinA(s:S)lower:= (YimZ L s bs tx lower) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfP ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YxG L s a b(lower-1) ->YdR L s a lower ->L a ->L b ->account_snapshot a b bs tx).
Lemma YinB input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs -> (forall p k,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p k ->owns p k) ->YkM head lower L -> (forall x,live_history L head x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first L x) ->YinA head lower ->Yin8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start M U Prior Root Front Sub Fuel Heads(Finish&Other);split;[exact Finish|].
intros a b op At Fetch Miss Ar Hash Load92 Cases E Time Edge Origin Seed Done.
destruct(classic(List.In(w2n op)YfP))as[Writer|Reader].
{ exact(Other a b op At Fetch Miss Ar Hash Load92 Writer E Time Edge Origin Seed Done). }
destruct Origin as(pre&Prefix&On&Cut&Eq&History).
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ym8 a(w2n op)).
{ unfold Ym8.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- exact(False_rect _(Reader Bad)).
- destruct(YHi start a pre(proj1 M) (reached_trans _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof(proj1(proj1(proj1 Seed)))as Tables.
pose proof Tables as(hp&os&fs&wm&Ptr&A&Max&_).
destruct(YiMN input ctxt s0 k head pre a b lower(w2n op)hp D M U Prior Root At Prefix Cut Eq Bank Ptr Max(proj2 Seed)Kind Fetch E)as(_&_&W).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
refine(Y9S a b bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Tables Sub Dom Byte _).
intros top addr H Lo End _ _;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;apply W;lia.
Qed.
End Readers.
End QcfT.
Module QcfU.
Import QcfK QcfM Qqv QcfL QcfR QtA QuY Qd7 QaS QaL Qat QcfP.
Import Qtz Qcp BBCopy.
Import QcfO Qjp QcU5 QYA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qeb BBCopy Qaw Qcs Qcj Qty QYA Qgw Qgz Qau.
Import QgG Qe5 Qat Qan Qa5 QaE QaR QQ QaI Qai QJ Qab Qtl Qna QiH QhE QY QN QG.
Import QcfS QlO QcF Qcu QfR Qb9 FrameIterationWork QjV.
Import QcfT QcfN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Readers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Definition YinC(s:S)lower:= (YimZ L s bs tx lower).
Lemma YinD input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n log+YP<=w2n tx ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->Yjv head msg owns ->YkM head lower L ->1<=lower ->Yrk start lower ->Y1s start lower ->code head=Yi ->YaK 0(globals head) -> (forall x,L x ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) -> (forall x,live_history L head x ->Yan Yaq x=true ->lower<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall x,live_history L head x ->Yan Yaq x=true ->lower<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) ->YinC head lower ->YinA bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start M U Prior Root After Sponge Before Query Fuel Pos Light LaunchReady Code Alloc Runtime Heads Chains Finish;split;[exact Finish|].
intros a b op At Fetch Miss Ar Hash Load92 Writer E Time Edge Origin Seed Done.
destruct(classic(List.In(w2n op)YnS))as[InLog|Nonlog].
2:{ destruct(N.eq_dec(w2n op)93)as[Tstore|Not93].
2:{ destruct(N.eq_dec(w2n op)71)as[SelfOp|Not71].
2:{ destruct(classic(Yimt(w2n op) \/w2n op=84 \/w2n op=85 \/w2n op=255))as[Read|Rest].
2:{ assert(Launch:List.In(w2n op)YoZ).
{
clear - Writer Nonlog Not71 Not93 Rest.
unfold YfP in Writer;unfold YnS in Nonlog.
unfold Yimt in Rest;unfold YoZ.
cbn[List.In]in Writer,Nonlog|-*.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply Nonlog;tauto|exfalso;apply Rest;rewrite<-W;solve[auto 9]|tauto]|]);contradiction. }
assert(CallKind:(w2n op=244 \/w2n op=250) \/ ((w2n op=241 \/w2n op=242) \/ (w2n op=240 \/w2n op=245))).
{ clear -Launch;unfold YoZ in Launch;cbn[List.In]in Launch;intuition congruence. }
destruct Edge as(pre&pc&Prefix&History&On&Iter&Again&Bound&Eq&Pc&NC).
pose proof(evaluate_clock _ _ _ _ E)as Le.
assert(Frame:Yl a=Yl pre)by(rewrite Eq;reflexivity).
assert(Cut:lower<=clock pre)by(rewrite Eq in Le;change(clock b<=clock pre-1)in Le;lia).
assert(AtPre:L pre).
{ destruct Seed as((Heap&Links) &e&r&Fr&Small&Gap&Stack).
split;[split|].
- exact(Ygs a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Frame)Heap).
- exact(Ycb a pre(eq_sym Frame)Links).
- exists e,r;split;[exact Fr|split;[exact Small|split;[exact Gap|]]].
change(Ya6(Yl pre)e r);now rewrite<-Frame. }
subst a.
destruct CallKind as[Kind|Kind].
2:{ destruct(LaunchReady head bs pl rows n bo arr tx log buf msg fence first L Root(fun z Hz=>ex_intro _ owns(conj(proj1(proj1(proj1 Hz)))Query)))as(Selected&Cr&WarmHead&_).
exact(Yime input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first L pre pc b op owns D U Prior Root Prefix(reached_trans _ _ _ _ _ _ Root At)Cut AtPre(Heads pre History On Cut) (Chains pre History On Cut)Fetch E ltac:(lia)Selected Cr WarmHead Query(proj1(proj1(proj1 AtPre)))Miss Writer Pc On Iter Again ltac:(lia)NC Kind(proj1(proj1(proj1 Done)))). }
exact(Yimd input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first L pre pc b(w2n op)owns D U Prior Root Prefix(reached_trans _ _ _ _ _ _ Root At)Cut AtPre(Heads pre History On Cut) (Chains pre History On Cut)Fetch E ltac:(lia)Kind(proj1(proj1(proj1 Done)))). }
destruct Origin as(pre&Prefix&On&Cut&Eq&History).
pose proof(Heads pre History On ltac:(lia))as Active.
pose proof Active as(((ev&rec&tail&root&stack&Exec&Nest&Spill&_) &_) &_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Store ev rec tail(conj Ev(conj Cur Spill))))as Current.
destruct Current as(_&_&_&address&lo&prior&_&Live&Floor&_).
assert(AtPre:L pre).
{ destruct Seed as((Heap&Links) &e&r&Fr&Small&Gap&Stack).
split;[split|].
- exact(Ygs a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)Heap).
- exact(Ycb a pre(eq_sym Eq)Links).
- exists e,r;split;[exact Fr|split;[exact Small|split;[exact Gap|]]].
change(Ya6(Yl pre)e r);now rewrite<-Eq. }
destruct Read as[Read|[LoadOp|[StoreOp|DestroyOp]]].
4:{ destruct Light as(_&_&Ready&_).
replace lower with(lower-1+1)in Ready by lia.
pose proof(YijA start head a b L(lower-1)op 255 _ Root(fun z Past0 O T=>proj1(proj1(Heads z Past0 O ltac:(lia))))Ready Edge At Fetch Miss Writer E DestroyOp)as Cells.
replace(lower-1+1)with lower in Cells by lia.
unfold w2w in Fetch;rewrite DestroyOp in Fetch.
exact(proj2(Yin5 bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower head pre a b owns L D U Prior(reached_trans _ _ _ _ _ _ Root At)Eq Sponge Before After Query(proj1(proj1(proj1 AtPre)))Active Prefix AtPre Store ltac:(lia)Fetch E Cells(ex_intro _ prior(conj Live Floor)))). }
3:{ destruct Light as(_&_&_&_&_&Ready&_).
replace lower with(lower-1+1)in Ready by lia.
pose proof(YijA start head a b L(lower-1)op 85 _ Root(fun z Past0 O T=>proj1(proj1(Heads z Past0 O ltac:(lia))))Ready Edge At Fetch Miss Writer E StoreOp)as Cells.
replace(lower-1+1)with lower in Cells by lia.
unfold w2w in Fetch;rewrite StoreOp in Fetch.
exact(proj2(Yin2 bs pl rows n bo arr tx log buf address msg fence first 0 input ctxt s0 k lower head pre a b owns L D U Prior(reached_trans _ _ _ _ _ _ Root At)Eq Sponge Before After Query(proj1(proj1(proj1 AtPre)))Active Prefix AtPre Store ltac:(lia)Fetch E Code Alloc At Cells(Runtime b Done) (ex_intro _ prior(conj Live(fun _ _=>N.le_0_l _))))). }
2:{ unfold w2w in Fetch;rewrite LoadOp in Fetch.
exact(proj2(Yimx bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower head pre a b owns L D U Prior(reached_trans _ _ _ _ _ _ Root At)Eq Sponge Before After Query(proj1(proj1(proj1 AtPre)))Active Prefix AtPre Store ltac:(lia)Fetch E(ex_intro _ prior(conj Live Floor)))). }
assert(Copy:w2n op=60 ->Yem a).
{ intro Need;exact(proj1(YHi start a pre(proj1 M) (reached_trans _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_introl Need))))). }
exact(proj2(Yimu bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower head pre a b(w2n op)L D U Prior(reached_trans _ _ _ _ _ _ Root At)Eq Read Copy Sponge Active Prefix AtPre Store ltac:(lia)Fetch E(ex_intro _ prior(conj Live Floor)))). }
unfold w2w in Fetch;rewrite SelfOp in Fetch.
destruct Origin as(pre&Prefix&On&Cut&Eq&History).
pose proof(Heads pre History On ltac:(lia))as Active.
pose proof Active as(((ev&rec&tail&root&stack&Exec&Nest&Spill&_) &_) &_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Store ev rec tail(conj Ev(conj Cur Spill))))as Current.
destruct Current as(_&_&_&address&lo&prior&_&Live&Floor&_).
destruct Seed as((Heap&Links) &_).
pose proof(Ygs a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)Heap)as Reg.
exact(proj2(Yimq bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower head pre a b owns L D U Prior(reached_trans _ _ _ _ _ _ Root At)Eq Sponge Before After Query(proj1 Reg) (Ycb a pre(eq_sym Eq)Links)Active Store ltac:(lia)Fetch E(ex_intro _ prior(conj Live Floor)))). }
unfold w2w in Fetch;rewrite Tstore in Fetch.
destruct Origin as(pre&Prefix&On&Cut&Eq&History).
destruct(Heads pre History On ltac:(lia))as(((ev&rec&tail&root&stack&Exec&Nest&Spill&_) &_) &_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Store ev rec tail(conj Ev(conj Cur Spill))))as Current.
destruct Current as(_&_&_&address&lo&prior&_&Live&Floor&_).
destruct(Y9O a bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(items&Rows&_).
destruct Seed as((_&Links) &e&r&Fr&Small&Gap&Stack).
exact(YiS0 input ctxt s0 k a b e r bs pl rows n bo arr tx log buf msg fence first first(n2w 0)address lo items D M(reached_trans _ _ _ _ _ _ Root At)After Fr Gap Small Stack Links Rows Fetch E). }
destruct Origin as(pre&Prefix&On&Cut&Eq&History).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On ltac:(lia))as((Bank&_) &Packet&_).
pose proof(proj1(YHi start a pre(proj1 M)Site Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Yma start pre Yb7 lower M(Yab guestAst _ s0 D)U Prior eq_refl(reached_trans _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as Arena.
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Store ev rec tail(conj Ev(conj Cur Spill))))as Current.
destruct Current as(_&_&_&address&lo&prior&_&Live&Floor&_).
exact(proj2(Yimo bs pl rows n bo arr tx log buf address msg fence first lo start pre a b op M Site InLog Fetch Eq Bank Packet Store Arena Copy After E(ex_intro _ prior(conj Live Floor)))).
Qed.
End Readers.
End QcfU.
Module QcfV.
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
Import Qkf QfL Qx0 QoD Qau Qat.
Open Scope N_scope.
Section Pin.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation P:=(YhG bs pl rows n bo arr tx log buf address msg fence first lo(F:=F)).
Lemma YinE s ws kb X:w2n tx<=lo ->Yjh s bs pl rows n bo arr tx log buf msg fence first ws kb X ->P s ->exists item,Ydh(item,(lo,address))s bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Low(RT&item&addr&inner&Cache&Gaps&Disjoint&High&Rows&Away)Prior.
assert(addr=address).
{ pose proof Rows as(_& (_&_&_& (hp&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_) &_).
pose proof Prior as(_& (_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(YiTN s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner Rows Prior)as(keep&Start&Sub).
exists item;split;[exact RT|].
exists item,address,keep;refine(conj Cache(conj Gaps(conj Disjoint(conj High(conj _(conj _(conj eq_refl eq_refl))))))).
- unfold Yrz;cbn[fst snd];now rewrite N.max_r.
- intros q I;exact(Away q(Sub q I)).
Qed.
Lemma YinF t ws kb X item:Ydh(item,(lo,address))t bs pl rows n bo arr tx log buf msg fence first ws kb X ->P t.
Proof.
intros(_&it&addr&keep&_&_&_&_& (reg& (count&Result) &Floor) &_&_&Eq).
change(addr=address)in Eq;subst addr.
exists reg;split;[exists count,keep;exact Result|].
intros ptr Registered;exact(N.le_trans _ _ _(N.le_max_r _ _) (Floor ptr Registered)).
Qed.
End Pin.
End QcfV.
Module QcfW.
Import Qcn QaA Qap.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import Qeb BBCopy BBPc Qe5 Qat Qcn FrameIterationWork Qa5 Qbr QaR QaI QbF Qai QaA QJ Qab QiH QhE QcUa Qpg Qgw QcUe QqO Qjp QcS5 QY QaL QaQ QN QG Qap Qcu.
Import QcVU Q6n Qji Qqe QdU QjP QqM QcVW Qqv QcR2 QfL QcSB Qj1 QcVp QcW1 QcW8 Qht.
Import Qkf Qrc QcfV Qtl QcfR QcTT QoD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Launch.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation P:=(YhG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Definition YinG(head:S)(lower:N)(Live:S->Prop):=forall x y,live_history Live head x ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<clock y ->Live x ->Live y ->P x -> (forall j,YbE(dec_clock x)y j ->P y).
Theorem YinH input ctxt s0 k head high owns(Live Base:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n tx<=lo ->Yjv head msg owns ->Y1s start lower -> (forall x,Live x ->YZ x bs tx msg fence first owns/\ Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) -> (forall x,Live x ->Base x) ->YinG head lower Base ->Yimj bs pl rows n bo arr tx log buf address msg fence first lo head lower Live Yin6.
Proof.
intros D start lower U Prior Root Floor Query LaunchReady Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
split;[exact(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)|].
intros pc b a At E F CutEnd(End&Pc&NC)Pa Miss op Fetch Stack Rest Cases.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
pose proof(Heads pre History On ltac:(lia))as Head.
assert(Old:YrW start bs pl rows n bo arr tx log buf msg fence first pre).
{ destruct(proj1(proj2 Head))as(Full&St&Own&Order).
exact(conj Full(conj St(conj Own(conj Order(Chains pre History On ltac:(lia)))))). }
assert(Writer:List.In(w2n op)YfP).
{ clear - Cases;unfold Yin6,YoZ in Cases;unfold YfP.
cbn[List.In]in Cases|-*;tauto. }
destruct(YaD YF YR(dec_clock pre))as(j&W).
destruct(YiVn input ctxt s0 k head high bs pl rows n bo arr tx log buf msg fence first owns Live D Root U Prior Query Tables LaunchReady pre y j Prefix On Run Enabled(N.lt_le_incl _ _ Time)W Lx Ly Old Head pc b op(NC j)Pc(reached_trans _ _ _ _ _ _ Root At)Fetch E End Rest Writer Cases)as(_&_&ws&kb&X&Bundle&Preserve).
destruct(YinE bs pl rows n bo arr tx log buf address msg fence first lo a ws kb X Floor Bundle Pa)as(item&Pin).
exact(YinF bs pl rows n bo arr tx log buf address msg fence first lo b ws kb X item(Preserve _ Pin)).
Qed.
End Launch.
End QcfW.
Module QcfX.
Import QcfK Qda Qaf QaA Qap.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import BBCopy BBPc Qat FrameIterationWork Qa5 Qcs Qbr QaR QQ QaI QbF QaA QJ Qab QiH QhE QcUa Qpg Qgw QcUe QqO QcS5 QN Qap.
Import QcVU Q6n Qji Qqe QdU QjP QqM QcVW Qqv QcR2 QfL QcSB Qj1 QcVp QcW1 QcW8 Qht.
Import Qkf Qrc QcfV Qtl QcfR QcTT QoD QcfW QcWT QcWH Qy9 Qk8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Launch.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation P:=(YhG bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Theorem YinI head lower(Live:S->Prop)start:mapped head ->w2n tx<=lo ->YiWd start head lower bs pl rows n bo arr tx log buf msg fence first Live -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) ->YinG bs pl rows n bo arr tx log buf address msg fence first lo head lower Live.
Proof.
intros M Floor Actions Heads Chains x y History Prefix On Run Enabled Time Lx Ly Px j Clean.
destruct(classic(Yl y=Yl x))as[Same|Diff].
{ exact(YWL x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Px). }
destruct(YaD YF YR(dec_clock x))as(cost&Work).
pose proof(YJ _ _(proj1 M)_ _(Yck head x Prefix))as Code.
pose proof(YCe(dec_clock x)y cost j Code Run Work Clean)as Actual.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x History On ltac:(lia))as Head.
assert(Old:YrW start bs pl rows n bo arr tx log buf msg fence first x).
{ destruct(proj1(proj2 Head))as(Full&St&Own&Order).
exact(conj Full(conj St(conj Own(conj Order(Chains x History On ltac:(lia)))))). }
destruct(Actions x y cost Prefix On Run Enabled(N.lt_le_incl _ _ Time)Work Lx History Ly Old Head Diff Actual)as(_&_&_&ws&kb&X&Bundle&Preserve).
destruct(YinE bs pl rows n bo arr tx log buf address msg fence first lo x ws kb X Floor Bundle Px)as(item&Pin).
destruct(Preserve _ Pin)as(w&k&Y&Post).
exact(YinF bs pl rows n bo arr tx log buf address msg fence first lo y w k Y item Post).
Qed.
Theorem YinJ head lower(Live:S->Prop)start:mapped head ->YiWd start head lower bs pl rows n bo arr tx log buf msg fence first Live -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) ->YimZ Live head bs tx lower.
Proof.
intros M Actions Heads Chains x y History Prefix On Lx Run Enabled Time Ly j Clean.
destruct(classic(Yl y=Yl x))as[Same|Diff].
{ exact(Yd3 x x y bs tx Same(Yji x bs tx)). }
destruct(YaD YF YR(dec_clock x))as(cost&Work).
pose proof(YJ _ _(proj1 M)_ _(Yck head x Prefix))as Code.
pose proof(YCe(dec_clock x)y cost j Code Run Work Clean)as Actual.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x History On ltac:(lia))as Head.
assert(Old:YrW start bs pl rows n bo arr tx log buf msg fence first x).
{ destruct(proj1(proj2 Head))as(Full&St&Own&Order).
exact(conj Full(conj St(conj Own(conj Order(Chains x History On ltac:(lia)))))). }
destruct(Actions x y cost Prefix On Run Enabled(N.lt_le_incl _ _ Time)Work Lx History Ly Old Head Diff Actual)as(_&_&Snap&_).
exact Snap.
Qed.
End Launch.
End QcfX.
Module QcfY.
Import Qb9 Qu0.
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
Import QaC Qb7 Qat QT QU Qcb Qkh Qa5 QaG Qbr QaR QaI Qai Qee QJ QaW Qab QeF QcY8 QhE Qpg Qgw QcYj Qcf Qfp QY QN Q9t QG Qay QcTT Q1u QXv QoD QQ Qah Qac Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YinK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first x(packet:word 64) (Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdQ start sys bs arr ->w2n bs+80<=w2n(YD bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YE launch child ->Yko launch child ->Yc7 launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Yce launch driver head ->w2n cell+8<=w2n bs ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->live_history Live head x ->Yan Yaq x=true ->lower<clock x -> (forall a,Live a ->Ycp a) -> (forall address,YGw head tx log address ->YiQ9 head lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Live) ->forall t before,Yian x t before bs pl rows n bo arr tx log buf msg fence first ->YpC(w2n packet+96)t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Base Before Hist On Time Placed Edges t before Get.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
assert(Seed:exists address,YGw head tx log address).
{ refine(YicH input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _).
intros m te key lo top _ _ _ Tables _ _ _ _.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tx&_).
intros depth dispatch ended v.
exact(YibV input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after tx depth dispatch ended v D Out To U P Cut Run Prior Cell Tail Tx). }
destruct Seed as(address&Seed).
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Tail At)as Site.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Tm:lower<=clock launch).
{ pose proof(YaP _ _ _ _ Site)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:YC QG.entry_call start(lower+1))by(intros p x0 f args b ls sh C0 S B E L;exact(U p x0 f args b ls sh C0 S B E ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))by(intros tag x0 sp fp S B;exact(P tag x0 sp fp S ltac:(lia))).
destruct(Yd8P input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U1 P1 Entry Tm Active Group Call)as(en&mid&rv&h&last&result&_&_&_&Visit&_&_&_&Tables).
pose proof(YXt sys h head(YJ _ _(proj1 M)_ _ Sys) (reached_trans _ _ _ _ _ _ Site Visit)(reached_trans _ _ _ _ _ _ Site Head))as Eq;subst h.
pose proof(Yeth bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) (Tables Quiet) (fun _ _ H=>H)Base Seed)as Init.
apply Get;exists address.
exact(YiQA head lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Live(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry Head))Base Before(proj1(proj2(proj2 Seed))) (proj1(proj2 Seed))Init Placed(Edges address Seed)x Hist On Time).
Qed.
End QcfY.
Module Q25.
Import Q2Q QZa.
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
Import Qdr QbW QkZ Qab Qau Qae.
Open Scope N_scope.
Import Qqx Qew Qcx.
Definition YinL(u:state 64 HostMemory.HostMemory)bs arr:=YilU u bs arr/\exists dir,Ylv u dir/\ ((forall buf tab,FLOOKUP(globals u)Ybt=Some(ValWord buf) ->FLOOKUP(globals u)(Yaf true)=Some(ValWord tab) ->w2n tab+88<=w2n buf) ->YhaO u u bs arr) /\ (forall buf,FLOOKUP(globals u)Ybt=Some(ValWord buf) ->forall hp w q,Yn u hp ->YbY u hp w q ->Yiq bs buf q).
Lemma YinM(u v:state 64 HostMemory.HostMemory)bs arr:Yl v=Yl u ->YinL u bs arr ->YinL v bs arr.
Proof.
intros Frame(Saved&dir&Layout&Header&Order).
split;[exact(YilV u v bs arr Frame Saved)|].
exists dir;split;[exact(Yhaf u v dir Frame Layout)|split].
{ intros Bound;refine(YhaQ u v u v bs arr Frame _ _).
- now rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals v=globals u).
- apply Header.
intros buf tab;specialize(Bound buf tab).
rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals v=globals u)in Bound;exact Bound. }
intros key Name hp w q.
rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals v=globals u)in Name.
change(Yn(Yl v)hp ->YbY(Yl v)hp w q ->Yiq bs key q).
rewrite Frame;exact(Order key Name hp w q).
Qed.
End Q25.
Module QcfZ.
Import QxB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QxD QQ QaI Qdj Qfx QmW Qac QaA Qbn Qhk QJ Qaj Qap Qab Qau QT2 Qeh QkZ Qks Qa7 Qar QbW Qae QN QZ Qlz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YinN {F}(s t:state 64 F)dir ceiling:mapped s ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) -> (forall hp,Yn s hp ->forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YdF s dir ceiling ->YdF t dir ceiling.
Proof.
intros M D B G Ac Ix Frame(hp&parts&records&zones&Dir&Pieces&Idx&Lists).
pose proof(proj1 Dir)as H.
assert(Top:Yn t hp)by(unfold Yn;now rewrite G).
assert(Keep:forall b len,YeE s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len P a(L&R);destruct(YnP _ _ _ _ _ _ Dir b len P)as(_&_&End).
apply(Frame hp H);lia. }
exists hp,parts,records,zones;split.
- exact(Yp0 s t hp hp dir parts parts records zones Dir M D B Top(N.le_refl _)(or_introl eq_refl)Ac Keep).
- split.
+intros b len P;exact(Pieces b len(YwD s t hp hp dir parts parts records zones Dir Keep b len P)).
+split;[|exact(YhYt s t hp dir parts records zones ceiling Lists Keep)].
intros item Name(Lo&Width&Wide&Content)b len P;rewrite Ix in Name.
refine(Idx item Name(conj Lo(conj Width(conj Wide _)))b len P).
refine(Yf3 t s hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)_).
intros x n a S(L&R);destruct(YhH _ _ _ _ _ _ Content Lo Wide x n S)as(_&_&End).
symmetry;apply(Frame hp H);lia.
Qed.
Lemma YinO {F}(s t:state 64 F)child msg te area:mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->Yht s msg te ->evaluate(preparation,s)=(None,t) -> (forall dir,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->YdF s dir area) -> (forall depth dispatch ended v,reached preparation s Ya0 depth ->Yx depth=Yx s ->reached Ya0 depth YaL dispatch ->Yl dispatch=Yl depth ->evaluate(YaL,dispatch)=(Some(panSem.Return v),ended) ->forall dir,FLOOKUP(globals ended)(strlit "bal_accounts")=Some(ValWord dir) ->YdF ended dir area) ->forall dir,FLOOKUP(globals t)(strlit "bal_accounts")=Some(ValWord dir) ->YdF t dir area.
Proof.
intros M(Rec&Ev&_)Link(Size&_&Env&Zero)Run Seed Keep dir Account.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(YaD YF preparation s)as(k&Work).
destruct(YCs s t k(proj1 M)Run Work)as[(MG&_)|(depth&finish&rv&j&Code&InData&Body&_&OutData&_&_&At)].
{ injection MG as Mem Gl;rewrite Gl in Account.
exact(YinN s t dir _ M D B ltac:(now rewrite Gl)ltac:(now rewrite Gl)ltac:(now rewrite Gl) (fun _ _ a _=>f_equal(fun m=>m a)Mem)(Seed dir Account)). }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
assert(E:Yj depth msg 8=Word te)by(unfold Yj;now rewrite Mem).
assert(Z:Yj depth te 152=Word(n2w 0))by(unfold Yj;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycm depth child 112 Md Rec);[lia|reflexivity]).
destruct(YRl false depth finish child msg te rv Code Ed Dom L E Z Body)as(en&last&v&Site&Init&Call&End).
specialize(Keep depth en last v At ltac:(unfold Yx;now rewrite Mem,Gl)Site Init Call).
pose proof(path_mapped _ _ _ _ Md Site)as Me.
pose proof(YI _ _ _ _ Call Me)as Ml.
assert(G:globals t=globals last)by(rewrite Names;exact(f_equal(@globals _ _)End)).
rewrite G in Account.
refine(YinN last t dir _ Ml _ _ ltac:(now rewrite G)ltac:(now rewrite G)ltac:(now rewrite G)_(Keep dir Account)).
- rewrite D.
exact(eq_trans(proj2 M) (eq_sym(proj2 Ml))).
- destruct(evaluate_invariants _ _ _ _ Call)as(_&_&Byte&_).
rewrite B,Byte,(f_equal(@be _ _)Init:be en=be depth).
symmetry;exact(QT2.reached_byte_order _ _ _ _ At).
- intros hp H a L0;rewrite Back;exact(f_equal(fun x=>memory x a)End).
Qed.
End QcfZ.
Module Qcfa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qb7 QDf Qat QZ QT QlZ QU Qcb Qdg Q8P Q5G Qan Qaa QaK QaI Qa9 Qno Qfx QmW Qai Qazn Qaf Qbo7 QJ Qfp QY QN QG Qae Qbs QXw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YinP input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x post child m te0 transaction lg buffer edge top:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA x ->opened_child_layout x child ->Yj x child 112=Word m ->Yht x m te0 ->Ygk x m bs ->Ydq x child m ->Yc7 x bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)m edge top ->Yal bs transaction ->w2n YG<=w2n bs ->evaluate(preparation,x)=(None,post) ->Ya x(strlit "msg")m/\YbD post m.
Proof.
intros D start Out Site U P Cut Run S CellFit Hit Lay MsgSlot Empty Inputs Handle Group Order Floor Prep.
destruct(YebU input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(process&mid&frame&msg&te&wrapper&tx&log&buf&address&fence&first&ak&hpP&Wr&Pr&Body&Time&Msg&Env&Active&W&Fields&S152&S160&E1&E2&Hp&L1&L2&L3).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Wr Pr)))as Root.
assert(U1:YC QG.entry_call start(lower+1))by(intros p x0 f args b ls sh Pairs At Call Ent Enough;exact(U p x0 f args b ls sh Pairs At Call Ent ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))by(intros tag x0 sp fp A B;exact(P tag x0 sp fp A ltac:(lia))).
destruct(YeZY input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)address D U1 P1 Root Msg Env Active Fields Body Time)as(after&last&Visit&RunTail&_& (rec&Cur&Rs&Rd) & (_&Name) &Layout&_&Link&_&_&hp&Post&Fr&_&_).
pose proof(YDl process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp W Fr)as ActiveAfter.
destruct Fr as[Hb Ha _ _ _ _ Dom _ Keep].
assert(Eh:hp=hpP)by(unfold Yn in*;rewrite Hp in Hb;injection Hb as E0;exact(eq_sym E0));subst hp.
assert(Slot:forall off t,off+8<=176 ->Yao process msg off t ->Yao after msg off t).
{ intros off t Lo0(Dm&Cm);split;[rewrite Dom;exact Dm|unfold Yj in*;rewrite Keep;[exact Cm|]].
rewrite Yo by(pose proof(w2n_lt hpP);lia);lia. }
assert(Root0:forall t,w2n t+88<=w2n hpP ->Yej process t ->Yej after t).
{ intros t Fit0 E0;unfold Yej,Yj in*;rewrite Keep;[exact E0|].
rewrite Yo by(pose proof(w2n_lt hpP);lia);lia. }
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Sys.
pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys)as C.
assert(x=after).
{ apply(YOO sys x after C).
- exact(reached_trans _ _ _ _ _ _ Hit(Yrf x)).
- exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Wr(reached_trans _ _ _ _ _ _ Pr Visit))(Yrf after)). }
subst x.
pose proof(proj1(proj2 Lay))as E;rewrite(proj1(proj2 Layout))in E;injection E as<-.
rewrite Link in MsgSlot;injection MsgSlot as<-.
split;[exact Name|].
pose proof(proj2(Slot 152 first ltac:(lia)S152))as Wa.
pose proof(proj2(Slot 160 ak ltac:(lia)S160))as Wz.
destruct(YecE after bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)msg edge top first Group Wa(Root0 first ltac:(lia)E1))as(h1&a&H1&Ta&A&Small).
destruct(YecF after bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)msg edge top ak Group Wz(Root0 ak ltac:(lia)E2))as(h2&z&H2&Tz&Z).
assert(T:lower<=clock(snd(evaluate(body,sys))))by(rewrite Run;exact Cut).
destruct(YecG 152(or_introl eq_refl)input ctxt s0 k sys after post lower frame msg te0 bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)edge top h1 a D Sys Hit U P T Lay Link Empty Inputs Group Order Floor Handle Ta ltac:(rewrite A;exact Wa)H1(fun _=>Small)Prep)as(_&_&_&_&_&_&_&KeepA&_).
destruct(YecG 160(or_intror eq_refl)input ctxt s0 k sys after post lower frame msg te0 bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)edge top h2 z D Sys Hit U P T Lay Link Empty Inputs Group Order Floor Handle Tz ltac:(rewrite Z;exact Wz)H2 ltac:(intros F;discriminate F)Prep)as(_&_&_&_&_&_&_&KeepZ&_).
change(w2n msg+176<=w2n(theWord(Yj post msg 152)) /\w2n(theWord(Yj post msg 152))+88<=w2n(theWord(Yj post msg 160))).
rewrite KeepA,KeepZ,A,Z;exact(conj L1 L2).
Qed.
End Qcfa.
Module Qcfb.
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
Import QaD Qcc Q9V QbL Qah Qhz QbK QQ Qac Qbn Qbl Qak Q1u Qc6V Qb7 Qat QT Qag Qcb QQT Q5G QaG Qb5P QcYf Qbo6 QaI Qfx Qai Q3X Qee Qaf Qbo7 QJ QaW Qcf Qfp QY QN QG QXw Qab Qaa QhF QcfZ QcY7 QcY8 Qb5o QbW Qad Qae Qcfa Qno QU Qlz Qmi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Example child_tail_ts:keeps_key(strlit "ts")YeWe YaA=true.
Proof. vm_compute;reflexivity. Qed.
Local Example catalog_start_keys:Yeta(strlit "bal_accounts")=true/\ Yeta(Yaf false)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YinQ input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch launched head child tx log dir area:Yiu sys(Yc0 area) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA after ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YE launch child ->Yko launch child ->FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->reached Yce launch driver head -> (forall hp,Yn launch hp ->w2n hp<=scratchStart) ->FLOOKUP(globals head)(strlit "bal_accounts")=Some(ValWord dir) ->YdF head dir(Yc0 area tx) /\ (forall m,Ya after(strlit "msg")m ->YbD head m).
Proof.
intros SeedArea D start Out To U P Cut Run Prior Cell Tail J At Call Active Quiet T Head Cap Account.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
assert(M:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ M _ _ Sys)as C.
pose proof(YJ _ _ C _ _ Tail)as A.
destruct(YicD input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out To U P Cut Run Prior Cell)as(process&other&last&frame&msg&te&tx0&log0&buf&address&fence&first&En&Child&Ret&Layout&Link&Empty&Tables&Inputs&Handle&Fields&OldFloor&Order).
assert(other=after).
{ apply(YOO sys other after C).
- exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ En Child)(Yrf other)).
- exact(reached_trans _ _ _ _ _ _ Tail(Yrf after)). }
subst other.
destruct(proj2(proj2 Layout))as(rec&Cur&Gap).
destruct(YebV after last _ rec A Cur Ret)as[(r&failed&Fail)|(post&u&z&Prep&Launch&Body&Words&Gl&Dom&Byte)].
{ destruct(YhVJ after head A(reached_trans _ _ _ _ _ _ At Head))as(q&Hit).
destruct(Ygyp after q A Hit)as(mid&Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(reached_trans _ _ _ _ _ _ Tail At)as Site.
pose proof(Ygyn sys u launch C(reached_trans _ _ _ _ _ _ Tail Launch)Site)as Same;subst u.
rewrite Call in Body;injection Body as FrameEq _;subst frame.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(proj1(forallb_forall _ _)miss_layout_keys(strlit "ts")ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(Yaj _ _ Closed _ _ _ _ A child_tail_ts At)),Ts in T;injection T as ->.
pose proof Fields as(_&_&_&J0&_).
rewrite(proj1(YQi start out after sys _ _ M Out(reached_trans _ _ _ _ _ _ To Tail)To)),J in J0.
injection J0 as<-.
assert(Time:lower<=clock launch).
{ pose proof(YaP _ _ _ _ Site)as B;rewrite Run,Call in B;cbn[snd]in B.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
assert(Map:mapped start)by exact(conj M(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys Tail)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(path_mapped _ _ _ _ Map Entry)as Ms.
destruct(YYg input ctxt s0 k lower launch child D U1 P1 Entry Time Active)as(r&Fr&Cr&Floor&Bound).
pose proof(YMz after post A Prep(strlit "cur_cont")(or_intror eq_refl))as K.
rewrite Gl,K,Cur in Cr;injection Cr as<-.
assert(Lim:forall d,FLOOKUP(globals post)(strlit "bal_accounts")=Some(ValWord d) ->YdF post d(Yc0 area tx)).
{ refine(YinO after post child msg te(Yc0 area tx)Ma Layout Link Empty Prep _ _).
- intros d Name;exact(YibR input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx d(Yc0 area)SeedArea D Out To U P Cut Run Prior Cell Tail Ts Name).
- intros depth dispatch ended v Depth Data Hit SameFrame Eval.
exact(proj2(YibU input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx depth dispatch ended v area SeedArea D Out To U P Cut Run Prior Cell Tail Ts Depth Data Hit SameFrame Eval)). }
assert(Ready:forall d,FLOOKUP(globals launch)(strlit "bal_accounts")=Some(ValWord d) ->YdF launch d(Yc0 area tx)).
{ intros d Name;rewrite Gl in Name.
refine(YinN post launch d _(YI _ _ _ _ Prep Ma)Dom Byte ltac:(now rewrite Gl)ltac:(now rewrite Gl)ltac:(now rewrite Gl)_(Lim d Name)).
intros hp H a L;assert(Hi:w2n hp<=scratchStart)by(apply Cap;unfold Yn;now rewrite Gl).
apply Words;intro E;subst a;rewrite Yo in L by(pose proof(w2n_lt child);lia);lia. }
destruct(YecI _ _ _ Call)as(next&Start&Rest).
assert(Step:reached Yce launch YpA next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Start]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaE drive(panLang.Return(Var Local(strlit "child")))next launched _ eq_refl Rest)as(back&Drive&ReturnLast).
destruct(Ydi next back None _ _ Drive)as(q&ds&rt&retvalue&drvlast&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mn)Fd Look)as ->.
set(actual:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Yce launch driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(EmptyL:empty_word launch)by exact(YeQ input ctxt s0 k _ _ launch(strlit "evm_empty")D Entry ltac:(cbn;auto)).
assert(Cells:Yd4 child)by(apply Ylw;rewrite<-(proj2 Ms);apply(Ycm launch child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
assert(Eq:head=actual).
{ exact(YXt sys head actual C(reached_trans _ _ _ _ _ _ Site Head)(reached_trans _ _ _ _ _ _ Site Rhead)). }
subst head.
assert(CurL:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl,K,Cur.
destruct(YecH launch next child rec Ms Active CurL Floor Bound Cells EmptyL(or_introl Quiet)Start)as(Low&Heap&_&Domain&OrderB).
pose proof(Yetc launch next child rec _ Ms Active CurL Floor Bound Cells EmptyL Quiet(proj1 catalog_start_keys)Start)as Ac.
pose proof(Yetc launch next child rec _ Ms Active CurL Floor Bound Cells EmptyL Quiet(proj2 catalog_start_keys)Start)as Ix.
change(FLOOKUP(globals next)(strlit "bal_accounts")=Some(ValWord dir))in Account;rewrite Ac in Account.
split.
{ refine(YinN launch actual dir _ Ms Domain OrderB Heap Ac Ix _(Ready dir Account)).
intros hp H a L;apply Low;specialize(Cap hp H);lia. }
intros m LocalMsg.
destruct(YinP input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after post child msg te _ _ buf fence first D Out To U P Cut Run Prior Cell Tail Layout Link Empty Inputs Handle Tables Order OldFloor Prep)as(Name&Warm).
unfold Ya in Name,LocalMsg;rewrite Name in LocalMsg;injection LocalMsg as<-.
destruct Tables as(hp&os&fs&warms&_&_&Hi&_&_&_&Fit&Top&_).
change(w2n Yy)with scratchStart in Hi.
refine(YrU post actual msg ltac:(pose proof(w2n_lt hp);lia)_ Warm).
intros a[_ End];change(memory next a=memory post a).
rewrite Low by lia;apply Words;intro E;subst a.
rewrite Yo in End by(pose proof(w2n_lt child);lia);lia.
Qed.
End Qcfb.
Module Qcfc.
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
Import HostMemory.
Import Qeb QfR Qe5 Qg6 Qat QU Qdw QbZ Qd5 QaF FrameIterationWork Qa5 QbR QaG Qnh QaR QaI QbF Qji Qai Qb9 QpS Qcp QJ Qab Qaj Qccr Qfo Qk9 Qccx QlO QiH QhE QlL QcF QjV QY QN Qar Qau QG Qa3 Qae Qcu Qad.
Import QyX Qay.
Import Qna BBCopy QbI.
Import Qccz Ql6 Qgz Qcd0 QoW QdU Qk0 Qjp Qj1 QaC QvL Qah QeY Qcd1 QdQ QgB Qge Qac Qao QuY Qd7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfv dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yrw x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YA b len a ->memory y a=memory x a).
Definition history_other_dispatch(s:state 64 HostMemory.HostMemory)lower:= (forall a b(op:word 8),YxG L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfP -> ~List.In(w2n op)YnS ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdR L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->w2n op<>71 ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->w2n op<>84 -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\0<Ybk a ev 16) ->Yx a<>Yx s ->w2n op<>85 ->Keep a b).
Definition history_after_account(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<clock b ->YdR L s a(lower+1) ->L a ->L b ->Limit a ->forall ep,evaluate(QdQ.epilogue_call,a)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq a Yf8 ep ->evaluate(Yf8,ep)=(None,b) ->forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->YA base len p ->memory b p=memory ep p) /\ history_other_dispatch s lower.
Theorem history_account_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->Yjv head msg owns -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->panSem.code start=Yi ->YkM head lower L ->Yrk start(lower+1) -> (forall x,live_history L head x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall c len,sel c len ->owns c len) -> (forall c len,sel c len ->24<=len/\w2n c+len<=w2n tx) -> (forall a,YdR L head a lower ->exists frames,YfX bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall a,YdR L head a(lower+1) ->Yf2 sel a) ->history_after_account head lower ->history_after_self bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Bounds Query Sub CodeStart Fuel Lights Heads Incl Sizes Stored ClearCache(Fin&Sites).
split.
{ intros a b At Done Run Time Origin Live Next LimitA.
assert(Here:YdR L head a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Stored a Here)as(frames&Storage).
exact(history_finish_words bs pl rows n bo arr tx log buf msg fence first dir floor sel a b frames(path_mapped _ _ _ _(conj CodeStart(Qah.YQ _ _ _ D)) (reached_trans _ _ _ _ _ _ Root At)) (proj2(proj1 Live))Bounds Storage Done Run(Fin a b At Done Run Time Origin Live Next LimitA) (fun p len S=>proj1(Sizes p len S))LimitA). }
destruct Bounds as(_&JL&BO&_).
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff.
assert(Cases:((((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84) \/ (w2n op=85/\forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->YxL(lower+1)a ev rec)) \/Keep a b).
{ destruct(classic(((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84))as[Kind|Else];[left;now left|].
destruct(N.eq_dec(w2n op)85)as[Yes|No85].
- left;right;split;[exact Yes|].
destruct Lights as(_&_&_&_&_&Ready&_).
exact(YijA start head a b L lower op 85 _ Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Ready Edge0 At Fetch No Writer E Yes).
- right;exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self ltac:(tauto)ltac:(tauto)ltac:(tauto)ltac:(tauto)ltac:(tauto)Operands Diff No85). }
destruct Cases as[Kind|Done];[|exact Done].
pose proof(ClearCache a Origin)as Away.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygs a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycb a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya6(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YE in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfN input ctxt s0 k a bs tx D(reached_trans _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaI pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Ygw pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yho start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yi3 pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(Copy:w2n op=60 ->Yem a).
{ intro Code;exact(proj1(YHi start a pre CodeStart(reached_trans _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_introl Code))))). }
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof WordIn as(Low&High);change(w2n Yy)with scratchStart in Max.
destruct Kind as[Kind|(Byte85&Memory)].
2:{ rewrite Byte85 in Fetch.
assert(Here:YdR L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Storage).
assert(Target:YjH bs tx msg fence first pre ev).
{ destruct(classic(YtK pre ev rec tail))as[Saved|Missing].
- exact(YuJ pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuT head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (YuU head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
refine(history_store_dispatch input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames sel D(reached_trans _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)_ _(proj2(proj1 Live)) (YfD bs tx msg fence first pre a ev Eq Target)ltac:(lia) (Memory ev rec Entry Fr Space)BufA Bl _ End Storage(Yet a bs tx msg fence first sel owns R Incl)Away(fun p len0 Q=>proj2(Sizes p len0 Q))Sponge(Yet b bs tx msg fence first _ owns(proj1(proj1(proj1 Next)))Sub)c len addr Own ltac:(lia)WordIn).
{ intros p0 s1 f args body ls sh Ok Get Call Ent Cut1;exact(U p0 s1 f args body ls sh Ok Get Call Ent ltac:(lia)). }
{ intros tag st scratch frame Reach Cut1;exact(P tag st scratch frame Reach ltac:(lia)). }
exact(YwU input ctxt s0 k a bs tx log D(conj CodeStart(Qah.YQ _ _ _ D)) (reached_trans _ _ _ _ _ _ Root At)Bs Ts Jname Fit). }
destruct Kind as[Kind|Byte].
2:{ rewrite Byte in Fetch.
assert(Here:YdR L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Owner&_).
exact(history_sload input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak D(reached_trans _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)U P ltac:(lia)BufA Owner sel Away Sizes owns R c len addr(Incl c len Own)Own ltac:(lia)WordIn). }
refine(history_account_cell input ctxt s0 k a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D Kind Copy BufA(reached_trans _ _ _ _ _ _ Root At)U P Sponge Nest Xa Res Handles(proj2 Links)Fetch E ltac:(lia)Order addr ltac:(lia)ltac:(lia)_).
split;[reflexivity|exists owns;split;[exact R|split;[lia|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End Qcfc.
Module Qcfd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbW QT Qa2 QU Qrn Qao QaY Qcm QQ Q61 Qaf QJ QBh Qab Qbl QN QJj Qae Qaz Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import lemmas.
Import extra.
Local Definition deposit_hash_statement:=discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false;strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key(preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.
Import alignment.
Theorem YinR {F}(s t:state 64 F)hp n st pad frontier ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "code_len")n ->Yb5 s st pad frontier ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin,reached(Yh guestFn_set_code)s Yjc en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ Yn en(Yac hp(n2w 32)) /\w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy/\ (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false;strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\ memaddrs en=memaddrs s/\be en=be s/\ (forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\ evaluate(Yjc,en)=(Some(panSem.Return ret),fin) /\Qab.Yl t=Qab.Yl fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&val&z&last&Args&Look&_&Al&At&Tail& ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(YdU en z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
change(Yn s p)in P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in*;destruct(YdE q rest c last ret(Ync q eq_refl)Tail)as(u&Hash&Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:Yb5 c st pad frontier).
{ destruct Scratch as(St&Pd&Rest);unfold Yb5;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
destruct(Ydi c u None _ _ Hash)as(hbody&hls&hsh&hval&hfin&Hen&Hrun&Hframe&Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs&pc&ls&sh&v&mid&fin&_&L&_&Eq&Hit&Updates& ->).
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(YPi(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya en k w).
{ intros k w Ne H;unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm&_&Bm&_).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(YbP k _(@YbL F k 6)deposit_hash_statement(All k K)c u None(YJ _ _(proj1 M)_ _ At)Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du&_&Bu&_).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V(strlit "h")hp ltac:(discriminate)D)|split;[exact(V(strlit "code_len")n ltac:(discriminate)Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold Yn;rewrite Ge,(Keys _(or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St&Pad&Ast&Ap&Sp&Pf).
eapply(Yfqf c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YJ _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yy);lia.
Qed.
End Qcfd.
Module Qcfe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import lemmas.
Import extra.
Import QZ QT QbLv Q6m Qa2 QU Qaa Qao QcT QrP QQ Qac QbLx QbB Qaf QJ QBh Qab Qbl QY QN QbLw QJj Qae Qbs QajE Qaz Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YinS {F}(s t:state 64 F)hp hash ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "h")hash ->evaluate(Y0p,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached Y0p s(Yh guestFn_modify_state_commit)en/\ (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\ Ya en(strlit "a")hp/\table_heap_frame s en hp(Yac hp(n2w 56)) /\ (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\ evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yl t=Yl fin/\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold Y0p in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(YdE q rest s _ _(Ync q eq_refl)Run)as(u&Copy&Tail);pose proof(reached_child Y0p s _ _ _ _(reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(Ydan s u(strlit "a")hp M H Al Fit Copy)as(Au&End&_&Fm&HighCopy).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Ymr(strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(YdE q rest u _ _(Ync q eq_refl)Tail)as(v&Put&Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(Ybh u _ _ _ Au)).
destruct(ProofBatch0088.QbLv.YfqX u v(increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc&G&W).
destruct(evaluate_invariants _ _ _ _ Put)as(D&_&Bt&_).
assert(Updated:table_heap_frame s v hp(Yac hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold Yn;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite Yo in Bound by(pose proof(w2n_lt Yy);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(YdE q rest v _ _(Ync q eq_refl)Next)as(z&Commit&Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(Ydi v z None _ _ Commit)as(p&ls&sh&value&fin&Ent&Body&Last&Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args&Get&Look&Tick).
assert(Fs:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:Ya v(strlit "a")hp)by(unfold Ya;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as<-|discriminate Get].
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(YpX _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _(conj Body(conj Last _))))))).
- intros key Key;unfold Ya in Key;rewrite Loc,(Ymr(strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as<-;reflexivity.
- eapply(Yd31 s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(YbP key _(YbL key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(Yac hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite Yo in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import extra.
Import Parameters.
  Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=Yjc.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->Yl y=Yl x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top -> (forall k,List.In k[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(Yh guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=Word tab ->P x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.
Theorem YinT t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If Y66 YIY panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]YfqY).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall(u v:state 64 F)w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(YdE g q s t ret Exit Run)as(u&Test&Rest).
pose proof(reached_root Yjc s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(Yq3 _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached root s YIY s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Y66 YIY panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(Yfqb s u hp tx hash ptr n M H Max Ts Hash Code Len Install)as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back&Hi).
assert(HS:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(YI _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp(reached_trans _ _ _ _ _ _ Site Visit)T K Val Slot(Transfer s x _ _ M Fm ltac:(intros k L;apply G;cbn in L;intuition congruence)(fun a0 A0=>Hi a0 ltac:(lia))Ps)Ev). }
assert(Address:forall key,Ya s(strlit "addr")key ->Ya u(strlit "addr")key)by(intros key K;unfold Ya;rewrite(Ymr(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Ymr(strlit "h")g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&p&ls&sh&val&z&last&A&Look&Site&Ev&Body&E& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Key:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as<-;reflexivity. }
pose proof(Account _ en z val(or_introl eq_refl)Site Key(Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:Ya c(strlit "h")hash)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,Ya s(strlit "addr")key ->Ya c(strlit "addr")key)by(intros key K;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp&Ptr&Al&Max).
destruct(YinS c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)as(x&fin&v&Visit&Addr&Fresh&Frame&Keys&Exec&Back&Hi).
eapply(Same fin);[exact(YI _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v(or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit) (fun key K=>Addr key(Ac key K)) (Transfer c x _ _(path_mapped _ _ _ _ M Body)Frame Keys Hi Pc)Exec).
Qed.
End UpdatesHigh.
End Qcfe.
Module Qcff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QfR QbFJ Qat QT QU Qdw QbS Qlf QQ Qac QdZ QJ QaW QcWz Qcfe QEP Q2e QcH2 QcF QjV QjQ QY QaQ QN QJj Qae Qa0 Qcu Qad.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi guestAst.
Lemma YinU {F}(x y:state 64 F)w:YiY3 x y ->Y3p x w ->Y3p y w.
Proof.
intros Keys(fp&sp&Fp&Sp&Rest);exists fp,sp;split;[rewrite Keys;[exact Fp|cbn;tauto]|].
split;[rewrite Keys;[exact Sp|cbn;tauto]|exact Rest].
Qed.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(YbB s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition YinV(watch:word 64):=forall call site fin hp ptr len value,reached root entry(Yh guestFn_set_code)call -> (exists key,Ya call(strlit "addr")key/\Yca 20 owns key) ->reached(Yh guestFn_set_code)call Yjc site ->Yn call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->let top:=Yac hp(n2w 32)in w2n hp+32<=w2n top ->Yn site top ->evaluate(Yjc,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg site(Yai owns hp top) ->Yaw site ->Y3p site watch ->YiY3 site fin/\memory fin watch=memory site watch.
End Hash.
Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(YbB s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes/\Yaw s).
Lemma YinW:mapped entry -> (forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->YbV bs tx log bo arr floor ->YbC entry log ->YWR root ->w2n msg+176<=w2n packet ->scratchStart<=w2n watch ->YiY5 root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->YinV root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room High Accounts.
intros call site fin hash ptr len value At(key&Address&OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links Order.
set(wide:=Yai owns hash top).
set(reg:=fun st:state 64 F=>YbB st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x/\Yaw x) /\YiY3 site x/\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Yca 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(proj2(YinT site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj(conj Init Links) (conj(fun _ _=>eq_refl)eq_refl)))).
- intros x y My E((R&W) &K0&Prev);split;[|split;[intros k I;rewrite(f_equal globals E:globals y=globals x);exact(K0 k I)|now rewrite(f_equal memory E:memory y=memory x)]];split;[exact(Ygs x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycb x y E W).
- intros x((((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys Hi((R&W) &K0&Prev);split.
2:{ split;[intros k I;rewrite Keys;[exact(K0 k I)|right;right;exact I]|now rewrite Hi]. }
split.
+refine(Yhp x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(Yut x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot((R&Prev) &K0&Word0)Run.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
assert(Q:Yca 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(YZW hash top hash 32 Al(Yl7 _ _) (N.le_refl _)Fit a W). }
pose proof(Ymv root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YiY1 x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y67 tab hash desc v(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y67;cbn[List.In];tauto)ltac:(unfold Y67;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
split.
+intros k I;rewrite(YiY4 _ x out v(or_intror eq_refl) (proj1(path_mapped _ _ _ _ M To))Run k I);exact(K0 k I).
+pose proof(Yqa x bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(YdZ x bs tx msg fence first wide _(fun b n B=>or_introl(Base b n B)) (proj1 R)))as Layout.
destruct Geo as(Lo&Hi&Arr&Tx&_).
exact(eq_trans(YfY6 root entry x out bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first Y67 tab hash v desc M Layout Lo ltac:(lia) (proj1 Names)(proj2 Names)ltac:(unfold tx_rows,Y67;cbn[List.In];tauto)Slot Tab Key Val To Run watch High)Word0).
- intros body x out v Kind Visit K(R&K0&Word0)Run;pose proof(YaP _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide(fun b n O=>or_introl O)body x out v key Kind(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia) (YinU site x watch K0 Order))as(New&Keys&Keep).
exact(conj New(conj(fun k I=>eq_trans(Keys k I)(K0 k I))(eq_trans Keep Word0))).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Updates.
End Qcff.
Module Qcfg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QU QbS Qlf Qan QQ Qac QdZ QJ QaW Q28 QcWz Qcfd Qcff Qyr QcF QcGv QY QG Qcu Qad.
Open Scope N_scope.
Import alignment.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(YbB s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Theorem YinX start(watch:word 64):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->scratchStart<=w2n watch ->YinV root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->forall call fin ptr len value,reached root entry(Yh guestFn_set_code)call -> (exists key,Ya call(strlit "addr")key/\Yca 20 owns key) ->Ya call(strlit "code")ptr ->Ya call(strlit "code_len")len ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,call)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg call owns/\Yaw call ->Y3p call watch ->YiY3 call fin/\memory fin watch=memory call watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Low Updates.
intros call fin ptr len value Path Origin Code Len Small Range Run Cut(Init&Links)Order.
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&Fm&Mf&TopFit&_&_&_&_&_&_&_&Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(YinR call fin hp len _ _ _ value Mc Ptr Max Len(Yfqk start call M Base To)Run)as(site&last&Visit&Hash&Size&Names&H&Room&Keys&Dom&Byte&Mem&Exec&Last).
set(top:=Yac hp(n2w 32))in*.
assert(Group:reg site(Yai owns hp top)).
{ refine(Yhnq call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top(w2n YG)Mc Init Prefix Ptr H(Yl7 _ _)ltac:(lia)Room Bfloor Floor Ifloor _ Dom Byte(fun a A B=>Mem a A(or_introl B)));intros k K;apply Keys;cbn[List.In]in K|- *;tauto. }
assert(Cut':lower<=clock last)by(pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
assert(L:Yaw site).
{ refine(YOt call site bs tx msg fence first hp top owns hp 0(w2n YG) (proj1 Init)Ptr H ltac:(lia)ltac:(left;lia) (or_intror eq_refl)_ _ Dom Byte Bfloor(or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a LBound High _;exact(Mem a LBound(or_introl High)). }
assert(Ks:YiY3 call site)by(intros k I;apply Keys;right;right;right;right;exact I).
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))Small Range(proj1 Room)H Exec Cut' Group L(YinU _ _ _ Ks Order))as(Kf&Keep).
split.
- intros k I;rewrite(f_equal globals Last:globals fin=globals last);exact(eq_trans(Kf k I)(Ks k I)).
- rewrite(f_equal memory Last:memory fin=memory last),Keep.
destruct Room as(R1&R2);change(w2n Yy<=w2n watch)in Low.
apply Mem;[|right;lia].
assert(w2n YG<=w2n Yy)by(apply N.leb_le;vm_compute;reflexivity);lia.
Qed.
End Hash.
End Qcfg.
Module Qcfh.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaC Qat Q70 Qdw Qaw QbS Qan Qah QQ Qai QdZ QJ QMX Qx1 QN QG Qay Qd2 QcX2 QcF QU QT Qcu Qad Qac.
Open Scope N_scope.
Import SourceSemantics Parameters.
Import panProps.
Import Qcfg Qcff QcWz.
Local Opaque evaluate Yi guestAst.
Theorem YZz input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->YbC en log ->YWR root ->YgM start root en ->reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->forall x y hp len rv,reached root en(Yh guestFn_set_code)x ->YYz bs tx msg fence first x ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) ->Yaw x ->forall watch,scratchStart<=w2n watch ->Y3p x watch ->YiY3 x y/\memory y watch=memory x watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Stable Origin Root Room x fin hp len v Path(key&region&Address&Tgt&Size&Cover)Code Len Small Range Exec Cut(Rx&Catalog)Prev watch High Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(Yrg x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:Yca 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)by(intros b l H;apply Sub,Protect;exact H).
refine(YinX root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide start watch M(Qaw.Yab _ _ _ D)Root ltac:(apply Broad;left;left;left;right;right;right;right;right;auto) (Broad _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)High _ x fin hp len v Path(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev)Order).
refine(YinW root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch Me Broad Geo Names Stable Room High _).
exact(YiY6 input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P Nib Sponge Bl Arr Floor Broad KeyEnd Geo Names Stable Origin Root Room watch High).
Qed.
End Qcfh.
Module Qcfi.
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
Import Qjr QdU QJN Qat Qb1 Qja Qfb Qd5 QaF QbR QbI Qah QaE Qhy Qqe QQ QbF Qac Qai QJ QeG Ql6 Qcbw Qcbx Qcbg QlL QJx Qgz QwJ QfL Qud QeK QaQ QN Qar Qdm QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_destruct_head(sel:word 64->N->Prop)base len watch input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yva s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykp s bs tx msg fence first ev ->Ys2 s msg ->YsS s bs tx msg fence first ->YfX bs pl rows n bo arr tx log buf msg fence first s frames ->YZ s bs tx msg fence first sel ->Yf2 sel s -> (forall p size,sel p size ->(w2n p+size<=w2n tx \/ (p=msg/\size=176))) ->sel base len ->YA base len watch ->w2n log+YP<=w2n base ->memory t watch=memory s watch.
Proof.
intros D start builder frames U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&Fields&Linked) &_)Before After Chain Nest X Hp Buf C Log Stack Owner Head RT Clean Ends Reg Cell LowBase.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybw s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Head)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/Yoa s frames p size).
set(Inv:=fun q:S=>Yjh q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YiiD s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Head _ RT Clean Ends C ltac:(lia)Cache).
destruct Owner as(owns&Rt&Full).
exists owns;split;[exact Rt|].
intros p r I d sz Item;exact(conj(Full ev rec tail Chain p r I d sz Item)(Stack ev rec tail Chain p r I d sz Item)). }
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(EndWatch:(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176))by(unfold YA in Cell;destruct(Ends _ _ Reg)as[PrevBand|[-> ->]];lia).
assert(Below:w2n watch+8<=scratchStart).
{ destruct Tables as(hh&_&_&_&_&_&Max&_&TF&FM&MF&FH&_).
change(w2n hh<=scratchStart)in Max;lia. }
refine(Yihu s watch Inv Below(fun x y=>YAh x y bs pl rows n bo arr tx log buf msg fence first ws kb O Before After)Yz s t lower ev rec Ms(proj1(proj1 X)) (reached_root _ _)Fetch Fr Gap(YcS s ev rec(proj1 X))Cut(conj Seed eq_refl)_ Run).
refine(history_destruction_cases input ctxt s0 k kb ws O base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Work(or_introl Reg)Cell LowBase Log(proj1 Seed)_ EndWatch Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
intros p size Rel;right;exists ev,rec;split;[now left|exact Rel].
Qed.
End Qcfi.
Module Qcfj.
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
Import HostMemory.
Import Qeb Qe5 QcM QbZ QaF Qa5 Qao QaG Qnh Qhy QaR QaI Qb9 QJ Qaj Qcfc Qfo QuY Qk9 QlO QhE Qd7 QcF QN Qar Qau QG Qa3 Qae Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfv dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yrw x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YA b len a ->memory y a=memory x a).
Definition history_launch_words(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YxG L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->List.In(w2n op)YoZ ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdR L s a(lower+1) ->L a ->L b ->Limit a -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\0<Ybk a ev 16) ->Yx a<>Yx s ->Keep a b.
Definition history_destruct_words(s:state 64 HostMemory.HostMemory)lower:=forall a b,reached driver s Yz a ->eval a Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdR L s a(lower+1) ->L a ->L b ->Limit a -> (forall ev,YE a ev ->0<Ybk a ev 16) -> (forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yva a ev rec) ->Keep a b.
Lemma history_last_writers start head lower:reached QG.entry_call start driver head ->Yrk start(lower+1) -> (forall x,live_history L head x ->Yan Yaq x=true ->lower+1<=clock x ->YbX start x) ->history_launch_words head lower ->history_destruct_words head lower ->history_other_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros Site(_&_&Ready&_)Heads Launch Destroy a b op Edge0 At Fetch No _ _ _ Writer NotLog Run Time Origin Live Next Bound N93 N71 N49 N63 N59 N60 N84 Operands Diff N85.
destruct(N.eq_dec(w2n op)255)as[Yes|No255].
- pose proof(YijA start head a b L lower op 255 _ Site Heads Ready Edge0 At Fetch No Writer Run Yes)as Fields.
unfold w2w in Fetch;rewrite Yes in Fetch.
exact(Destroy a b At Fetch Run Time Origin Live Next Bound(fun ev A=>proj2(Operands ev A))Fields).
- refine(Launch a b op Edge0 At Fetch No _ Run Time Origin Live Next Bound Operands Diff).
unfold YfP in Writer;unfold YnS in NotLog;unfold YoZ.
cbn[List.In]in Writer,NotLog|-*.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|tauto]|]);contradiction.
Qed.
End History.
End Qcfj.
Module Qcfk.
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
Import HostMemory.
Import QaC QfR Qrp QdU QeY Qat Qdw QbZ Qd5 Qa5 QbR QaG QbI QyX QaR QaI QbF Qh3 Qji Qai Qb9 QpS Qcp QJ Qab Qaj Ql6 Qfo Qcfi Qcfj Qk9 QlO QiH QhE Q6n QlL Qk0 Qgw Qgz Qjp Qj1 QcF QjV QY QN Qar Qau QG Qay Qae QlX Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfv dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yrw x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YA b len a ->memory y a=memory x a).
Theorem history_destruct_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->Yjv head msg owns -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) -> (forall x,live_history L head x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall c len,sel c len ->owns c len) -> (forall c len,sel c len ->24<=len/\w2n c+len<=w2n tx) -> (forall x,live_history L head x ->Yan Yaq x=true ->lower+1<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,YdR L head a(lower+1) ->Yf2 sel a) ->history_destruct_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Bounds Query Sub Heads Incl Sizes Every ClearCache.
destruct Bounds as(_&JL&BO&_).
intros a b At Fetch E Time Origin Live Next Bound Positive Fields.
pose proof(ClearCache a Origin)as Away.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygs a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycb a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya6(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YE in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfN input ctxt s0 k a bs tx D(reached_trans _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaI pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Ygw pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yho start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yi3 pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
assert(Target:YjH bs tx msg fence first pre ev).
{ destruct(classic(YtK pre ev rec tail))as[Saved|Missing].
- exact(YuJ pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuT head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (YuU head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Every pre History On Cut ev rec tail Chain))as Storage.
pose proof(proj2(Yho start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaI a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(YhJ pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
refine(history_destruct_head sel c len addr input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp D U P Site Fetch E ltac:(lia)Layout(proj2(proj2(proj2 Links))) (YfD bs tx msg fence first pre a ev Eq Target)Jname(Fields ev rec Entry Fr Space)Bl End Ca Nest Xa H BufA Res(Ys3 pre a bs tx msg fence first ev Eq Log) (Yzm pre a msg Eq Pack)(YBY pre a bs tx msg fence first Eq Owned)Storage(Yet a bs tx msg fence first sel owns R Incl)Away(fun p len0 Q=>or_introl(proj2(Sizes p len0 Q)))Own WordIn ltac:(lia)).
Qed.
End History.
End Qcfk.
Module Qcfl.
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
Import Qbru QbwK QT QU QfX QaF QbL Qao QaG QfE QQ Qbd QAk QaA QJ Qab QcR1 Qa9B QgM QN QJV Qap Qa6 QrL QbO.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YinY op(a out:S)ev rec lower watch:List.In op[240;241;242;244;245;250] ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n watch+8<=scratchStart ->evaluate(Yz,a)=(None,out) ->lower<=clock out -> (forall x y r,reached Yz a(Yh(Yax op))x ->Yl x=Yl a ->evaluate(Yh(Yax op),x)=(Some(panSem.Return r),y) ->lower<=clock y ->memory y watch=memory a watch) -> (forall x y exn,reached Yz a(Yh(Yax op))x ->Yl x=Yl a ->evaluate(Yh(Yax op),x)=(Some(Exception(strlit "EvmErr")exn),y) ->lower<=clock y ->YE y ev/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\ empty_word y/\memory y watch=memory a watch) ->memory out watch=memory a watch.
Proof.
intros Kind Fetch M Fe Gap Low Below Call Cut Success Failed.
set(en:=YaY a(n2w op)).
pose proof(Yix Yz a a out _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbMW op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNN op Valid))as Fn.
destruct(YaD YF Yz a)as(k&W).
destruct(YgS a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(YAG Yz a en z op _ _ rv(Yh5a op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&val&Visit&Eq&Eval&Fin).
change(memory(Yl z)watch=memory a watch).
rewrite Fin;apply(Success x y val Visit Eq Eval).
exact(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Visit Call Eval)).
- destruct(YAF Yz a en z op _ _ exn(Yh5a op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&Visit&Eq&Eval&Fin).
assert(Both:YE(Yl z)ev/\ FLOOKUP(globals(Yl z))(strlit "cur_cont")=Some(ValWord rec) /\ empty_word(Yl z) /\memory(Yl z)watch=memory a watch).
{ rewrite Fin;apply(Failed x y exn Visit Eq Eval).
exact(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Visit Call Eval)). }
destruct Both as(Ez&Cz&Bz&Keep).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yup entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(_&Words).
rewrite(f_equal(@memory 64 _)End:memory out=memory u).
exact(eq_trans(Words watch ltac:(lia))Keep).
Qed.
End Qcfl.
Module Qcfm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QC9 QbYa QqN QT QkW QiP Qao Qcd QbI QzK QaU QfJ Qbm QQ QjG Qir Qac Qaq QJ Qab Qaj Q8r QlC QN QG QdY Qak Qas QcR7 Qc1w Qc1z Qbbt QLm QQh Qbmx Qa6 QbZ Qca2 QTq.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma launch_expand_low q(start x t:S)ev rec site args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YaB x ev rec ->Yad x ev ->Y7 x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->w2n q+8<=scratchStart ->memory t q=memory x q.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl.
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
exact(Low q).
Qed.
Lemma setup_history_watch(start s h pre:S)f0 ev rec r bs tx msg fence first q: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped start ->reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s ->w2n q+8<=scratchStart ->read_watch s bs tx msg fence first q s ->let Layout:=read_watch s bs tx msg fence first q in(forall site name args,Ydx Yic name=true ->name<>strlit "extend_memory" ->YN site name args ->forall x p ls rt out z,reached(Ydz(Yh f0))h site x ->YTa s ev rec(ev+n2w 112)%w x ->Layout x ->QJ.entry_call x name args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->Yah out ->YTa s ev rec(ev+n2w 112)%w z/\Layout z) ->evaluate(Ydz(Yh f0),h)=(r,pre) ->YaZ r ->Layout pre.
Proof.
intros Kind M Site Eq Fr Gap Stack Buf Arena Below Init Layout Writers Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
assert(MG:Yx h=Yx s)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:Y7 h).
{ unfold Y7,YaH in*;rewrite(f_equal snd MG:globals h=globals s);exact Arena. }
assert(Empty:forall y:S,Qlt.Yfk s y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(YkJ s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro EqAddr;apply Qa6.Ydy in EqAddr;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Shift:forall x z,Ypk x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(watch_operand s bs tx msg fence first q x z Below(proj1 D0)Lx). }
refine(proj2(proj1(YgQJ s ev ev ev ev ev ev rec a Fr Gap Cls Hand Layout Shift h pre f0 r Kind Mh _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &Lx) &B&A)Enter Eval Good.
assert(Keep:YTa s ev rec a z/\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgZ YgO _ _ _ _ _ _ _ _ Site At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
split;[exact(YiJn start x z s site' ev rec args p ls rt out a(proj1 M)Root H Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
destruct Lx as(Prev&O&R&Tr).
split.
+exact(eq_trans(launch_expand_low q start x z ev rec site' args p ls rt out(proj1 M)Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good Below)Prev).
+exists O;exact(conj(proj1(YhO4 O start x z ev rec site' args p ls rt out bs tx msg fence first(proj1 M)Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good O R))Tr).
- exact(Writers site name args W Ne Here x p ls rt out z At(conj Watch(conj B A))Lx Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty h)(cellP_data s h ev rec a _ MG Cell)) (watch_frame s bs tx msg fence first q s h Eq Init)) (conj(Yed s h ev MG Buf)Ah)).
Qed.
End Qcfm.
Module Qcfn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT Qoo Q3j Qao QcMB Qqe QQ Qai QJ Qab QcPQ QN QG Qak Qca2 Qca9 Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QOQ QaU QRG QWy QcP1.
Lemma external_site_watch(o:S)watch input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YLs(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->w2n(YD bs)+64<=w2n watch ->read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl(key&Floor&Order& (R&C&Idx) &Addr&Lookup)Above Old.
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(history_ext_lookup input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first key D Rp U P Lz Floor R C Idx Order Addr Lookup Run o watch Above(watch_frame o bs tx msg fence first watch x en eq_refl Old)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yin(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
End Qcfn.
Module Qcfo.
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
Import Q0e QDS QQ QJ QN Qae Qas Qca2 QDT QxQ Qbs QyJ.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi guestAst.
  Lemma price_watch {F}(s t o:state 64 F)ret bs tx msg fence first q:mapped s ->evaluate(Yjn,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->Y7 z/\read_watch o bs tx msg fence first q z) ->read_watch o bs tx msg fence first q t.
Proof.
intros M Run Code.
set(P:=fun z:state 64 F=>Y7 z/\read_watch o bs tx msg fence first q z).
refine(proj2(Y31 s t ret P M Run _(fun x H=>proj1 H)_ Code)).
- intros x y G D B(A&Eq&owns&R&Tr).
split.
+unfold Y7,YaH in*;rewrite(f_equal snd G:globals y=globals x);exact A.
+split;[now rewrite(f_equal fst G:memory y=memory x)|].
exists owns;exact(conj(YSW x y bs tx msg fence first owns R G D B)Tr).
- intros x y(hp&stop&Frame&Keys&_) ((p&fp&sp& (Ptr&Fp&Sp) &L&_&A&B&C&_&Align) &Eq&owns&R&Tr).
pose proof(tracked_below x bs tx msg fence first owns hp q R(table_heap_before _ _ _ _ Frame)Tr)as Fit.
pose proof(YtW x y bs tx msg fence first owns hp stop R Frame)as Post.
destruct Frame as[H T Al[Lo Hi]_ _ _ _ Keep].
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
split.
+exists stop,fp,sp;split.
*unfold YaH;rewrite(Keys(strlit "frame_mem_ptr")), (Keys(strlit "scratch_ptr"))by discriminate;exact(conj T(conj Fp Sp)).
*change(w2n stop<=scratchStart)in Hi.
exact(conj(N.le_trans _ _ _ L Lo)(conj Hi(conj A(conj B(conj C(conj Al Align)))))).
+split;[exact(eq_trans(Keep q Fit)Eq)|exists owns;auto].
Qed.
End Qcfo.
Module Qcfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd6 Qb1 QT Qp0 QU QkW QDS Qav QbZ QaF Qaa Qao QAE Qgy QcLq QcMB QaU Qqe QcLG Q2F QsJ QQ QbO Qac Qai QbFf Qaq QJ Qab Qaj QcPN QlC QY QN QG QCE Qak QBB QLi QhX Qas Qad Qca2 Qcci Qcfo Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qbp Qzr QfE Qbd9 QWy QcPO QcP1.
Lemma launch_delegation_watch(o:S)watch mark input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (((op=244 \/op=250) /\YgC op=f0/\mark=YgO) \/ ((op=241 \/op=242) /\Yax op=f0/\mark=Yb4)) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->forall site x args p ls rt r z,reached(before_mark mark(Yh f0))e site x ->YN site(strlit "calculate_delegation_cost")args ->QJ.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n(YD bs)+64<=w2n watch ->read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U Saved Site Rd DRun Low Kind M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 site x args p ls rt r z At Here Enter Run Flow Above Old.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Shapes:forallb(YaG(Yi3K op)outside_price)(functions guestAst)=true/\ excludes_site(Yi3K op)outside_price(before_mark mark(Yh f0))=true).
{ destruct Kind as[(Op& <- & ->)|(Op& <- & ->)];[exact(price_shapes op Op)|exact(paid_shapes op Op)]. }
destruct Shapes as(Closed&Scan).
pose proof(YaS _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(Yhs op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3K]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
assert(Price:Yle x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\ Ya x(Yhs op)(ev+n2w 240)%w).
{ destruct Kind as[(Op& <- & ->)|(Op& <- & ->)].
- exact(Yga3 op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark).
- exact(YgaJ op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark). }
destruct Price as((Px&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YgZ mark _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YO5 x q _ _ _ ls rt Hq Enter))as Cost.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Enter as(vs0&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yi38 en z ex(proj1 Mx)Run). }
refine(price_watch en z o rv bs tx msg fence first watch Mx Run _).
intros pc l sh v y Ex Body.
assert(Rx:reached Yz a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
set(inner:=set_locals l(dec_clock en))in*.
pose proof(YiT x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)as(Rm&Cache&Idx).
pose proof(Yi4r input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia) (YoT x inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px) (YiT x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body)as(Arena&_&_&_&_&_& (hp&_&_&_&H&_&_&_&_&_&Fit&Top&_) &_).
split;[exact Arena|].
exact(history_ext_watch input ctxt s0 k inner y v lower bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Rm Cache Idx Order Arg0(proj1 Range)(proj2 Range)Body o watch Above(watch_frame o bs tx msg fence first watch x inner eq_refl Old)).
Qed.
End Qcfp.
Module Qcfq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qb1 QZ QT Q3j QbZ QaF Qaa Qao QAE QfE QbI Qah QcMB Qbm Qqe Qqf QQ QbO Qac Qai QJ Qab Qaj QcRj QcRk QcRm QcRo QlC QY QaL QN QG Qay QBB QLi QhX Qas QsJ Q1F Qcfm QcaU Qca2 Qcfn Qcfp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma quiet_setup_watch watch input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yad a ev ->Y7 a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->w2n watch+8<=scratchStart ->w2n(YD bs)+64<=w2n watch ->read_watch a bs tx msg fence first watch a ->forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl a ->forall pre r,evaluate(Ydz(Yh(Yax op)),h)=(r,pre) ->YaZ r ->read_watch a bs tx msg fence first watch pre.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Below Above Init h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:YgC op=Yax op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y9Y input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(setup_history_watch start a h pre _ ev rec r bs tx msg fence first watch Kind M Root Eq Fr Gap Ex Pb Arena Below Init _ Run Flow).
intros site f args W Ne Here x p ls rt out z At((Sx&Bank&Cell) &Bx&Ax)Lx Enter Eval Good.
assert(SlotAbove:w2n rec<=w2n(ev+n2w 112)%w).
{ destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(YiKt input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)as(((Sz&_) &Bz&Az) &Keep).
split.
{ split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep _ SlotAbove)Cell)]].
assert(B:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply Keep.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
}
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YiUy a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Lop Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as(Setup&Key).
exact(launch_warm_watch a x z watch ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt out(path_mapped _ _ _ _ Mh At)Fr Setup Key Enter Eval Good Lx). }
destruct(YKG f W Ne Nw)as[->| ->].
2:{ exact(launch_delegation_watch a watch YgO input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low(or_introl(conj Lop(conj Lf eq_refl)))Mh Eq Fr Gap Ex Arena Lay Links W1 W2 site x args p ls rt out z At Here Enter Eval Good Above Lx). }
destruct(YsY a u h x z YgO _ site _ args p ls rt out lower Hit Body Low At Here Enter Eval)as(Lz&Rp).
destruct Lay as(Floor&Order&Ind&Handles).
refine(external_site_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt out D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Mh At)Enter Eval Good _ Above Lx).
assert(J:Yle h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
rewrite<-Lf in At,Root,Cbk.
refine(YTT input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site(strlit "ext_code_of")args p ls rt D U P Lop Mh Fr Floor Order J Cbk Root At _(or_introl eq_refl)Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia.
Qed.
End Qcfq.
Module Qcfr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb1 QZ QT Q3j QLX QaF Qao Qcd QS7 Qqe QNl QQ QjG Qai Qaq QJ QbD Qab QlC QaL QN QG QCE QBB QhX Qas Qaj Qfb Qcfl Qcfq Qca2 QcPJ Qay QbZ QyJ QfE.
Import lemmas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qqf QaU QcOK QcPK QcPL QcPB Qac QbI Qah QcNQ QcMB QbO QdY QY.
Lemma history_quiet_dispatch watch input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yad a ev ->Y7 a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->w2n(YD bs)+64<=w2n watch ->read_watch a bs tx msg fence first watch a ->memory u watch=memory a watch.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above Init.
pose proof Init as(_&owns&R&Tr).
pose proof Tr as(Min&_).
pose proof R as(hp&_&_&_&Ptr&_&Max&_).
pose proof(tracked_below a bs tx msg fence first owns hp watch R Ptr Tr)as End.
assert(Below:w2n watch+8<=scratchStart)by(change(w2n hp<=scratchStart)in Max;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY a(n2w op)) ->forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\YgC op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y9Y input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6I input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2 Cbk Wm Ne Nw Here). }
apply(Yg9I input ctxt s0 k lower a u e e ev rec YgO(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6J a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x0 args p ls rt At0 Here En0). }
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Loc:YSL ev watch 0)by(right;now rewrite(proj1 WORD_ADD_0)).
assert(Handler:forall h y r,reached Yz a(Yh(Yax op))h ->Yl h=Yl a ->evaluate(Yh(Yax op),h)=(r,y) ->Yah r ->memory y watch=memory a watch).
{ intros h y r At Eq Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx a)as MG.
pose proof(Yey a h ev rec MG Ex)as Sh.
pose proof(Yed a h ev MG Pb)as Bh.
assert(Ah:Y7 h)by(unfold Y7,YaH in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena).
assert(Keep:Yj y watch 0=Yj h watch 0).
{ refine(YiF8 watch 0 start h y _ ev rec r Kind(proj1 M)Root Mh Fr Gap Loc _ Sh Bh Ah Run Flow _).
- intros pre rr Pre Good;split.
+exact(Yfwl start h pre h _ ev rec rr Kind(proj1 M)Root Mh Fr Gap(WWcb h _ Kind At Root Eq) (conj(conj Sh(fun _ _=>eq_refl))(conj Bh Ah))Pre Good).
+unfold Yj;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a).
exact(proj1(quiet_setup_watch watch input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Below Above Init h At Eq pre rr Pre Good)).
- intros en mid flag Inner Live Quiet Generic Good.
pose proof(reached_trans _ _ _ _ _ _ At Inner)as Hit.
pose proof(path_mapped _ _ _ _ Ma Hit)as Me.
apply(YiEp watch 0 en mid h ev rec flag Me Fr Loc Gap Live Generic Good).
intros ->.
destruct(generic_publication_records input ctxt s0 k lower en mid ev rec D(reached_trans _ _ _ _ _ _ Site Hit)Me(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet)U P(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Body Generic))Generic)as(_&child&cr&cm&_&_&_&_&_&_&_&Words&_).
unfold Yj;rewrite(proj1 WORD_ADD_0).
exact(Words Quiet a(proj1 Ma)Site(ex_intro _ _(ex_intro _ h(conj Kind(conj At Inner))))bs tx msg fence first owns R watch Min(ex_intro _ hp(conj Ptr(conj End Max)))). }
unfold Yj in Keep;now rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a)in Keep. }
refine(YinY op a u ev rec lower watch _ Fa Ma Fr Gap(YcS a ev rec Ex)Below Body Low _ _).
- destruct Lop as[->| ->];cbn[List.In];auto 8.
- intros h y r At Eq Run _;exact(Handler h y _ At Eq Run Logic.I).
- intros h y exn At Eq Run _.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx a)as MG.
assert(Ah:Y7 h)by(unfold Y7,YaH in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena).
destruct(Yfwr start h y _ ev rec exn Kind(proj1 M)Root(path_mapped _ _ _ _ M Root)Fr Gap(WWcb h _ Kind At Root Eq) (Yey a h ev rec MG Ex)(Yed a h ev MG Pb)Ah Run)as((((Ev&Cur&Empty&_) &_) &_) &_).
exact(conj Ev(conj Cur(conj Empty(Handler h y _ At Eq Run eq_refl)))).
Qed.
End Qcfr.
Module Qcfs.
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
Import HostMemory.
Import QfR QdU Qat QbZ Qa5 QaG QbI QaR QaI QbF Qji Qai Qb9 Qcp QJ Qab Qaj Qfo Qcfj Qk9 QlO QiH QhE Qgw QcF QjV QY QN Qar Qau QG Qay Qae QlX Qcu Qad Qeb Qnh QaF QQ QuY QsC QrY Qaw Qah Qcfr Qa3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfv dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yrw x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YA b len a ->memory y a=memory x a).
Definition history_paid_creation_words(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YxG L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->((w2n op=241 \/w2n op=242) \/w2n op=240 \/w2n op=245) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdR L s a(lower+1) ->L a ->L b ->Limit a -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\0<Ybk a ev 16) ->Yx a<>Yx s ->Keep a b.
Theorem history_quiet_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n arr+128 -> (forall x,live_history L head x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall c len,sel c len ->owns c len) ->history_paid_creation_words head lower ->history_launch_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
unfold YoZ in Byte;cbn[List.In]in Byte;intuition congruence. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygs a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycb a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya6(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YE in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(Yy9 a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(Ywh start a lower M(Qaw.Yab _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
refine(history_quiet_dispatch addr input ctxt s0 k lower a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Site E ltac:(lia)Kind Fetch Fr Space Entry BufA Arena T Layout Child W1 W2 ltac:(lia)_).
pose proof(proj1(proj1(proj2 Layout)))as BlockFloor.
split;[reflexivity|exists owns;split;[exact R|split;[lia|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End Qcfs.
Module Qcft.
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
Import QjC Qbf Qc1w QLm QU Qan Qah Qgy QX4 Qwd QdU Qzr Qb1 QT Qp0 QkW Qoo QLX QbZ QaF Qaa Qao QAE QfE QaU Qtj Qqe QsJ QQ QbO Qac Q1D QWy Qai Qaf Qaq QJ Qab Qaj Q3Z QcVZ Q3k QY QN QG Qak QLi QhX Qas Qad Qcab Qca2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_alive_read(o:S)watch input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->w2n watch+8<=scratchStart ->read_watch o bs tx msg fence first watch en ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start Visit U P Time Sponge Ix Addr Mode Run Below Old.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Visit)as M.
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
assert(At:reached QG.entry_call start(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck.
pose proof(YiT en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ygl x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
destruct(watch_frame o bs tx msg fence first watch en x eq_refl Old)as(Eq&X&Rx&Track).
destruct(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D At U P B(N.le_trans _ _ _ Time Ck)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)X Rx)as(Next&Keep).
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(watch_frame o bs tx msg fence first watch last _ _ _);[reflexivity|].
refine(watch_operand o bs tx msg fence first watch y last Below _ _).
- refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
- split;[exact(eq_trans(Keep watch Track)Eq)|exists X;exact(conj Next Track)].
Qed.
Lemma paid_alive_watch(o:S)watch input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD 241)e P ->YN site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeD 241)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yah res ->w2n watch+8<=scratchStart ->read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch fin.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl.
destruct(YsY a u e x fin Yb4 _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi6s input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXH D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi6t _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YYb 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
intros Below Old.
exact(history_alive_read o watch input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _ D(reached_trans _ _ _ _ _ _ Site Rp)U Saved Lz Floor Ien Arg Range Run Below(watch_frame o bs tx msg fence first watch x inner eq_refl Old)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End Qcft.
Module Qcfu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qwd Qzr Qb1 QT QbZ QaF Qao Qcd QAE QfE QbI Qah QaU Qqe QsJ QQ QjG Qac QWy QRG Qai Qaq QJ Qab Qaj Qca2 Qcfn QcaU Qcfp Q23 QY QaL QN QG Qay QLi QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma paid_setup_read_watch watch input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yad a ev ->Y7 a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->w2n(YD bs)+64<=w2n watch ->forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl a ->forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->forall x p ls rt out z,reached(YeD op)h site x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->Yah out ->read_watch a bs tx msg fence first watch x ->read_watch a bs tx msg fence first watch z.
Proof.
intros D start U P Site Body Low Lop Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above h Hit Eq site f args W Ne Here x p ls rt out z At Enter Eval Good Lx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(YSY input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Yle h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YiVY a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Lop eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as(Setup&Key).
exact(launch_warm_watch a x z watch ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt out(path_mapped _ _ _ _ Mh At)Fr Setup Key Enter Eval Good Lx). }
destruct(YKG f W Ne Nw)as[->| ->].
2:{ exact(launch_delegation_watch a watch Yb4 input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low(or_intror(conj Lop(conj eq_refl eq_refl)))Mh Eq Fr Gap Ex Arena Lay Links W1 W2 site x args p ls rt out z At Here Enter Eval Good Above Lx). }
destruct(YsY a u h x z Yb4 _ site _ args p ls rt out lower Hit Body Low At Here Enter Eval)as(Lz&Rp).
refine(external_site_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt out D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Mh At)Enter Eval Good _ Above Lx).
refine(YX9 input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site(strlit "ext_code_of")args p ls rt D U P Lop Mh Fr Floor Order J Cbk Root At _(or_introl eq_refl)Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia.
Qed.
End Qcfu.
Module Qcfv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QX4 QC9 Qwd QbYb Qc1z Qc1w Qbbt QdU QLm QQh Qzr Qb1 QT QkW Qav QbZ QaF Qao Qcd QfE QbI QfJ Qbm Qqe Qqf QQ QjG Qac QWy Q0Q Qai Qaq QJ Qab Qaj QcVa QcVb QcVc QcP1 QcR7 QY QaL QN QG QdY QhX Qas Qa6 QcbL Qcft Qcfu Qca2 Qcfm Qay QNU.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma paid_setup_watch watch input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->w2n watch+8<=scratchStart ->w2n(YD bs)+64<=w2n watch ->read_watch a bs tx msg fence first watch a ->forall pre r,evaluate(YeD op,e)=(r,pre) ->YaZ r ->read_watch a bs tx msg fence first watch pre.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Below Above Init pre r Run Flow.
pose proof(YSY input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:Yl e=Yl a)by exact Fe.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
set(Layout:=fun y=>read_watch a bs tx msg fence first watch y).
assert(MG:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:Y7 e).
{ unfold Y7,YaH in*;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,Qlt.Yfk a y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(YkJ a ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
set(q:=(ev+n2w 112)%w)in*.
assert(Cls:YeN ev rec q).
{ refine(conj K(conj Unt(conj Lev _)));unfold q;split;intro EqAddr;apply Qa6.Ydy in EqAddr;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Shift:forall x z,Ypk x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(watch_operand a bs tx msg fence first watch x z Below(proj1 D0)Lx). }
refine(proj2(proj1(YgQK a ev ev ev ev ev ev rec q Fr Gap Cls Hand Layout Shift e pre _ r Kind Me _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &Lx) &B&A)Enter Eval Good.
assert(Keep:YTa a ev rec q z/\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgZ Yb4 _ _ _ _ _ _ _ _ SiteE At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YiJn start x z a site' ev rec args p ls rt out q CodeStart Root H Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
destruct Lx as(Prev&O&R&Tr).
split.
+exact(eq_trans(launch_expand_low watch start x z ev rec site' args p ls rt out CodeStart Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good Below)Prev).
+exists O;exact(conj(proj1(YhO4 O start x z ev rec site' args p ls rt out bs tx msg fence first CodeStart Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good O R))Tr).
- assert(Wm:Ydx Yic name=true \/name=strlit "get_account" \/op=241/\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaS _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
split.
+destruct(YiE7 x ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here(or_introl(conj eq_refl eq_refl))x p ls rt out z At(conj Ix eq_refl)Enter Eval Good)as(((Sz&_) &Bz&Az) &Slot).
destruct(YkJ z ev rec 112 Fr Gap Sz eq_refl)as(_&_&_&_&_&Apart&_).
exact(conj(conj Sz(conj Apart(eq_trans Slot(proj2(proj2 Watch)))))(conj Bz Az)).
+destruct Wm as[Wr|[->|[-> ->]]].
*exact(paid_setup_read_watch watch input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above e Rl Fe site name args Wr Ne Here x p ls rt out z At Enter Eval Good Lx).
*destruct(sender_site site)eqn:Yes.
-- exact(paid_sender_site_packet_watch a watch input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt out z At Enter Eval Good Lx).
-- exact(paid_nested_packet_watch a watch input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At Enter out z Eval Good Lx).
*exact(paid_alive_watch a watch input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here x p ls rt out z At Enter Eval Good Below Lx). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell)) (watch_frame a bs tx msg fence first watch a e Eq Init)) (conj(Yed a e ev MG Pb)Ah)).
Qed.
End Qcfv.
Module Qcfw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QCN QdE QgW QKx Qb3 QFw Qgf QeB Qat QZ QT Qag Qaw QcK Qao Qbj QaV QaG Qah Qa8 Qni QaE Qxn Qce Qbg QaU QQ QbO Qa9 Qac Qai Qbn Qdh QdH QdD Qzj Qaf Qaq QsM QJ QHx QY QaQ QN Qar Qdm QG Qay Qbx Ql9.
Open Scope N_scope.
Import QlU Qau QcaO QA3 QdU.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Theorem history_switch_word(X:word 64->N->Prop)base len watch builder input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->YZ en bs tx anchor fence first X ->X base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n watch+8<=w2n anchor+176 ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybw en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient -> (YcL bs sender \/Yci en bs tx anchor fence first sender) -> (YcL bs recipient \/Yci en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->YZ t bs tx anchor fence first X/\memory t watch=memory s watch.
Proof.
intros D start U P Pro RX Region Cell LogEnd EndWatch Whole Cut Ev Fr Msg Live Journal From To SR RR.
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
destruct(Yz5 start st M(Yab _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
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
assert(Preserve:Ycc en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
destruct(history_transfer_word_region X base len watch input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient D At(Preserve X RX)Region Cell LogEnd ltac:(lia) (or_intror EndWatch)Initial U P Run Time Sponge Sender Recipient(YgU en m _ _ _ _ _ sender Preserve SR) (YgU en m _ _ _ _ _ recipient Preserve RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as(_&Own&Word).
exact(conj(Own X(Preserve X RX))Word).
Qed.
End Qcfw.
Module Qcfx.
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
Import QbWi Qbes QbXE QbXG Qa2 Qbs Qbex Qbey Qgk QbnC Qbew QfK Qch QcK Qjd Qjt Qah Qac QdH QjS Qzi QbBw Qaf Qaq QbD Qaj Q0I QY QG Qkp QxH Qbkl Qbkm Qbeu Qbez QDI QFp Qbev Qat QT Qag QfX Qd3 Qhj Qcl Qaa QbL Qao QaG QbK QaU QQ QdD QJ Qab QN Qdm QbAl Qlw QzL Qf0 Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Context(watch:word 64).
Hypothesis WatchLow:w2n bs<=w2n watch.
Hypothesis WatchHigh:w2n watch+8<=w2n msg+176.
Local Abbreviation Both:=(fun x:S=>Ready x/\memory x watch=memory pre watch).
Lemma history_paid_growth(x y:S)hp stop:Both x ->table_heap_frame x y hp stop ->Both y.
Proof.
intros(R&K)H;split;[exact(Ygf0 pre bs pl rows n bo arr tx log builder msg fence first x y hp stop R H)|].
pose proof(proj1(proj1 R))as(h&_&_&_&Ptr&_&_&_&TF&FM&Top&FH&_).
pose proof(table_heap_before _ _ _ _ H)as Eq.
unfold Yn in Ptr,Eq;rewrite Ptr in Eq;injection Eq as<-.
exact(eq_trans(table_older_words _ _ _ _ H watch ltac:(lia))K).
Qed.
Lemma history_paid_emit input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YE x child ->scratchStart<=w2n floor ->Yhu x child floor ->Both x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Both y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgMP x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(history_paid_growth x y hp top Init _).
constructor;first[assumption|idtac].
- exact(YbP _ _(YbL(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- exact(YbP _ _(YbL(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- intros a Low.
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
Lemma history_paid_dispatch input ctxt s0 k(p:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YE p child ->YH child ->sourceBase<=w2n bs ->forall site args,YN site(strlit "run_precompile")args ->YcQ prologue p Both site(strlit "run_precompile")args.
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
pose proof(Ygf9 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Root Ev Fr Low site args Here x _ ls rt r y At(proj1 Init)Enter Run Flow)as Post.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
split;[exact Post|].
exact(eq_trans(Ygf8 input ctxt s0 k p en child bs hp watch r y D Root Visit A Fr Bs Ptr Lim WatchLow ltac:(lia)Run Flow)(proj2 Init)).
Qed.
Lemma history_paid_data(x y:S):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init&Old);split.
- exact(Ygf5 pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- exact(eq_trans(f_equal(fun m=>fst m watch)E)Old).
Qed.
Lemma history_paid_prologue input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YE p child ->YH child ->scratchStart<=w2n floor ->Yhu p child floor -> (forall w,w2n floor<w2n w ->Yxs p w) ->Both p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z -> (forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Both s ->Both t) -> (forall site args,YN site(strlit "run_precompile")args ->YcQ prologue p Both site(strlit "run_precompile")args) ->Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
assert(Check:Yel YHj prologue=true)by(vm_compute;reflexivity).
refine(Yu9 prologue p Both history_paid_data YHj _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y5F f Name)as[->|[->| ->]].
- intros x b ls rt v y At Was Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good Was).
- exact(Precompile site args Here).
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
exact(history_paid_emit input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F(history_paid_data x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev)Body).
Qed.
Lemma history_paid_both_frame(x y:S):Yl y=Yl x ->Both x ->Both y.
Proof.
intros E(R&W);split.
- exact(YQB pre bs pl rows n bo arr tx log builder msg fence first x y E R).
- exact(eq_trans(f_equal(fun u=>memory u watch)E)W).
Qed.
Lemma history_paid_scratch(x y:S)ev rec:Both x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yd8K ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,Ye3 ev rec a ->memory y a=memory x a) ->Both y.
Proof.
intros(R&Old)Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&MF&FH&_).
pose proof(Ygf2 pre bs pl rows n bo arr tx log builder msg fence first x y ev rec R Fr Lo Gap Dom Byte Keys Keep)as Post.
split;[exact Post|].
transitivity(memory x watch);[|exact Old].
assert(Bound:w2n watch+8<=w2n hp)by lia.
apply Keep;destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
change(w2n Yy)with scratchStart in Lim;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
rewrite Eq,Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;rewrite Eq,Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma history_paid_start(s t:S)ev rec ret:mapped s ->empty_word s ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yah r ->Both z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Both t.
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
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Both before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(history_paid_both_frame z before S0(Keep en z _ Site Entry B Logic.I)).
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
apply(history_paid_both_frame u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
exact(history_paid_scratch st u ev rec(history_paid_both_frame z st Hst(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R&Prev).
apply(history_paid_both_frame last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YK6 _ _ _ _ R Tail)as(G&W).
refine(history_paid_scratch before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End Qcfx.
Module Qcfy.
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
Import Qbez Qbew Qbev Qbg9 Qbg8 Qjd Qaa Qbj QbK QaW QbgF Qc2F Qc2G QHo QDI QA3 Qc2H QFp QGQ Qb3 Qat QZ QT Qao QaG Qah QQ Qac Qai QJ Qab Qaj QNy QfL QY QaQ QN Qdm QG Qld Qc2I Qcfw Qcfx QaE Qar Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Lemma history_paid_packet(X:word 64->N->Prop)base len watch input ctxt s0 k lower(en t:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybm en ->Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybm,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YZ4 pre en bs tx msg fence first ->YhOW en t ->YZ pre bs tx msg fence first X ->X base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->memory t watch=memory en watch.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&Ptr&Mode&Args&Keys&Older)Owners Region Cell LogEnd WL WH.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
enough(Out:Ready final/\memory final watch=memory pre watch).
{ rewrite(f_equal fst End:memory t=memory final),(f_equal fst Data:memory en=memory pre).
exact(proj2 Out). }
refine(history_paid_start pre bs pl rows n bo arr tx log builder msg fence first watch WL WH entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygi6 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YE p child)by(change(YE(Yl p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
assert(Word:memory p watch=memory pre watch).
{ destruct(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&BT&TF&FM&Top&FH&_).
change(w2n Yy)with scratchStart in Lim.
rewrite(f_equal memory E:memory p=memory entry),Older by lia.
now rewrite(f_equal fst Data:memory en=memory pre). }
refine(history_paid_prologue pre bs pl rows n bo arr tx log builder msg fence first watch WL WH input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed Word)Body Flow TimeP _(history_paid_dispatch pre bs pl rows n bo arr tx log builder msg fence first watch WL WH input ctxt s0 k p child D Visit A Fr Low)).
- change(Yhu(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y11 input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good Prev.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
destruct(Ygi4 pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _ Me Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J)as(H&Te&Je&sender&recipient&From&To&K1&K2).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
refine(eq_trans _(proj2 Prev)).
exact(proj2(history_switch_word X base len watch builder input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Visit(proj1(proj2 Seed)X Owners)Region Cell LogEnd WH Body TimeP A Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)K1) (YgU entry p _ _ _ _ _ recipient(Ya3 entry p _ _ _ _ _ E)K2)site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
End Prologue.
End Qcfy.
Module Qcfz.
Import Qbj Qac QbO QaG Qld Qc2I QGQ Qbfy Qdm QcNQ QcVe QY.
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
Import HostMemory.
Import Qbg6 Qao QaN QcVd Qar Qad Qwd Qbfy QdU Qku Qb1 QZ QT QbZ QaF QcNQ QaG QfE QbI Qqe QQ QbO QbF Qbd Qac QcO5 Qai QJ Qab QcR2 QcVX QcVY QcVg QcPC QcP1 Qt9 Q8r QcR3 QIp QY QaL QN Qdm QG QhX Qas QcPD Qcfv Qcfy QaQ QaE Qay Qan Qah.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma history_paid_dispatch_word(owns:word 64->N->Prop)b len q input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall pre,evaluate(YeD op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybw pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->YZ a bs tx msg fence first owns ->owns b len ->YA b len q ->w2n log+YP<=w2n b ->w2n(YD bs)+64<=w2n b ->w2n q+8<=w2n msg+176 ->memory u q=memory a q.
Proof.
intros D start U P Site Body Low Op Fetch Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields R Own InQ JL BL WH.
assert(Base0:sourceBase<=w2n YG)by(vm_compute;discriminate).
pose proof(N.le_trans _ _ _ Base0(proj1 Lay))as Base.
pose proof InQ as(Lo&Hi).
pose proof RM as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
change(w2n Yy)with scratchStart in Lim.
pose proof(proj1(proj1(proj2 Lay)))as KeyFloor.
assert(WL:w2n bs<=w2n q)by lia.
assert(Below:w2n q+8<=scratchStart)by lia.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Ready:forall e,reached Yz a(Yh(Yax op))e ->Yl e=Yl a ->QcO5.paid_ready e(Yax op)).
{ intros e Rl Fe pre v tgt Prefix Path Data.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YE e ev)by(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAq _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YiEB input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables&Journal&Key).
exact(YZ3 e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key). }
enough(Keep:Yj u q 0=Yj a q 0)by(unfold Yj in Keep;now rewrite(proj1 WORD_ADD_0)in Keep).
refine(YiEs q 0 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fetch Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Ready _ _ _).
- right;now rewrite(proj1 WORD_ADD_0).
- intros e Rl Fe pre rr Pre Good.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
split;[exact(proj1(YiE9 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Good))|].
unfold Yj;rewrite(proj1 WORD_ADD_0).
refine(proj1(paid_setup_watch q input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Below ltac:(lia)_ pre rr Pre Good)).
split;[reflexivity|exists owns;split;[exact R|split;[exact WL|exists b,len;auto]]].
- intros e Rl Fe en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
unfold Yj;rewrite(proj1 WORD_ADD_0).
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YE e ev)by(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAq _ _ _ _ _ Path)as(w&RunW&L).
unfold YeD in Pre;rewrite Pre in RunW;injection RunW as<-;lia. }
destruct(YiEB input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Pre Time)as(Tables&Journal&Key).
pose proof(YVB e pre v en ev _ tgt bs tx msg fence first Kind Me Fr Ev Path E1 Addr Key)as Keys.
pose proof(path_mapped _ _ _ _ Me Hit)as Men.
pose proof(reached_trans _ _ _ _ _ _ Rl Hit)as At.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Call))as TimeEnd.
pose proof(proj1(generic_publication_packet input ctxt s0 k lower en mid ev rec D Root Men(proj2(proj2 Bank))Fr Gap(proj1(proj1 Bank))(or_intror Rows)U P TimeEnd Call)Rows)as Entry.
destruct(evaluate_invariants _ _ _ _ Pre)as(Dp&_&Bp&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Me)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Hit)).
pose proof(eq_trans E2(eq_sym E1))as Same.
pose proof(proj1(YiUY(fun _ _=>True)input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre None Pre Logic.I owns R))as Rp.
refine(history_paid_packet pre bs pl rows n bo arr tx log builder msg fence first owns b len q input ctxt s0 k lower en mid D U P Root Same De Be _ Base Tables Journal Keys Entry Rp Own InQ JL WL WH).
unfold Ybm;rewrite Call;exact TimeEnd.
Qed.
End Qcfz.
Module Qcg0.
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
Import HostMemory.
Import QfR QsC Qwd Qe5 QdU QcM Qat QT Qdw QrY Qaw QbZ QaF FrameIterationWork Qa5 Qao QbR QaG QfE QbI Qah Qnh QaR QQ QaI QbF QjO Qji Qai QaA Qb9 Qcp QJ Qab Qaj Qfo QuY Qcfz Qcfs Qk9 QlO QiH QhE Qd7 Qk0 QcU Qjp Qj1 QcF QjV QY QN Qar Qht Qdm Qau QG Qap Qa3 Qay Qae QlX Qcu Qas Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YinZ(start head a b:state 64 HostMemory.HostMemory)Live lower(op:word 8):reached QG.entry_call start driver head -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower+1<=clock x ->YbX start x) ->YB1 start(lower+1) ->YxG Live head a b lower ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->(w2n op=241 \/w2n op=242) ->evaluate(Yz,a)=(None,b) ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->Y7 a -> (forall h,reached Yz a(Yh(Yax(w2n op)))h ->Yl h=Yl(YaY a(n2w(w2n op))) ->forall pre,evaluate(YeD(w2n op),h)=(None,pre) ->lower+1<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybw pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0).
Proof.
intros Root Heads Paid(x&pc&Prefix&Past&On&Run&Again&Time& -> &Pc&NC)Site Fetch No Op Body ev rec Ex Fr Gap Buf Arena h AtH En pre Exec Cut.
assert(Writer:List.In(w2n op)YfP)by(destruct Op as[->| ->];unfold YfP;cbn[List.In];auto 20).
set(y:=Ykr(dec_clock x)b pc)in*.
destruct(YaD YF YR(dec_clock x))as(j&W).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YCu(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Paid head x y j Root Prefix On Run Again ltac:(lia) (Heads x Past On ltac:(lia))W pc b op AS(NC j)N1 N2 ltac:(intros[I _];contradiction)NK Pc(reached_trans _ _ _ _ _ _ Root Site)Body eq_refl Fetch Op ev rec Ex Fr Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Buf Arena h pre AtH En Exec Cut))).
Qed.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfv dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yrw x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YA b len a ->memory y a=memory x a).
Definition history_creation_words(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YxG L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->(w2n op=240 \/w2n op=245) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdR L s a(lower+1) ->L a ->L b ->Limit a -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\0<Ybk a ev 16) ->Yx a<>Yx s ->Keep a b.
Theorem history_paid_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start driver head ->YbO start lower ->YbV bs tx log bo arr floor ->Yjv head msg owns ->w2n(YD bs)+64<=w2n arr+128 -> (forall x,live_history L head x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall c len,sel c len ->owns c len) ->history_creation_words head lower ->history_paid_creation_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
tauto. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygs a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycb a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya6(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YE in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(Yy9 a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(Ywh start a(lower+1)M(Qaw.Yab _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaI pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YjH bs tx msg fence first pre ev).
{ destruct(classic(YtK pre ev rec tail))as[Saved|Missing].
- exact(YuJ pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuT head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (YuU head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&Launch&_).
pose proof(proj1(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query))))as Paid.
pose proof(YinZ start head a b L lower op Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Paid Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Fields.
destruct Bounds as(_&JL&BO&_).
exact(history_paid_dispatch_word owns c len addr input ctxt s0 k(lower+1)a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Site E ltac:(lia)Kind Fetch Fr Space Entry Arena Layout Child W1 W2 BufA T(YfD bs tx msg fence first pre a ev Eq Target)Jname Fields R(Incl c len Own)WordIn ltac:(lia)ltac:(lia)ltac:(lia)).
Qed.
End History.
End Qcg0.
Module Qcg1.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgW QxL Qbfh QKa QeB Qat QZ Qhg QU QcLK QE8 QcLc Qyq QaF Qaa Qao Qah QaE Qtp Qtj QQ QcOY Qac Qai QAI QJ Qab QKJ QcRE QcRF QBc Q6w QcVz QcOZ QmM QBa QfL Qud QY QN QkG QG QIb Qay Qas QcaD Qb3 QaQ Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma history_creation_throw(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u w last e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YZ w bs tx msg fence first X ->X base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n(YD bs)+64<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yio w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Ywk w msg ->evaluate(Yio,w)=(Some(Exception(strlit "EvmErr")ex),last) ->memory last watch=memory w watch.
Proof.
intros D start builder RX Reg Word JL BL WL WH U P Root Rd Body Cut Journal(Bank&Quiet&Words&Ix&Pack)Launch Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YWS w bs pl rows n bo arr tx log builder msg fence first Launch Ix)as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&_&_&_&_&_&Sp&_).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:Yi4J w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(Yi4K msg w last ex(proj1 Mw)Seed Run)as(s&z& (_&Kind&Name) &At&Frame&Pre&Data).
destruct(YoA w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts&Ks).
assert(Cms:Ya s(strlit "cm")m)by(unfold Ya;rewrite Name;exact Cm).
assert(CellS:Yj s m 32=panSem.Word ca)by(unfold Yj;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
rewrite(f_equal fst Data:memory last=memory z).
rewrite(history_creation_prelude X base len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre(Ya3 w s _ _ _ _ _ Frame X RX)Reg Word JL BL WL WH).
now rewrite(f_equal memory Frame:memory s=memory w).
Qed.
Lemma history_creation_open(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YZ w bs tx msg fence first X ->X base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n(YD bs)+64<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yio w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Ywk w msg ->evaluate(Yio,w)=(None,mid) ->exists child z last rv,reached Yz a Yfw z/\ YYQ z ev rec child(n2w 2) /\YiX z(strlit "csnap"::YfT) /\ Y7 z/\(Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first z/\memory z watch=memory w watch) /\ Ywk z msg/\evaluate(Yfw,z)=(Some(panSem.Return rv),last) /\Yl mid=Yl last.
Proof.
intros D start builder RX Reg Word JL BL WL WH U P Root Rd Body Cut Fr Gap Journal(Bank&Quiet&Words&Ix&Pack)Launch Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YiDA w mid ev rec(proj1 Mw)(proj2(YiAM w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)as(child&s&z&caller&last&rv&Same&Seed&Kind&Names&R&Frame&Pre&Data&At&Bind&RunO&Exit&Keys).
subst caller.
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(YiDB w s msg Frame Seed Launch)as Start.
destruct(YWS s bs pl rows n bo arr tx log builder msg fence first Start(YfE w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:Yi4F s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yi4G input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(YhE e w s ev rec Frame Bank)Pre))as Iz.
pose proof(YiK8 bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(YiAN bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yfo s ev rec(proj1(proj1(YhE e w s ev rec Frame Bank))))as(top&H&Bound&Cap).
rewrite Sp in H;injection H as<-.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory w q).
{ intros q L;rewrite Above by lia;now rewrite(f_equal memory Frame:memory s=memory w). }
destruct(YiJx a e e w z ev rec Fr Gap Bank Iz High Quiet Words)as(Q&W).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
exists child,z,last,rv;refine(conj Visit(conj Bind(conj Keys(conj(YZj input ctxt s0 k lower _ a z D U P Root Visit Time)(conj _(conj _(conj RunO Exit))))))).
{ split.
- pose proof(proj1(YX1 input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 T)J))as Order.
refine(conj Iz(conj Q(conj W(conj(YiK5 z bs pl rows n bo arr tx log builder msg fence first Tz Order)_)))).
exact(YiN a w z _ _ _ _ _ _ Pack(YiN w s z _ _ _ _ _ _(Yph w s _ _ _ _ _ _ Frame)Step)).
- rewrite(history_creation_prelude X base len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre(Ya3 w s _ _ _ _ _ Frame X RX)Reg Word JL BL WL WH).
now rewrite(f_equal memory Frame:memory s=memory w). }
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yo by lia;reflexivity).
unfold Yj;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k a Yfw z _ D Root Visit(proj1 journal_globals_fixed)) (eq_trans(eq_sym(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed)))J)).
- unfold Ya;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(Ycf s z _ _ _ _ _ _ All Cr)].
- unfold Ya;rewrite Names by(right;left;reflexivity);exact MarkS.
- unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
End Qcg1.
Module Qcg2.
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
Import QDI QgW QxL QJO QMD QKB QJP QA3 QFp QdU Qb3 Qr2 QeB Qat QZ Qhg QT QcP QU QE8 Qch QcK Qjd Qan QaF Qaa QbL Qao Qbj QaG Qah QaE QbK QQ QbO Qac Qai QAl Qaf QAI QJ Qab QKJ QBc QNv QmM QNw QNx QNm QNy QBa QfL Qud Qpv QY QN QkG Qdm QG QIb Qae Qba Qa0 Qas Qcfx Qcfw Qcg1 QaQ Q6w Qar Qay Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Lemma history_creation_child base len watch input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->YZ entry bs tx msg fence first X ->X base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n(YD bs)+64<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->memory entry watch=memory pre watch ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YE entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->Yek(w2n cr)(globals entry) ->Yhu entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->Ycv bs tx msg fence first entry sender ->Ycv bs tx msg fence first entry recipient ->memory final watch=memory pre watch.
Proof.
intros D start U P R RX Reg Word JL BL WL WH Old Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(proj2(history_paid_start pre bs pl rows n bo arr tx log builder msg fence first watch WL WH entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run)).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YQB pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YE p child)by(change(YE(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(YgU entry p _ _ _ _ _ recipient(Ya3 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yggl input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A)Key)as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
pose proof(Ya3 entry p _ _ _ _ _ E X RX)as RP.
refine(history_paid_prologue pre bs pl rows n bo arr tx log builder msg fence first watch WL WH input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed(eq_trans(f_equal(fun x=>memory x watch)E)Old))Body Flow Cut _(history_paid_dispatch pre bs pl rows n bo arr tx log builder msg fence first watch WL WH input ctxt s0 k p child D Visit Act Fr Low)).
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
- intros site s args b ls rt Reach Here Enter outcome t Call Good Prev.
split.
2:{ exact(eq_trans(proj2(history_switch_word X base len watch builder input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Visit RP Reg Word JL WH Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A)Key site s args b ls rt Reach Here Enter outcome t Call Good))(proj2 Prev)). }
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
Lemma history_creation_target(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u e z last:S)ev rec bs pl rows n bo arr tx log buf msg fence first m v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YZ a bs tx msg fence first X ->X base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n(YD bs)+64<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->reached Yz a Yfw z ->YYQ z ev rec m(n2w 2) ->YiX z(strlit "csnap"::YfT) ->Y7 z ->Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->Ywk z msg ->evaluate(Yfw,z)=(Some(panSem.Return v),last) ->memory last watch=memory z watch.
Proof.
intros D boot builder RX Reg Word JL BL WL WH U P Site DRun Time Fr Sep J0 Reach(_&Ez&Cz&Cm&Kind)Sc Arena(Bank&_&_&Ix&Pack)Launch Eval.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Reach))as Mz.
destruct(YWS z bs pl rows n bo arr tx log builder msg fence first Launch Ix)as(Tbl&Floor&cm&ca&sender&sp&fp&Cm0&Target&K&From&Sender&_&_&Room&Ptr&_).
unfold Ya in Cm0;rewrite Cm in Cm0;injection Cm0 as<-.
destruct(Yfo z ev rec(proj1(proj1 Bank)))as(top&H&Bound0&Cap).
rewrite Ptr in H;injection H as<-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YiKi Yz a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&Other&Call&End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWE op opened entry m ca ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YoA z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp&Kp).
pose proof(YWD op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact From|rewrite Yo by lia;lia]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgU z entry _ _ _ _ _ sender(Yfa z op entry _ _ _ _ _(Ya3 z op _ _ _ _ _ E)(proj1 Switch))Sender). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ At DRun Call)).
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
assert(Id:YnX entry entry bs tx msg fence first).
{ split;[intros own H;exact H|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Te)))as Fields.
unfold Ygg;split;apply Fields;cbn[tx_rows List.In];tauto. }
rewrite(f_equal fst End:memory last=memory final).
assert(Below:w2n watch<scratchStart).
{ destruct(proj1 Tbl)as(hp&_&_&_&_&_&Lim&_&TF&FM&Top&FH&_).
change(w2n Yy)with scratchStart in Lim;lia. }
rewrite<-(Lower watch Below).
exact(history_creation_child entry bs pl rows n bo arr tx log buf X msg fence first base len watch input ctxt s0 k lower entry final child cr m sender ca out D U P Entry(proj1 Switch X(Ya3 z op _ _ _ _ _ E X(proj1(Pack X RX))))Reg Word JL BL WL WH eq_refl Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Id)Journal Sent To SenderEntry(or_intror Ke)).
Qed.
Import Qyq QcOZ.
Lemma history_creation_sc(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log buf msg fence first r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YZ a bs tx msg fence first X ->X base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n(YD bs)+64<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yio w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Ywk w msg ->evaluate(Yio,w)=(r,mid) -> (r=None \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->memory mid watch=memory w watch.
Proof.
intros D start builder RX Reg Word JL BL WL WH U P Root Rd Body Cut Fr Gap Journal Live Launch Run Cases.
pose proof(proj1(proj2(proj2(proj2(proj2 Live)))X RX))as RW.
destruct Cases as[->|(ex& ->)].
- destruct(history_creation_open X base len watch input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first D RW Reg Word JL BL WL WH U P Root Rd Body Cut Fr Gap Journal Live Launch Run)as(child&z&last&rv&Vis&Bind&Keys&Ga& (Lz&Kept) &SeedZ&Call&Exit).
rewrite(f_equal memory Exit:memory mid=memory last).
exact(eq_trans(history_creation_target X base len watch input ctxt s0 k lower a u e z last ev rec bs pl rows n bo arr tx log buf msg fence first child rv D RX Reg Word JL BL WL WH U P Root Body Cut Fr Gap Journal Vis Bind Keys Ga Lz SeedZ Call)Kept).
- exact(history_creation_throw X base len watch input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first ex D RW Reg Word JL BL WL WH U P Root Rd Body Cut Journal Live Launch Run).
Qed.
End Qcg2.
Module Qcg3.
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
Import HostMemory.
Import extra.
Import Qbw QY8 QgW QxL QdU Qb3 QeB Qat QT QU QkL Q4Z QB0 QcMm Qyq QcMd Qla QaF Qao Qbp QaE QaU QsJ QQ QbO QfH Qac Qai Qaq QJ Qab QcNW QcZf QYh QcRT QcbU QcOf QmM QcOg QfU QY QN Qdm SiteTracker QG Qay.
Open Scope N_scope.
Import QaQ Qar QcbM.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma creation_nonce_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YZ a bs tx msg fence first X ->X base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n(YD bs)+64<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall branch h root,(branch=gc_col/\root=gc_col \/branch=Yc4/\root=before_mark Ytf Yc4) ->reached YbT en branch h ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (exists child,YIZ h child msg) ->forall site args,YN site(strlit "increment_nonce")args ->YhQ root h(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args.
Proof.
intros D start builder RA Reg Cell JL BL WL WH Below U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)site args Here x p ls rt r z Route(Live&Bundle)Enter Body Fl.
split;[exact(YiKW input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site R DRun Low M Fr Gap branch h root Kind At Journal(ex_intro _ child Packet)site args Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Bank&Quiet&Words&Ix&Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(Yaa _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh Reach) (YO5 x site _ args p ls rt Here Enter)).
- exact(proj2(YsY a u h x z Ytf Yc4 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8Y h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiKV x child bs pl rows n bo arr tx log builder msg fence first(YiAP h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QY8.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YjZ(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yeg x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:QdU.Ycv bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Ycf x c _ _ _ _ _ _(Qb3.Ya3 x c _ _ _ _ _ eq_refl)Created)).
rewrite<-Bundle.
exact(history_nonce_word X base len watch input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv D Site Visit U P Mx Tc Addr Kc J Floor Body Time(YhI x c _ _ _ _ _ X eq_refl(proj1(Pack X RA)))Reg Cell JL BL WL WH).
Qed.
Lemma creation_watch_to_start(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YZ a bs tx msg fence first X ->X base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n(YD bs)+64<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YKN a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->Ykv en msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch en ->evaluate(YbT,en)=(r,t) ->Yah r ->let Q:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in Q t \/exists m last,reached YbT en Yc4 m/\Q m/\evaluate(Yc4,m)=(r,last) /\Yl t=Yl last/\ (exists child,YIZ m child msg) /\ (forall site args,YN site(strlit "increment_nonce")args ->YhQ(before_mark Ytf Yc4)m Q site(strlit "increment_nonce")args).
Proof.
intros D start builder RA Reg Cell JL BL WL WH Below U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y73 en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached YbT en Yhq w ->YiDS msg a w ev).
{ intros w At;exact(proj2(YiDU input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbT en branch h ->(branch=gc_col \/branch=Yc4) ->exists child,YIZ h child msg).
{ intros branch h At Kind;refine(YiDR msg input ctxt s0 k lower a u en h branch D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiDT msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
pose proof(creation_nonce_watch X base len watch input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first D RA Reg Cell JL BL WL WH Below U P Site R Body Low M Fr Gap)as Nonce.
destruct(watch_to_nonce_sites X base len watch input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r D RA Reg Cell WL Below U P Site R Body Low M Gap Sender Arg Key Link Init(fun h At=>Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At Journal(Contract _ _ At(or_introl eq_refl)))Run Flow)as[Done|(m&last&Visit&Live&Tail&End)].
- now left.
- pose proof(Contract _ _ Visit(or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce Yc4 m _(or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End Qcg3.
Module Qcg4.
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
Import HostMemory.
Import extra.
Import QgW QLm Qcz QuH Qat QBZ QjN Qku Qlm QqG QT QU QkL Q7s Q4Z Qyq QcLW QkW Qaw Qla QaF Qao Qbp Qah QaE QaU QDn Qbm QaN QQ QfH Qac Qai Qgq Qaq QJ Qab Qaj QcRV Qcg3 QcOT QmM QfU QY QN QkG SiteTracker QG Qay QTF Qox.
Open Scope N_scope.
Import QaQ Qar QcbM.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Ytf Yc4).
Lemma creation_child_watch watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->YhQ(before_mark mark body)h(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "child_message")args.
Proof.
intros D start builder Below U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Live&Bundle)Enter Body Fl.
split;[exact(YiKY input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Ix&Quiet&Words&Idx&Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YgZ mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yw5 _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdM8 start a Yz lower site' x args Map(Qaw.Yab _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YKv(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YXU(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YSf(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
exact(eq_trans(Keep watch Below)Bundle).
Qed.
Lemma creation_launch_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YZ a bs tx msg fence first X ->X base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n(YD bs)+64<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YKN a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->Ykv en msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch en ->evaluate(YbT,en)=(r,t) ->Yah r ->let Q:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in Q t \/exists h z w last v,reached YbT en Yc4 h/\Q h/\Yl t=Yl z/\ evaluate(Yc4,h)=(r,z) /\reached Yc4 h Yio w/\Q w/\ evaluate(Yio,w)=(v,last) /\Yl t=Yl last/\ ((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start RA Reg Cell JL BL WL WH Below U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_&_&_&_&_&_&_&_&Fr&_).
destruct(creation_watch_to_start X base len watch input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log buf msg fence first ca D RA Reg Cell JL BL WL WH Below U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)as[Done|(h&z&At&Bank&Rest&Exit&Info&Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaZ v ->Q pre).
{ intros pre v Prefix Good.
refine(Yiha a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h pre _ v YUJ YiCu Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold YUJ,YRb in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(creation_child_watch watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first Ytf Yc4 site args D Below U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
assert(Cases:evaluate(prefix,h)=(r,z) \/exists w last,caller_path Ytf(Seq Yio(panLang.Return(panLang.Const(n2w 1))))w Yc4 h/\ reached YbT en(Seq Yio(panLang.Return(panLang.Const(n2w 1))))w/\ evaluate(Seq Yio(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yg9 _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YEy _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YihW a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below z t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(YihW a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below pre w Fr Gap(eq_sym Data)_ _(Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Ret)|(_&Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as<- <-;try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+exfalso;exact(YiCv w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End Qcg4.
Module Qcg5.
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
Import HostMemory.
Import extra.
Import QZZ QgW QzQ QKa QdU QGb Qbmx QLm Qat QZ QU QkL QcMY Q4Z QcMX QWZ Qd5 Qla QaF QbI Qah QGa QaE QaU QfJ QSL Qbm Qtp Qtj Qqe QQ QbF Qac Qai Qcp QJ Qab Qaj QcOl QcRB Q6w QtP Qcg2 Qcg4 Q8r QeK QY QaQ QN Qar QG Qay Qri Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma creation_word_exit(owns:word 64->N->Prop)base len watch root stack tail l input ctxt s0 k lower(a u e t:S)ev rec bs pl rows n bo arr tx log msg fence first buf d r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YZ a bs tx msg fence first owns ->owns base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n(YD bs)+64<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->w2n watch+8<=scratchStart ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yl e=Yl a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->YJH d e ev rec ->evaluate(YfF d,e)=(r,t) ->Yah r -> (forall en,reached(YfF d)e YbT en ->YKN a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\Ykv en msg 152) -> (forall pre rr,evaluate(creation_prefix d,e)=(rr,pre) ->YaZ rr ->memory pre watch=memory a watch) ->memory t watch=memory a watch.
Proof.
intros D start builder RA Reg TrackedCell JL BL WL WH Below Journal U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain(_&_&Setup)Run Flow Sender EarlyB.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
pose proof(YiJu root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YRe e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
- exact(EarlyB t _ Early eq_refl).
- destruct(Prefix pre None Pre Logic.I)as(Fields&Cells&Words&Ix&Pass).
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YZv d e en(proj1 Me)At)as(z&Exec&Eq).
rewrite Pre in Exec;injection Exec as<-.
assert(C:YPD a en ev).
{ intros c q Fr0 Gap0 Cl Hand Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c q Fr0 Gap0 Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(YfE pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(YiN a pre en _ _ _ _ _ _ Pass(Yph pre en _ _ _ _ _ _ Eq))as Pn.
assert(Ben:memory en watch=memory a watch).
{ rewrite(f_equal memory Eq:memory en=memory pre);exact(EarlyB pre None Pre Logic.I). }
assert(Step:forall rr,evaluate(YbT,en)=(rr,mid) ->Yah rr ->memory mid watch=memory a watch/\ (Ya6 mid ev rec \/ (rr=Some(panSem.Return(ValWord(n2w 1))) \/exists ex,rr=Some(Exception(strlit "EvmErr")ex)))).
{ intros rr BodyRun Good.
destruct(Setup pre None Pre Logic.I)as((Banks&Buffer&_) &Entry).
assert(Init:Ys9 a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(YhE e pre en ev rec Eq(conj Banks Buffer))(conj _(conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(creation_launch_watch owns base len watch input ctxt s0 k lower a u en e e mid ev rec rr bs pl rows n bo arr tx log buf msg fence first ca D RA Reg TrackedCell JL BL WL WH Below U P Site Rh Body Low Men Gap Seed Arg Key Link Journal(conj Init Ben)BodyRun Good)as[(((((St&_) &_) &_) &_) &Done)|(h&z&w&last&v&V&Live&Zframe&Rest&Call&Iw&Test&Exit&Cases)].
{ exact(conj Done(or_introl St)). }
assert(F:Yq1 rr).
{ destruct Cases as[(_&Ret)|(_&Err)];[left;eexists;exact Ret|now right]. }
pose proof(YiDf input ctxt s0 k lower a u en h w z ev rec rr bs tx msg fence first ca D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1(proj1 Live))))Call Rest F)as Launch.
split;[|right;destruct Cases as[(_&Ret)|(_&Err)];auto].
rewrite(f_equal memory Exit:memory mid=memory last), <-(proj2 Iw).
refine(history_creation_sc owns base len watch input ctxt s0 k lower a u w last e ev rec bs pl rows n bo arr tx log buf msg fence first v D RA Reg TrackedCell JL BL WL WH U P Site(reached_trans _ _ _ _ _ _ Rh(reached_trans _ _ _ _ _ _ V Call))Body Low Fr Gap Journal(proj1 Iw)Launch Test _).
destruct Cases as[(-> &_)|(-> &Err)];auto. }
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
+rewrite(f_equal memory Back:memory t=memory mid);exact(proj1(Step _ Throw eq_refl)).
+set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yl post=Yl mid)by exact(QWZ.frame_set_var mid _ val _).
rewrite(f_equal memory Back:memory t=memory w).
destruct(Step _ Call Logic.I)as(Bmid&Alt).
rewrite<-Bmid, <- (f_equal memory F:memory post=memory mid).
destruct Alt as[St|[E|(ex&E)]].
*assert(Mp:mapped post)by exact(YI _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
exact(Ygwc post w(refund_stack _ post w ev rec 1 _ started_tail_checked Mp Fr(YiC mid post ev rec(f_equal(@Yx HostMemory.HostMemory)F)St)Tail Go)watch Below).
*injection E as H;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4t post w _ Hs Tail)as(ret& ->).
rewrite(QGa.started_skip post w ret Hs Tail);reflexivity.
*discriminate E.
Qed.
End Qcg5.
Module Qcg6.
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
Import QdU Qat QZ QT Qaw Qd5 Qla Qan QaF QfE QbI Qah QaE QaU QbEz Qcm Qtj Qqe Qqf QQ QbF QYh Qac Qai Qcp QJ Qab Qaj QcOV QtP QcOk Qcg5 QcbN Qcfl QeK QY QaQ QN Qar QkG QG Qay Qri QdS QkR Qa0 Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma history_creation_dispatch_word(owns:word 64->N->Prop)base len watch root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first buf op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YZ a bs tx msg fence first owns ->owns base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n(YD bs)+64<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->eval a Yar=Some(ValWord(n2w op)) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->YJH d e ev rec) ->Yj a ev 168=Yj a msg 152 ->Ykv a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb6 a tx -> (forall spec,List.In spec tx_rows ->Ygq a tx spec) ->memory u watch=memory a watch.
Proof.
intros D start builder RA Reg Cell JL BL WL WH Fetch U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yfo a ev rec(proj1 X))as(sp&_&Lo&Hi).
pose proof RA as(hp&_&_&_&_&_&Top&_&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Top.
assert(Below:w2n watch+8<=scratchStart)by lia.
assert(Step:forall e t r,reached Yz a(Yh(Yax op))e ->Yl e=Yl a ->evaluate(Yh(Yax op),e)=(r,t) ->Yah r ->memory t watch=memory a watch/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ya6 t ev rec)).
{ intros e t r At Eq Run Flow.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yax op)=YfF d)by(rewrite Kind;destruct d;reflexivity).
rewrite Decl in At,Run.
pose proof(Ready d e Kind At Eq)as Ctx.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site At))as Me.
pose proof(proj2(YiDd input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e At Eq))as Sender.
split.
2:{ intros ex Bad;subst r.
destruct(YiD7 input ctxt s0 k lower a u e t d ev rec _ D U P Site At Body Low Me Fr Gap Ctx Run eq_refl)as[(((St&_) &_) &_)|((v&Bad) &_)];[|discriminate Bad].
exact(proj1 St). }
refine(creation_word_exit owns base len watch root stack tail l input ctxt s0 k lower a u e t ev rec bs pl rows n bo arr tx log msg fence first buf d r D RA Reg Cell JL BL WL WH Below Journal U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain Ctx Run Flow Sender _).
intros pre rr RunP Fl.
pose proof(proj1(proj2(proj2 Layout)))as Ix.
pose proof(proj1 X)as Ex.
pose proof(proj1 Layout)as Floor.
pose proof(proj1(proj2 Layout))as Order.
pose proof Eq as Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
assert(ScratchE:Yb5 e Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(proj2(history_creation_setup owns base len watch input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site At Body Low Me Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (YhI a e _ _ _ _ _ owns Ea RA)Reg Cell WL WH pre rr RunP Fl))as W.
unfold Yj in W;rewrite(proj1 WORD_ADD_0)in W.
rewrite W,(f_equal memory Ea:memory e=memory a);reflexivity. }
refine(YinY op a u ev rec lower watch ltac:(cbn[List.In];intuition congruence)Fetch Ma Fr Gap(N.le_trans _ _ _ Lo Hi)Below Body Low _ _).
- intros e t rv At Eq Run _;exact(proj1(Step e t _ At Eq Run Logic.I)).
- intros e t ex At Eq Run _;destruct(Step e t _ At Eq Run eq_refl)as(W&St).
destruct(St ex eq_refl)as(A&C&Em&_);auto.
Qed.
End Qcg6.
Module Qcg7.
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
Import HostMemory.
Import QsC Qe5 QcM QT QrY Qaw QaF FrameIterationWork Qao Qah QQ QjO QaA QuY Qcfs Qd7 QcU Qap Qa3 Qas.
Import QfR QdU Qat Qdw QbZ Qd5 Qa5 QbR QaG QbI QaR QaI QbF Qji Qai Qb9 QpS Qcp QJ Qab Qaj Qfo Qcfj Qk9 QlO QiH QhE QlL Qk0 Qgw Qjp Qj1 QcF QjV QY QN Qar Qau QG Qay Qae QlX Qcu Qad Qcg0 Qcg6 QiK Qg8 QcOU QtP Qls Qri Qcq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yina input ctxt s0 k(head a b:state 64 HostMemory.HostMemory)Live lower(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start driver head -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower+1<=clock x ->YbX start x) ->Ym4 start(lower+1) ->YAV start(lower+1) ->YxG Live head a b lower ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->(w2n op=240 \/w2n op=245) ->evaluate(Yz,a)=(None,b) ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->Y7 a ->forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->YJH d e ev rec.
Proof.
intros D start U P Root Heads Warm Cr(x&pc&Prefix&Past&On&Run&Again&Time& -> &Pc&NC)Site Fetch No Op Body ev rec Ex Fr Gap Buf Arena d e Kind Hit Eq.
assert(Writer:List.In(w2n op)YfP)by(destruct Op as[->| ->];unfold YfP;cbn[List.In];auto 20).
set(y:=Ykr(dec_clock x)b pc)in*.
destruct(YaD YF YR(dec_clock x))as(j&W).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YCu(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Origin.
pose proof(YiD5 input ctxt s0 k(lower+1)D U P Warm Cr head x y j Root Prefix On Run Again ltac:(lia) (Heads x Past On ltac:(lia))W pc b op AS(NC j)N1 N2 ltac:(intros[I _];contradiction)NK Pc Origin Body eq_refl Fetch Op Arena ev rec Ex Fr Gap Buf)as Ready.
exact(proj1(proj2(Ready d e Kind Hit(reached_trans _ _ _ _ _ _ Origin Hit)Eq))).
Qed.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfv dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yrw x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YA b len a ->memory y a=memory x a).
Theorem history_creation_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start driver head ->YbO start lower ->YbV bs tx log bo arr floor ->Yjv head msg owns ->w2n(YD bs)+64<=w2n arr+128 -> (forall x,live_history L head x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall c len,sel c len ->owns c len) ->history_creation_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Incl.
intros a b op Edge0 At Fetch No Kind E Time Origin Live Next Bound Pop Diff.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygs a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycb a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya6(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YE in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(Yy9 a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(Ywh start a(lower+1)M(Qaw.Yab _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaI pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YjH bs tx msg fence first pre ev).
{ destruct(classic(YtK pre ev rec tail))as[Saved|Missing].
- exact(YuJ pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuT head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (YuU head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&Launch&_).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query)))as(_&Cr&Warm&_).
pose proof(Yina input ctxt s0 k head a b L lower op D U P Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Warm Cr Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Ready.
destruct Bounds as(_&JL&BO&_).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Ygw pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yho start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yi3 pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof T as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(proj2(proj1 Live)bs tx Bs Ts)as(Fields&TxRows&_).
refine(history_creation_dispatch_word owns c len addr root stack tail l input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log msg fence first buf(w2n op)D R(Incl c len Own)WordIn ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fetch U P Site Kind E ltac:(lia)Nest Xa Arena BufA Layout(YfD bs tx msg fence first pre a ev Eq Target)Res Ready _ _ Jname Fields TxRows).
- rewrite !Ybs;exact(f_equal panSem.Word(proj1 Child)).
- intros h0 P0.
destruct(YyA a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite A,(proj1 Child);apply Ybs|exact Ra].
Qed.
End History.
End Qcg7.
Module Qcg8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat QZ QT Qcb Qan Qao Qaif QaI Qai QQP QJ QaW QeF QcYc QY QN QG Qa3 QfS Qay Qal1 Qjh.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem Yinb input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdQ start sys bs arr ->w2n bs+80<=w2n(YD bs) ->w2n YG<=w2n bs ->exists post frame rec fee,reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post/\ (exists last,evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last)) /\ YH frame/\w2n rec+104<=w2n frame/\YqA post frame rec/\ spendable post frame+fee=30000000.
Proof.
intros D start At U P Cut Run Prior Cache Lo Sponge.
destruct(Yic9 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Prior Cache Lo)as(en&after&last&frame&msg&te&fence&first&Site&Tail&Exec&Time&Names&Layout&Packet&Link&Env&PaidA&Handle&ArgsA&Caller&tx&log&buf&Bound&J&Buf&world&item&Work&OriginCache&Cached&Pl&Gaps&Wa&Records&Prefix).
set(builder:=BuilderKeyBuffer buf)in*.
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C S A E B;exact(U p x f args b ls sh C S A E ltac:(lia))).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Site Tail)as Child.
assert(Prep:reached(Yh guestFn_process_unchecked_system_transaction)sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(YaP _ _ _ _ Child)as End;rewrite Run,Exec in End;cbn[snd]in End.
destruct(YdZB input ctxt s0 k after frame lower D Un Pn(reached_trans _ _ _ _ _ _ At Prep)ltac:(pose proof(evaluate_clock _ _ _ _ Exec);lia) (proj1(proj2 Layout)))as(m&rec&g&Fund&Msg&Root&Zero&Left&Spill&Iff&value&Pot&Rate).
rewrite Link in Msg;injection Msg as<-;change(Yj after msg 40=Word g)in Fund;rewrite PaidA in Fund;injection Fund as<-.
destruct(Ydf0 input ctxt s0 k sys after last lower frame msg te bs pl rows n bo arr tx log builder fence first D At Child U P ltac:(rewrite Run;exact Cut)Layout Link Env ArgsA Wa(conj Lo Bound)Sponge Handle Exec)as(raised&finish&Exit&Normal).
destruct raised.
{ change(Ybk after frame 64<3000)in Normal;unfold Ybk in Normal;rewrite Left in Normal;vm_compute in Normal;discriminate. }
destruct Normal as(Startup&Preserved&fee&F&Pay&S).
pose proof(Preserved rec Root)as Rt.
assert(Balance:spendable finish frame+fee=30000000).
{ unfold spendable;unfold Ybk in*;rewrite Left in Pay;rewrite S,Spill;change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 30000000:word 64))with 30000000 in Pay;lia. }
destruct Exit as(post&Path&Same&Up).
destruct Layout as(Fr&_&r&Cur&Gap).
rewrite(proj1(proj2 Root))in Cur;injection Cur as<-.
exists post,frame,rec,fee.
split;[exact(reached_trans _ _ _ _ _ _ Child Path)|split;[now exists last|]].
split;[exact Fr|split;[exact Gap|split;[exact(YbPj finish post frame rec Same Rt)|]]].
unfold spendable,Ybk,Yj;rewrite(f_equal fst Same:memory post=memory finish);exact Balance.
Qed.
End Qcg8.
Module Qcg9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qc60 QeD Q8L Qb7 QT Qcb Qkh Qan QaG Qah QaJ QbK QXv QaN QQ Qbo6 QaI Qb8 Qac Qai Qal5 Qee Qaf QJ QaW QeF Qcg8 QbV Qcf Qb4 QY QN QG Qay Q1u.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yinc input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell launch launched child head tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->YdQ start sys bs arr ->w2n bs+80<=w2n(YD bs) ->w2n YG<=w2n bs ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yce launch ->YE launch child ->Yko launch child ->Yc7 launch bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->reached Yce launch driver head ->Yli(Yc8 head) /\Yn2 head/\Y4m head/\YIT head.
Proof.
intros D start U P Out To Sys Cut Run Prior Cell Cache Lo Sponge Site Active Quiet Tables Call Head.
destruct(Yinb input ctxt s0 k sys fin lower bs pl rows n bo arr cell rv D Sys U P Cut Run Prior Cache Lo Sponge)as(post&frame&rec&fee&Ready& (last&Done) &Fr&Gap&Root&Balance).
destruct(Yg9 _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Done)as(u&fin0&Path&Launch&_&End).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Sys)as C.
pose proof(Ygyn sys u launch C Launch Site)as Eq;subst u.
rewrite Call in End;injection End as E1 E2;subst frame fin0.
pose proof(YaP _ _ _ _ Site)as Time;rewrite Run,Call in Time;cbn[snd]in Time.
pose proof(evaluate_clock _ _ _ _ Call)as T.
pose proof(Yay _ _ _ _ Ready)as Up.
pose proof(YaP _ _ _ _ Ready)as Post;rewrite Run,Done in Post;cbn[snd]in Post.
destruct(YhUf input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell post launch launch launched child head D U P Out To Sys Cut Run Prior Cell Ready ltac:(pose proof(evaluate_clock _ _ _ _ Done);lia)Path eq_refl Site ltac:(lia)Active Quiet Call Head)as(_&_&_&Place&Align&Fields).
destruct(Ycn _ _ _ U P)as(Un&Pn).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Here.
destruct(Yd8P input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log builder msg fence first D Un Pn Here ltac:(lia)Active Tables Call)as(en&mid&ret&actual&final&value&_&Entry&Body&Visit&Eq&_).
assert(actual=head)by exact(YXt sys actual head C(reached_trans _ _ _ _ _ _ Site Visit)(reached_trans _ _ _ _ _ _ Site Head)).
subst actual.
pose proof(YeQ input ctxt s0 k _ _ launch(strlit "evm_empty")D Here ltac:(cbn;auto))as Empty.
destruct(Ydf7 post launch en mid head child rec ret fee(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Ready))Empty(path_mapped _ _ _ _ M Here)Fr Gap Root Balance Path Quiet Entry Body Eq)as(Single&_&credit&Pot&Max).
split;[refine(YgAn head _ Align);exists credit;split;[exact Pot|lia]|].
split;[exists child,rec;exact Single|exact(conj Place Fields)].
Qed.
End Qcg9.
Module Qtd.
Import Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import Qab QsD QpI Qsc Qpz QeY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qe5 Qg6 Qat Qb1 Qdw Qan QaF FrameIterationWork Qa5 QaG Qnh QaR QQ QaI Qb8 Qai Qb9 QJ Qaj QrV Qo2 Qna QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qjp Qj1 QjK QcF Qb4 QaQ QN QgC QG Qa3 Qay Qcu.
Import Qrc Qqv Qo7 QcU Qgw Qr5 Qpe Qad Qah Qh0 Qbr QT QaL Qpd QoM Qpn QaE QpN QsI QjP Qjg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
  Lemma Yind input ctxt s0 k(s:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbO start lower ->code start=Yi ->reached QG.entry_call start driver s ->Yh6 start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall x,reached driver s Yb7 x ->YbC x log) ->YZ s bs tx msg fence first owns ->Yjv s msg owns -> (Yn2(Yc8 s) ->Ypo s bs msg(Yc8 s)) -> (forall child,YE s child ->Ybi s child msg) -> (forall ev,YE s ev ->Ybk s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ynu owns s ->YAL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower -> (lower+1<=clock s ->YrW start bs pl rows n bo arr tx log buf msg fence first(Yc8 s)) ->YkM s lower L -> (forall cut,lower<=cut ->YkM s cut L -> (forall x,live_history L s x ->Yan Yaq x=true ->cut+1<=clock x ->YhO start s bs pl rows n bo arr tx log buf msg fence first L x) -> (forall x,live_history L s x ->Yan Yaq x=true ->cut+1<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,YdR L s a cut ->exists frames,YfX bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yf2 sel s -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdR L s a cut ->Yf2 sel a) ->forall x,live_history L s x ->Yan Yaq x=true ->cut+1<=clock x -> (Yidj arr tx dir owns)x) -> (YLg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns)start s lower -> (Yidl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns)s lower lower/\ (forall x,live_history L s x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start s bs pl rows n bo arr tx log buf msg fence first L x) /\ (forall x,live_history L s x ->Yan Yaq x=true ->lower+1<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) /\ (forall a,YdR L s a lower ->exists frames,YfX bs pl rows n bo arr tx log buf msg fence first a frames) /\ (forall sel,Yf2 sel s -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdR L s a lower ->Yf2 sel a).
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel0 Limits Supply.
assert(Map:mapped start)by exact(conj Code(YQ guestAst _ s0 D)).
assert(Block:forall x:state 64 HostMemory.HostMemory,YZ x bs tx msg fence first owns ->YgB0 x).
{ intros x(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
exists bs;split;[exact Bs|change(w2n Yy)with scratchStart in Hi;lia]. }
assert(After:w2n log+YP<=w2n tx)by(destruct Geo as(_&JEnd&Gap&Rest);lia).
pose proof(N.le_trans _ _ _ Sponge Low)as Front.
assert(Facts:forall cut,lower<=cut ->YkM s cut L -> (Yidl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns)s lower(cut+1) ->(forall x,live_history L s x ->Yan Yaq x=true ->cut+1<=clock x ->YhO start s bs pl rows n bo arr tx log buf msg fence first L x) /\ (forall x,live_history L s x ->Yan Yaq x=true ->cut+1<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) /\ (forall a,YdR L s a cut ->exists frames,YfX bs pl rows n bo arr tx log buf msg fence first a frames) /\ (forall sel,Yf2 sel s -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdR L s a cut ->Yf2 sel a)).
{ intros cut Le Fuel Dispatch.
assert(Uc:YC QG.entry_call start cut)by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YB QG.entry_call start cut)by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(BalanceAt:YAL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s cut).
{ intros a u op Hit Fetch Eq T Run End;exact(Balance a u op Hit Fetch Eq T Run ltac:(lia)). }
assert(DispatchAt:(forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->YH2(w2n op) ->~(w2n op=71/\Ynu owns a) -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->cut<=clock b ->YdR L s a(cut+1) ->L a -> (List.In(w2n op)YfP ->YiG0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op cut))).
{ intros a b op Hit Fetch Price Read Byte Case Self Height Change Run End(pre&Prefix&Guard&Tick&Same&Hist)Live Writer wide Choice More steps dest fn args ret Route Site res z Call Flow Z.
exact(Dispatch a b op Hit Fetch Price Read Byte Case Self Height Change Run ltac:(lia) (ex_intro _ pre(conj Prefix(conj Guard(conj Tick(conj Same Hist)))))Live Writer wide Choice More steps dest fn args ret Route Site res z Call Flow ltac:(lia)). }
pose proof(YiZA bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s cut D Uc Pc(fun h H=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target BalanceAt(fun T=>Entry ltac:(lia))Fuel DispatchAt)as Step.
destruct(YiZ8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s cut D Uc Pc(fun h H=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target BalanceAt(fun T=>Entry ltac:(lia))Fuel Step DispatchAt)as(Regions&Heads).
destruct(Seeds cut Le)as(_&_&_&_&Light&LaunchReady&Layout&Clean).
assert(Uc1:YC QG.entry_call start(cut+1))by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc1:YB QG.entry_call start(cut+1))by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(Tables:forall y,L y ->YZ y bs tx msg fence first owns/\ Yam y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw y).
{ intros y((R&Link) &_);exact(conj(proj1 R)(conj(Yet y bs tx msg fence first _ owns(proj1 R)Sub)Link)). }
destruct(YicU input ctxt s0 k cut s bs pl rows n bo arr tx log buf msg fence first floor owns L D At Uc1 Pc1 Front(proj1 Geo)After Bound Geo(fun z Pr G Time=>Fuel z Pr G ltac:(lia))Query0 Journal Tables Heads Light LaunchReady Regions Layout Clean)as(Packets&Buff&Writers&Motion&Steps).
assert(Every:forall x,live_history L s x ->Yan Yaq x=true ->cut+1<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x).
{ intros x Hist On T;exact(YYE input ctxt s0 k s(cut+1)bs pl rows n bo arr tx log buf msg fence first L D At(proj1 Geo)After(fun B=>Entry ltac:(lia))Packets Steps x Hist On T). }
assert(Storage:forall a,YdR L s a cut ->exists frames,YfX bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x&Pr&On&T&Same&Hist).
destruct(proj1(proj1(Heads x Hist On T)))as(ev&rec&tail&root&stack&Exec&_&Spill&_).
pose proof(proj1 Exec)as(E&Cur&_).
exists(cons(ev,rec)tail).
exact(YgL bs pl rows n bo arr tx log buf msg fence first x a _ Same(Every x Hist On T ev rec tail(conj E(conj Cur Spill)))). }
assert(Moves:forall last,live_history L s last ->cut<clock last ->Y7C s(clock last-1)).
{ refine(YiYT input ctxt s0 k s cut bs pl rows n bo arr tx log buf msg fence first L D Map At Uc Pc Front(proj1 Geo)After Fuel Buff Motion _).
intros x Pr On Time Hist.
destruct(proj1(proj2(Heads x Hist On ltac:(lia))))as(Full&Stack&Own0&Order).
exact(conj Full(conj Stack(conj Own0(conj Order(Every x Hist On ltac:(lia)))))). }
refine(conj Heads(conj Every(conj Storage _))).
exact(fun sel=>YiYV s cut bs pl rows n bo arr tx log buf msg fence first L sel M Storage Moves). }
assert(Build:forall cut,lower<=cut ->YkM s cut L -> (Yidl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns)s lower(cut+1) ->(Yidm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns)start s cut).
{ intros cut Le Fuel Dispatch.
destruct(Facts cut Le Fuel Dispatch)as(Heads&Every&Storage&Clear).
intros x Hist On T;split;[exact(Heads x Hist On T)|split;[exact(Every x Hist On T)|]].
exact(Limits cut Le Fuel Heads Every Storage Clear x Hist On T). }
pose proof(Yidn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Supply Build)as Derive.
split;[exact(Derive lower(N.le_refl _)Fuel0)|].
refine(Facts lower(N.le_refl _)Fuel0(Derive(lower+1)ltac:(lia)_)).
intros x Past On Time;exact(Fuel0 x Past On ltac:(lia)).
Qed.
End Driver.
End Qtd.
Module QcgA.
Import Qceb Qpp Qcef Qceg Q7t Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX Qo7 QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9.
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
Import SourceSemantics Parameters.
Import QaC Qat Qb1 QT QU Qdw Qkh Qan Qa5 QaG QaR QQ QaI Qb8 Qai Qb9 QJ Q0K QlO QhE Qjw QcU Qjp Qj1 QjK QcF QbV Qfp Qb4 QaQ QN QgC QG Qa3 Qay Qcu Qx1 Q0v Qp4 Qo2 QbS Qd2 Qna Qgz.
Import QV9 FrameIterationWork.
Import QuS Qccv Qccs Qcct Qccu Qau Qk9 Qccx Qcfc Ql6 QX6 QcWl QMX Qcfh Q7t Qgw Qcdn QcX2 Qar Qcw Qcdp Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qns Qmi Qpn QoM QiH Qjg QcZK QrH QY Qah Qpe QcXN QcR0 Qaw Qab Qbr QcQ8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qat Qb1 QgB QU Qdw Qge Qan FrameIterationWork Qa5 QaG QaR QQ QaI Qb8 Qai Qb9 QrV Qna QiH Qpg Qsg Qjp Qj1 QjK QcF Qb4 QaQ QN QgC QG Qay Qcu.
Import Qrc Qqv Qo7 Qpz QcQ8 QqM QcR0 QhE QbF Qa3 QbV Qgw QcTv QqO QJ QcU Q0K QlO Qo2 QcSL QV9 Q0v Qoi Qx1 Qd2 Qjw QMX QbS QdQ Qcw Qtt Qk9 Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import QY Qab QpI Qr5 Qpe Qah Qh0 Qbr QT QoM Qpn QaE QpN QsI QjP Qjg Qtd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Head.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yaw x) /\Ycp x.
  Theorem Yine input ctxt s0 k(head:state 64 HostMemory.HostMemory)high:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->code start=Yi ->reached QG.entry_call start driver head ->Yh6 start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall x,reached driver head Yb7 x ->YbC x log) ->YZ head bs tx msg fence first owns ->Yjv head msg owns -> (Yn2(Yc8 head) ->Ypo head bs msg(Yc8 head)) -> (forall child,YE head child ->Ybi head child msg) -> (forall ev,YE head ev ->Ybk head ev 16=0) ->mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->Ynu owns head -> (high+1<=clock head ->YrW start bs pl rows n bo arr tx log buf msg fence first(Yc8 head)) ->YkM head high Live ->Ybc start pl ->YgM start driver head -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len) ->Live head ->Yfv dir(w2n arr+128) (w2n tx)sel head ->Yf2 sel head -> (forall p len,sel p len ->owns p len) -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->YLg bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high -> (Yidm bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high) /\ (Yidl bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high high) /\ (forall a b,reached driver head Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->high<clock b ->YdR Live head a high ->Live a ->forall ep,evaluate(QdQ.epilogue_call,a)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->evaluate(Yf8,ep)=(None,b) -> (YbB ep bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yaw ep) ->YiMJ bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns ep high) /\ YikY bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high.
Proof.
intros D start U0 P0 Seeds HeadCode Site Digit Sponge Low Floor PL Sub Bound Geo Journal Reg Query Initial Links Empty Mhead Own Room Target Entry HeadFuel Nib Origin SubR Init Selected ClearHead Incl Sizes SupplyAt.
assert(M:mapped start)by exact(conj HeadCode(YQ _ _ _ D)).
pose proof(proj1 Geo)as Before.
assert(After:w2n log+YP<=w2n tx)by(destruct Geo as(_&A&B&C&_);lia).
assert(Arr:w2n arr+128<=w2n tx)by(destruct Geo as(_&_&_&C&_);exact C).
assert(CatalogFloor:w2n arr+128<=floor)by(destruct Geo as(_&_&_&_&C);exact C).
assert(Balance:YAL bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros a b op Here.
exact(YQD input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns driver head a b op D U0 P0 Digit Nib Sponge Low Floor PL Origin Site Here Room SubR Bound Geo). }
assert(HeapWords:forall en,reached driver head Qcw.finish_body en ->YbC en log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k high Qcw.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qcw.finish_body en ->YbC en log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high Yrx).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YZz input ctxt s0 k high Qcw.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(Setters:forall en,reached driver head Qcw.finish_body en ->YbC en log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yrx u v/\Yaw v)).
{ intros en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:YgM start Qcw.finish_body en).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
exact(proj2(YIz input ctxt s0 k high Qcw.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names ltac:(split;reflexivity)LocalOrigin(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
  assert(ReadParts:forall cut,high<=cut ->YkM head cut Live -> (forall x,live_history Live head x ->Yan Yaq x=true ->cut+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->cut+1<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,YdR Live head a cut ->exists frames,YfX bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yf2 sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdR Live head a(cut+1) ->Yf2 sel a) -> (forall a,reached driver head Ybq a ->YbC a log ->YF4 a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybq) /\ covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel/\ history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut).
{ intros cut Le Fuel Heads Every Stored ClearCache.
assert(Uc:YC QG.entry_call start cut)by(intros p y f args b ls sh C0 S A E B;exact(U0 p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YB QG.entry_call start cut)by(intros tag y sp fp S B;exact(P0 tag y sp fp S ltac:(lia))).
destruct(Ycn _ _ _ Uc Pc)as(Uplus&Pplus).
assert(Sc:YbO start cut)by(intros h T;exact(Seeds h ltac:(lia))).
assert(HeapWordsAt:forall en,reached driver head Qcw.finish_body en ->YbC en log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HeapWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(HighWordsAt:forall en,reached driver head Qcw.finish_body en ->YbC en log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut Yrx).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HighWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(SettersAt:forall en,reached driver head Qcw.finish_body en ->YbC en log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yrx u v/\Yaw v)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(Setters en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(PublishSites:forall a,reached driver head Ybq a ->YbC a log ->YF4 a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybq).
{ intros a Here Names.
refine(YIz input ctxt s0 k cut Ybq a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub Heads Incl(fun p len S=>proj2(Sizes p len S))Every(ClearCache sel ClearHead Sizes))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Site Bound Heads Incl PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel start head cut Site(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _))))))) (fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qcw.finish_body en ->YbC en log ->forall b len p,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->YA b len p ->YZy Qcw.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qcw.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room b len p(Incl b len Pick)Cell0 L).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M(Qaw.Yab _ _ _ D)Site ltac:(lia)ltac:(lia)ltac:(lia)Mhead Own Room Geo Sub Heads Every Incl Stored CodeWords HeapWordsAt HighWordsAt)as BodyWords.
assert(LocalFinish:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge ReadA.
split.
{ destruct OriginA as(pre&Past&On&Tick&Same&Hist).
destruct(Heads pre Hist On Tick)as((Bank&Keys) &_).
exists pre;exact(conj Past(conj On(conj Tick(conj Same(conj Bank(Yi0B bs tx msg fence first pre Keys)))))). }
assert(OwnedReads:Yfv dir(w2n arr+128) (w2n tx)owns a).
{ exact(YP9 a dir(w2n arr+128) (w2n tx)sel owns Incl ReadA). }
assert(TimeB:cut+1<=clock b)by lia.
destruct(Sc cut(N.le_refl _))as(_&_&_&_&_&_&Layout0&Clean0).
refine(YiYs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head a ep cut Mhead Hit Geo Heads Stored OriginA LiveA Epi Kind _).
exact(Yikc bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k cut head a ep b D Layout0 Uc Pc Clean0 Mhead Site Hit Done E TimeB OriginA Heads Epi Kind Arm(YiZ7 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head a b ep cut stop sel OwnedReads ltac:(lia)Sub eq_refl Mhead Hit Geo Heads Stored Done E TimeB OriginA LiveA Epi Kind Arm Ge BodyWords(fun en z result child0 rec parent prev EntryE=>Yikj bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut Mhead Own Room Bound Geo SettersAt a ep en z result child0 rec parent prev OriginA LiveA Heads Every Epi Kind EntryE) (creation_covered bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M Site PublishSites(fun p len S=>conj(proj1(Sizes p len S))(proj1(proj2(Sizes p len S))))Incl Mhead Room Bound SubR Geo Stored BodyWords Heads a b Hit Done E TimeB OriginA LiveA ReadA ep Epi Kind(actual_child_path a ep Done Epi Kind)Arm Ge))). }
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M Site PublishSites(fun p len S=>proj1(proj2(Sizes p len S)))Incl Mhead Room Bound SubR Geo Stored LocalFinish BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Incl Site Bound Geo Heads(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Incl Site Bound Geo(N.le_trans _ _ _ Sponge Low)Query Empty Heads(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub(proj1 M)Fuel(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))Heads Incl(fun p len S=>proj2(Sizes p len S))Stored(ClearCache sel ClearHead Sizes) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D M Uc Pc Site(N.le_trans _ _ _ Sponge PL)CatalogFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D M Site Digit PL Bound Geo Writers)as Reads.
exact(conj PublishSites(conj LocalFinish Reads)). }
assert(ReadAt:forall cut,high<=cut ->YkM head cut Live -> (forall x,live_history Live head x ->Yan Yaq x=true ->cut+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->cut+1<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,YdR Live head a cut ->exists frames,YfX bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yf2 sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdR Live head a cut ->Yf2 sel a) ->covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel/\ forall x,live_history Live head x ->Yan Yaq x=true ->cut+1<=clock x ->Yfv dir(w2n arr+128) (w2n tx)sel x).
{ intros cut Le Fuel0 Heads0 Every Stored ClearCache.
destruct(ReadParts cut Le Fuel0 Heads0 Every Stored(fun r SeedR BoundR a O=>ClearCache r SeedR BoundR a(Ymn _ _ _ _ O)))as(_&Finish&Reads).
split;[exact Finish|].
intros x Hist On T.
exact(YCj Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead Reads)x Hist On ltac:(lia)). }
pose proof(Yind bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high D U0 P0 Seeds HeadCode Site Digit Sponge Low Floor PL Sub Bound Geo Journal Reg Query Initial Links Empty Mhead Own Room Target Balance Entry HeadFuel)as Build.
destruct Build as(Dispatch&Heads&Every&Stored&ClearCache);[|exact SupplyAt|].
{ intros cut Le Fuel0 Heads0 Every Stored ClearCache x Hist On T.
destruct(ReadAt cut Le Fuel0 Heads0 Every Stored ClearCache)as(_&Reads).
pose proof(Reads x Hist On T)as Read.
split;[exact(YP9 x dir(w2n arr+128) (w2n tx)sel owns Incl Read)|].
exists sel;split;[exact Read|split;[|exact Incl]].
exact(ClearCache sel ClearHead Sizes x(ex_intro _ x(conj(YVg _ _ _ Hist)(conj On(conj T(conj eq_refl Hist)))))). }
destruct(ReadAt high(N.le_refl _)HeadFuel Heads Every Stored ClearCache)as(LocalFinish&Reads).
split.
{ intros x H O T;refine(conj(Heads x H O T)(conj(Every x H O T)_)).
pose proof(Reads x H O T)as Read.
split;[exact(YP9 x dir(w2n arr+128) (w2n tx)sel owns Incl Read)|].
exists sel;split;[exact Read|split;[|exact Incl]].
exact(ClearCache sel ClearHead Sizes x(ex_intro _ x(conj(YVg _ _ _ H)(conj O(conj T(conj eq_refl H)))))). }
split;[exact Dispatch|split].
- intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge.
refine(proj2(LocalFinish a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge _)).
destruct OriginA as(pre&Past&On&Tick&Same&Hist).
exact(Yow _ _ _ _ pre a Same(Reads pre Hist On Tick)).
- intros a b AtFinish Done E Cost(pre&Prefix&On&Time&Frame&Past)_ ep Epi TimeEp frames Storage.
exact(YwI pre a dir _ Frame(Y7e _ _ _ _ _(Reads pre Past On Time))).
Qed.
End Head.
End QcgA.
Module QcgB.
Import Qp4 Qk9 Ql6 Qpp QcbB QbS QaC QcbC Qjg QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qat Qb1 Qdw Qan FrameIterationWork Qa5 QaG QaR QQ QaI Qb8 Qai Qb9 QJ QrV Qo2 Qna QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qjp Qj1 QjK QcF QbV Qb4 QaQ QN QgC QG Qa3 Qay Qcu.
Import Qrc Qqv Qo7 QcU Qgw Qr5 Qpe Qah Qh0 Qbr Qac QT QoM Qpn QpN QsI QjP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrq Qcd7 Qwg Qjg.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QceZ QcgA QrX QrO QrM QrN Qx1 Qd2.
Section Head.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yaw x) /\Ycp x.
Theorem Yinf input ctxt s0 k(head:state 64 HostMemory.HostMemory)high:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->code start=Yi ->reached QG.entry_call start driver head ->Yh6 start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall x,reached driver head Yb7 x ->YbC x log) ->YZ head bs tx msg fence first owns ->Yjv head msg owns -> (Yn2(Yc8 head) ->Ypo head bs msg(Yc8 head)) -> (forall child,YE head child ->Ybi head child msg) -> (forall ev,YE head ev ->Ybk head ev 16=0) ->mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->Ynu owns head -> (YrW start bs pl rows n bo arr tx log buf msg fence first(Yc8 head)) ->YkM head high Live ->Ybc start pl ->YgM start driver head -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len) ->Live head ->Yfv dir(w2n arr+128) (w2n tx)sel head ->Yf2 sel head -> (forall p len,sel p len ->owns p len) -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->high<clock x ->forall Inv,ordinary_storage_entry start head x bs pl rows n bo arr tx log buf dir msg fence first owns Inv.
Proof.
intros D start U P Seeds Cstart At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 Fuel Nib Under SubR Init Cover ClearSel Incl Sizes last Prefix On Tick Inv.
assert(Uy:YC QG.entry_call start(high))by(intros p0 s1 f args b ls sh A B C E T G;exact(U p0 s1 f args b ls sh A B C E ltac:(lia)G)).
assert(Py:YB QG.entry_call start(high))by(intros tag s1 sc fr A T B C;exact(P tag s1 sc fr A ltac:(lia)B C)).
assert(Balance:YAL bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns head(high)).
{ intros a u op Here Fetch Byte Own71 Rn Tm La.
exact(YQD input ctxt s0 k(high)bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns driver head a u op D Uy Py H1 Nib H2 H3 H4 H5 Under At Here H17 SubR H7 H8 Fetch Byte Own71 Rn Tm La). }
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
pose proof(path_mapped _ _ _ _(conj Code(YQ _ _ _ D):mapped start)At)as Mapped0.
assert(Handlers:YLg bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head(high)).
{ refine(YFi bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head(high)Mapped0(YFk bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)stop D(conj Code(YQ _ _ _ D))At eq_refl SubR H17 H8 H9(YFj bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)D(conj Code(YQ _ _ _ D))At Uy Py(YFh bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)stop D Under Uy Py Nib H2 H3 H8 eq_refl H17 SubR H11)))). }
destruct(Yine bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns sel input ctxt s0 k head(high)D Uy Py(fun h B=>Seeds h ltac:(lia))Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18(fun _=>H19)Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Handlers)as(Prior&Dispatch&Inputs&Restore).
  destruct(Ycn _ _ _ Uy Py)as(Uz&Pz).
assert(Keep:forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->high+1<=clock x ->live_history Live head x/\ (YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation(w2n stop-w2n reservation) /\Yaw x) /\Ycp x).
{ intros x0 Px Ox Tx.
refine((Yika bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns input ctxt s0 k head(high+1)D Uz Pz(fun h B=>Seeds h ltac:(lia))Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 _(fun _=>H19)_ _ Nib Under SubR Init _ _ x0 Px Ox Tx)).
- intros a u op Here Fetch Byte Own71 Rn Tm La;exact(Balance a u op Here Fetch Byte Own71 Rn ltac:(lia)La).
- intros z Pz0 Oz Tz;exact(Fuel z Pz0 Oz ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Tm O Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow EndTime.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)(Ymn _ _ _ _ O)Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr Tz Gn.
destruct(Inputs a b Hit Dn E ltac:(lia)(Ymn _ _ _ _ O)La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr ltac:(lia)Gn)as(Wr&St).
split;[|exact St].
intros site f args w body ls rt r0 z0 Al Rs Calls Ent call Evb Fr0 T0;exact(Wr site f args w body ls rt r0 z0 Al Rs Calls Ent Evb Fr0 ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Tep;exact(Restore a b Hit Dn E ltac:(lia)(Ymn _ _ _ _ O)La ep Epi ltac:(lia)). }
destruct(Keep last Prefix On ltac:(lia))as(H&L).
destruct(Prior last H On ltac:(lia))as((Bank&Pack&Target&Journal) &Store&_&Read).
exact(conj(conj Bank(conj Pack(conj Target(fun Pr _=>Journal Pr L))))(conj Store(conj H11 Read))).
Qed.
End Head.
End QcgB.
Module Qxo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhr QbSE Qg8 BBCopy QdU QcM Qzr Qb1 QT QbZ QaF Qcn FrameIterationWork Qa5 Qao QbU Qam Qbp QfE QbI Qah QaJ QSl Qcs Qbr QaR QQ QaI QjO Qac QcMN QcP2 Qji Qai QaA QJ QgS Qab QY QaL QN Qht QCO QG Qap QnO QfO QlX Qq3 QdS QkR Qa0 Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Import ListNotations.
Definition Ying(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242) ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yam a bs pl rows n bo arr tx log builder msg fence first/\ Ybi a ev msg/\YcD bs tx msg fence first x ev/\ (Yad a ev ->Y7(dec_clock x) ->forall h pre,reached Yz a(Yh(Yax(w2n op)))h ->Yl h=Yl(YaY a(n2w(w2n op))) ->evaluate(before_mark Yb4(Yh(Yax(w2n op))),h)=(None,pre) ->lower<=clock pre ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\ Yb6 pre tx/\ forall spec,List.In spec tx_rows ->Ygq pre tx spec).
Lemma Yinh input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->YTQ[60;59]start lower ->Ying start lower ->YB1 start lower.
Proof.
intros D start U P AWH Lookup GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap.
pose proof(YiB0 _ _(YiB2[60;59]_ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
destruct(Yi7p a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(Yhc(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycr a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMq(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj RM(conj Links(conj Targ _))).
intros Pb Arena h pre AtH En Prefix Time.
destruct(Carry Pb Arena h pre AtH En Prefix Time)as(Log&Order&Linked).
destruct(YiEA input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first pre D U P Site AtH Body Low Lop(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))En Fr Gap Ex Arena Lay Links W1 W2 Pb RM(YfD bs tx msg fence first x a ev eq_refl Targ)Log Prefix)as(Pass& (R&_&Reads) &J).
exact(conj(YIy x a pre ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl)Pass) (conj(conj R(conj Reads(conj Order Linked)))J)).
Qed.
End Qxo.
Module QZC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque guestAst Yi evaluate.
End QZC.
Module QcgC.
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
Import QdT QSE QbX QZ QT Qdz QeO Qb6S QJ Qab QqQ QN QG.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Definition Yini {F}(start:state 64 F)lower bo off i:=Yevh start lower bo off i/\ forall b z h t,reached QG.entry_call start Ylm b ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->evaluate(YjN,b)=(None,z) ->reached Ylm b Yjo h ->Yl h=Yl z ->clock h<=clock z ->evaluate(YgE,h)=(None,t) ->lower<=clock t ->Yj t bo off=Yj b bo off.
End QcgC.
Module QcgD.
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
Import BBCall BBCopy Qg1 FrameIterationWork Qa5 Qbr QaR QaI Qmo.
Import QN QJ Qab Qao.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Import QbF Qg1 QJ QN Qmo.
End QcgD.
Module QcgE.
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
Import BBCall BBCopy Qg1 FrameIterationWork Qa5 Qbr QaR QaI Qmo.
Import QN QJ Qab Qao.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Import QbF Qg1 QJ QN Qmo.
End QcgE.
Module QcgF.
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
Import BBCall BBCopy Qg1 FrameIterationWork Qa5 Qbr QaR QaI Qmo.
Import QN QJ Qab Qao.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Import QbF Qg1 QJ QN Qmo.
End QcgF.
Module QcgG.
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
Import BBCall BBCopy Qg1 FrameIterationWork Qa5 Qbr QaR QaI Qmo.
Import QN QJ Qab Qao.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Import QbF Qg1 QJ QN Qmo.
End QcgG.
Module QcgH.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgH.
Module QcgI.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgI.
Module QcgJ.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgJ.
Module QcgK.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgK.
Module QcgL.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgL.
Module QcgM.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgM.
Module QcgN.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgN.
Module QcgO.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgO.
Module QcgP.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgP.
Module QcgQ.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgQ.
Module QcgR.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgR.
Module QcgS.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgS.
Module QcgT.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgT.
Module QcgU.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgU.
Module QcgV.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgV.
Module QcgW.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgW.
Module QcgX.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgX.
Module QcgY.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcgY.
Module QcgZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import QcXR QcHu Qat Qku QUL Qaw QIY Qlf QcFE Qbj Qah QaJ QaN QQ Q69 QcFF Q0d Qac Qai Qol Qc0 QJ QY QN QG QRv Qdl Qae Qak Qba QxT Qcu.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example admission_sender_local:spine_slot YeU(strlit "sender")Yf1=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yinj input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Y6P start pre m e first lower bs pl rows n bo arr ws cells ->Yaw m ->exists p,caller_path(Yfu "price")Yf1 p(Ydm false)m/\ caller_path YeU Yee e Yf1 p/\lower<=clock p/\Yaw p.
Proof.
intros D start U P(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap)Links.
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y1g start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUe start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)as(Im&FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc0.fresh_tx_call pre)by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(First:first_before(Yfu "price")YeU(Ydm false)=Some Yf1)by(vm_compute;reflexivity).
destruct(YwO(Yfu "price")YeU _ _ _ _ _ Path First)as(p&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&hcat&tabcat&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_route input ctxt s0 k m p lower D U P At ltac:(lia)Head)as(alloc&key&ToAlloc&Hp&Sender&Transfer).
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At ToAlloc Tm Mf Seed Im Floor BufLow Buf Group Scan Margin Ptr Gap)as(G&C&Words).
pose proof(cut_path_reaches _ _ _ _ _ ToAlloc)as R.
pose proof Group as(h&_&_&H&_&Limit&_&_&Bg&Tg&_).
destruct(YpF(mark_bind "sender" "alloc")_ m alloc YD6(w2n h) (proj1(proj2 alloc_observers)) (proj1(path_mapped _ _ _ _ M At)) (proj1 alloc_floor_checks)ltac:(exists h;split;[exact H|lia])R eq_refl)as(key0&Hk&Lh&_).
unfold Yn in Hk;rewrite Hp in Hk;injection Hk as<-.
destruct Im as((hh&sk&hdr&tab&_&_&_&Ord&_) &_).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor ltac:(lia)ltac:(lia)G C)as(Fit&_& (Live&Bounds&_) &Sc&Keep).
pose proof Live as(stop&_&_&Pstop&_&_&_&_&Bp&Tsp&_).
pose proof(Bounds stop Pstop key 24(or_intror(conj eq_refl eq_refl)))as(_&_&KeyEnd).
exists p;split;[exact Head|split;[exact Tail|split;[lia|]]].
assert(Grow:w2n h<=w2n stop)by lia.
refine(YiZO m p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group(Gap _ _ _ Group)Margin ltac:(lia) (ex_intro _ h(ex_intro _ stop(conj H(conj Pstop Grow)))) (YbJ _ _ _ _ A) (reached_byte_order _ _ _ _ A)_ _ _ Links).
- now rewrite Bp,Bg.
- now rewrite Tsp,Tg.
- intros h0 x Ph Lx Ex Away;unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
rewrite Keep by lia;exact(Words h x H Away Ex).
Qed.
End QcgZ.
Module Qcga.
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
Import Qg1 Qai QJ QN QG Qmo Qwu.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Import QcHu QcgZ Qak Qcu QgN QIY QaN Qol.
Definition Yink(start:state 64 HostMemory.HostMemory)lower:=forall pre m env first bs pl rows n bo arr ws cells,Y6P start pre m env first lower bs pl rows n bo arr ws cells ->YcM pre bs/\(forall p,caller_path(Yfu "price")Yf1 p(Ydm false)m ->caller_path YeU Yee env Yf1 p ->lower<=clock p ->Yaw p ->Yaw env).
Lemma Yinl input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yink start lower ->YhrP start lower.
Proof.
intros D start U P Step pre m env first bs pl rows n bo arr ws cells Path.
destruct(Step pre m env first bs pl rows n bo arr ws cells Path)as(Link&Pass).
split;[exact Link|intro Fresh].
destruct(Yinj input ctxt s0 k pre m env first lower bs pl rows n bo arr ws cells D U P Path Fresh)as(p&Head&Tail&Time&Live).
exact(Pass p Head Tail Time Live).
Qed.
End Qcga.
Module Qcgb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaK Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcQ Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau QbA Qbi Qa7 QcI Q8w QtX QkU Qcv Qfj Qbk QTf Qbh Q7n.
Import Qck QcJ QbC Qcy QdS QgN.
Import Qcu QhH Qay.
Lemma Yinm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:Ya2 s bs pl rows n bo arr tx log builder ->Yn s hp ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->List.In spec(if blk then block_rows++[YaJ]else tx_rows) ->let base:=if blk then bs else tx in record_offset spec+8<=(if blk then 80 else 72) ->Yao s base(record_offset spec)(Yq item) ->YaR s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory t a=memory s a) ->Yao t base(record_offset spec)(Yq item) /\YaR t stop item.
Proof.
intros(h&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds)Ptr BoLo ArrLo Member base Off Slot R Grow Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaU s base)(if blk then block_rows++[YaJ]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybo s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh&Apart).
pose proof(YaQ s hp q Fresh)as Ready.
assert(E:item=q)by(apply(Ya8 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell| | |]];unfold base;destruct blk;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- apply(Yrr t hp stop q Grow);apply(YeM s t hp q R Dom Byte).
assert(O:YdC(Ybz bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg[L End];pose proof Ready as(Base&W&Str&Contents).
destruct(YcF s hp _ _ _ _ Contents Base Str b len Seg)as(Low&Len&Roof).
pose proof(Apart _ _ _ _(active_key_region bs pl rows n bo arr tx log builder)Seg)as Outside.
specialize(Apart _ _ _ _ O Seg);unfold YU in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
unfold YU in Outside;apply Keep;lia.
Qed.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Lemma Yinn {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Ya2 s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx -> (exists hp stop,Yn s hp/\Yn t stop/\w2n hp<=w2n stop) ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall h a,Yn s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->(w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory t a=memory s a) ->Yaw s ->Yaw t.
Proof.
intros Group BoLo ArrLo(hp&stop&H&P&Le)Dom Byte GB GT Older Links b u B U.
pose proof Group as(h&old&fresh&Ptr&_&_&BT&Th&Bg&Tg&Block&Tx&_).
rewrite GB in B.
rewrite GT in U.
rewrite Bg in B;injection B as<-;rewrite Tg in U;injection U as<-.
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Links bs tx Bg Tg)as(Floor&Fields&hb&q&Pb&Sb&Rb&Wb).
split;[|split].
- apply(Yh7 s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(Older hp _ H);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybo s tx _ _ spec Tx I)as(pre&item&post&Eq& (Sl&_)).
destruct(Yinm s t bs pl rows n bo arr tx log builder hp stop false spec r Group H BoLo ArrLo I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yn in Pb;rewrite H in Pb;injection Pb as<-.
assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Yinm s t bs pl rows n bo arr tx log builder hp stop true _ q Group H BoLo ArrLo Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End Qcgb.
Module Qcgc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 Qdr QeW Qah QQ QG QN QJ QY Qae QbA Qa0 QaT Qau Qar Qay Qat QZ Qab QU Qac QcQ QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qa7.
Import QhH QauW Qp8 Qbb.
Import panLang.
Import QT Qez Qct.
Local Abbreviation body:=(Yh guestFn_get_code).
Import Q47 QcQM QfR Qcgb Qb3N Qcu.
Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (YcH bs pl rows n bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YD bs).
Lemma Yino(s t:state 64 F):mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(Yd5 40 "k",s)=(None,t) ->Yaw s ->Yaw t.
Proof.
intros M Layout Own Bound Addr Run Links.
pose proof Layout as((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(YlX s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Le:layout en)by(change(layout(Yl en));rewrite Entry;exact Layout).
assert(Se:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,YcJ addr(record_key_size row)a ->exists b len,extra b len/\YA b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold YA;rewrite(Yov addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
apply(Ycb fin t Exit).
exact(Yem1 bs pl rows n bo arr tx log buf extra en fin false row(Yq item)addr(n2w 1)rv Le(Ycb s en Entry Links)ltac:(intro E;discriminate E)Member Se Me T K V Fit Query Body).
Qed.
Theorem Yinp(s t:state 64 F)rv:mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Yaw s ->Yaw t.
Proof.
intros M Layout Own Key Low Bound Run Links.
destruct(YeB1 s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia)Run)as[(Data&Dom&Byte)|(u&mid&At&K&Gl&Dom&Byte&Around&Mark&Final&Df&Bf)].
- exact(YIh s t Data Dom Byte Links).
- pose proof(YekQ s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
apply(YIh mid t Final Df Bf).
apply(Yino u mid(path_mapped _ _ _ _ M At)Lu Own Bound K Mark).
pose proof Layout as((h&_&_&H&_) &_).
assert(Hu:Yn u h)by(unfold Yn;now rewrite Gl).
refine(Yinn s u bs pl rows n bo arr tx log(BuilderKeyBuffer buf) (proj1 Layout)Low Bound(ex_intro _ h(ex_intro _ h(conj H(conj Hu(N.le_refl _)))))Dom Byte _ _(fun h0 x _ _ _=>Around x)Links);now rewrite Gl.
Qed.
End Code.
Import QTL Q5N QtZ Qb7.
Theorem Yinq input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)sender in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body s ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YcH bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Yaw s ->Yaw t.
Proof.
intros regions D start Out Site Cell Buf Early End Layout Scan Run Links.
destruct(YoU input ctxt s0 k out body s D Out Site)as(block&Name&Key).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in Name;injection Name as<-.
pose proof(Yv0 input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
refine(Yinp bs pl rows n bo arr tx log buf regions s t rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))Layout _ Key ltac:(lia)ltac:(lia)Run Links).
left;split;[apply active_key_region|lia].
Qed.
End Qcgc.
Module Qcgd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 Qdr QeW Qah QQ QG QN QJ Qaf QY Qae QaT Qau Qat Qck Qab Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qel QhN QT.
Import Q7R Q6X QaN QbW ProtectedGlobal Qak QD1.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Qpl Qb2z QxA Q7X QcV Qbg QaV QuJ Qa8 Qag Qb7 QDF.
Local Abbreviation body:=(Ysu).
Local Definition names:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false].
Local Example keep_names:YeeC YelD names body=true.
Proof. vm_compute;reflexivity. Qed.
Import QcQK Qcu.
Theorem Yinr input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor extra:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body s ->w2n bs<=floor ->YcH bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Yaw s ->Yaw t.
Proof.
intros D start Out Site Floor Layout Scan Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good Bad Out)as(q&st&Mark&Visit&Tail).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Tail Site)as Full.
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cs.
destruct(Ycql input ctxt s0 k st D Visit)as(owner&ws&B&W&Space).
pose proof Layout as(Group&_).
pose proof Group as(h&_&_&H&A&Limit&_&_&Bs&_).
rewrite(proj2(Yaj _ _(proj1 QuJ.block_pointer_after_init)_ _ _ _ Cs(proj2 QuJ.block_pointer_after_init)Full))in Bs.
rewrite Bs in B;injection B as<-.
assert(Ws:FLOOKUP(globals s)Yh2=Some(ValWord ws)).
{ rewrite(proj2(Yaj _ _ workspace_table_checked YeB st body s Cs eq_refl Full));exact W. }
assert(High:forall a,w2n bs<=w2n a ->memory t a=memory s a)by(intros a Above;exact(YeOU start s t ws rv M R Ws Run a ltac:(lia))).
assert(Names:forall nm,List.In nm names ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm).
{ intros nm Member;pose proof keep_names as Ok;unfold YeeC in Ok;rewrite List.forallb_forall in Ok;specialize(Ok nm Member);apply Bool.andb_true_iff in Ok as(Cl&Sf).
exact(Yap _ _ Cl(body,s)(proj1 Ms)Sf _ _ Run). }
assert(Ht:Yn t h)by(unfold Yn;rewrite Names by(left;reflexivity);exact H).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Grp:Ya2 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ exact(Yd2z s t bs pl rows n bo arr tx log _ h h Group H Ht A ltac:(lia) (Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl))))Dom Byte(fun a L _=>High a L)). }
exact(Y78 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Grp h h H Ht(N.le_refl _)Dom Byte(fun _ x _ L _=>High x L)).
Qed.
End Qcgd.
Module Qcge.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 Qdr QeW Qah QQ QG QN QJ QY QaT Qau Qay Qat Qab Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QTL.
Import QaN ProtectedGlobal Qak QD1.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Q0d Q8a Q5N Q69.
Import extra.
Import Qb2q Qb30 Q47 Qbf QaXj QdL SiteTracker QxA QeP Qih QbJ Qb7.
Import Qb2u Qb2t Qb2s Qp8.
Local Definition allowed f:=bool_decide(f=strlit "get_code") ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control YQf allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.
Import Qcgc Qcgd QcQM QfR Qcu.
Theorem Yins input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in let pair:=fun u:state 64 HostMemory.HostMemory=>YcH bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yaw u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out checked_account_tail s ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 key ->w2n tx<=w2n key ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End Al Above Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr(L&C&W);split;[change(YcH bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|exact(Ycb u v Fr W)]. }
assert(Calls:YlG checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(Yaa _ _ _ _ At)as R;pose proof(YeS _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as(L&Scan&W).
apply(Frame z(Yl z)eq_refl).
destruct Call as(vs&Args&Look&Tick);pose proof(Yda _ _ _ _(proj1 Ms)At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yh guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor key D Out Inner Cell Buf Early End L Scan Exec)as(Lz&Cz&_);refine(conj Lz(conj Cz _)).
exact(Yinq input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor key D Out Inner Cell Buf Early End L Scan Exec W).
+apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Ysu,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out Inner Floor L Scan Exec)as(Lz&Cz&Keep);refine(conj Lz(conj Cz _)).
exact(Yinr input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out Inner Floor L Scan Exec W).
- rewrite Cu in Look;pose proof(Yb2 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz);refine(conj Lz(conj Cz _)).
exact(YIh en z Data Dom Byte W). }
apply(Frame(Yl t)t eq_refl).
refine(Y0Q _ s pair(proj1 Ms)YQf allowed Calls _ _ checked_tail s t _(lr0 _ _)Run Logic.I(Frame s(Yl s)eq_refl Initial)).
intros p Sp;apply YdrC;exact(YcqY checked_account_tail s pair p Sp).
Qed.
End Qcge.
Module Qcgf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 Qdr QeW Qan Qai QG QN QJ Qaf QY QaT Qau Qay Qat Qab QU QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QaJ QTL.
Import QRv QaN ProtectedGlobal Qak QD1.
Import Qku.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Q0d Q5N Q69.
Import extra.
Import Qb2q Qb30 SiteTracker QbJ Qb7.
Import Qb31 QIY.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Import Qb32 QcEx QcEz QcEv QcF0 QcFH QcFK Qb2s Qb2p.
Import QcQM Qcge QfR Qcu.
Theorem Yint input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:let regions:=Ynn(YpB bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf1 p ->caller_path YeU Yee e Yf1 p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Yekj p tx h ->YcH bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->Yaw p ->exists bound,child_run Yf1 p Ytz bound/\caller_path YeU Yee e Ytz bound/\ Yaw bound.
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp Links.
destruct(YRf YeU Yee e p(strlit "price")(Comb[One;One;One;One]) (strlit "check_transaction")YaeQ Ytz eq_refl Path)as(pc&ls&rt&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yi)by(exact(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yak p _ _ _ _ _ _ _ _ C ProofBatch0076.Qb32.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qb32.YelE p vs check ls rt C Args Look)).
assert(Here:reached Yas out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(YiIE input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor key h value D U P(reached_trans _ _ _ _ _ _ Out Here)Run ltac:(lia)SB Floor ltac:(lia)Low Buf ltac:(lia)Se Al HKey Empty Q Lp Ce(Ycb p en eq_refl Links))as(next&last&Visit&End&Final&Send&Sm&Lm&Cm&Live).
pose proof Empty as(_&Htx&_).
destruct(Yins input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D Out(reached_trans _ _ _ _ _ _ Here Visit)Floor Low Buf Code Tx Al ltac:(lia)End(conj Lm(conj Cm Live)))as(Lz&Cz&Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
exists bound;split;[exact Edge|split;[exact Tail|]].
exact(Ycb last bound Final Sz).
Qed.
End Qcgf.
Module Qcgg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr Qah Qai QQ QG QN QJ QY QaT Qau Qat Qab QU QcQ QaP.
Import panLang.
Import Qaw QT QaJ.
Import QaN Qol ProtectedGlobal Qak QD1.
Import Qku QHG QiG.
Import extra.
Import SiteTracker QbJ Qb7.
Import QIY Qgs Qbg QaV QcEj Q8z QHG Qp8 Qb2p QG QJ QN QT QU QQ QY Qaw Qah Qai QaJ Qak QbX Qc0 Qab Qol QiG Qat QaN.
Import Parameters.
Import Qc0 Qat Qak QG QN QT QJ QQ QY Qai Qol QHG QcFF QcFE.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Import QcHu Qcgf Qcu.
Theorem Yinu input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Y6P start pre m e first lower bs pl rows n bo arr ws cells ->caller_path(Yfu "price")Yf1 p(Ydm false)m ->caller_path YeU Yee e Yf1 p ->Yaw p ->exists bound,child_run Yf1 p Ytz bound/\ caller_path YeU Yee e Ytz bound/\Yaw bound.
Proof.
intros D start U P(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap)Head Tail Links.
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y1g start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUe start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)as(Im&FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc0.fresh_tx_call pre)by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct ProofBatch0117.QcEj.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yig _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yekn input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key0&hi&Sender0&KeyAlign&Fit20&HKey&Ts&Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as<-.
exact(Yint input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs Links).
Qed.
End Qcgg.
Module Qcgh.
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
Import Qg1 Qai QJ QN QG Qmo Qcga.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Import QcHu Qak Qcu QgN QIY QaN Qol.
Import QJ Qcgg.
Definition Yinv(start:state 64 HostMemory.HostMemory)lower:=forall pre m env first bs pl rows n bo arr ws cells,Y6P start pre m env first lower bs pl rows n bo arr ws cells ->YcM pre bs/\(forall p,caller_path(Yfu "price")Yf1 p(Ydm false)m ->caller_path YeU Yee env Yf1 p ->lower<=clock p ->forall bound,child_run Yf1 p Ytz bound ->caller_path YeU Yee env Ytz bound ->Yaw bound ->Yaw env).
Lemma Yinw input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yinv start lower ->Yink start lower.
Proof.
intros D start U P Step pre m env first bs pl rows n bo arr ws cells Path.
destruct(Step pre m env first bs pl rows n bo arr ws cells Path)as(Link&Pass).
split;[exact Link|intros p Head Tail Time Live].
destruct(Yinu input ctxt s0 k pre m env first lower bs pl rows n bo arr ws cells p D U P Path Head Tail Live)as(bound&Edge&Post&Links).
exact(Pass p Head Tail Time bound Edge Post Links).
Qed.
End Qcgh.
Module Qcgi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr QN QJ QaT Qau Qat Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QRv QaN ProtectedGlobal Qak QD1.
Import Q8x Q8y QHG QiG Q0d Q69.
Import extra.
Import Qb2q Qb30 SiteTracker QbJ.
Import Qb31 QIY Qb32.
Local Abbreviation mark:=(Yfu "acct").
Definition second_account_site:=match first_before mark YeU Ytz with Some q=>q|None=>Skip end.
Import Qb35 QcEv Qb2t Qb2s.
Import QcQM.
End Qcgi.
