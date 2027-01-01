From Candidate Require Import ProofBatch0000 ProofBatch0012 ProofBatch0010 ProofBatch0002 ProofBatch0021 ProofBatch0003 ProofBatch0044 ProofBatch0005 ProofBatch0067 ProofBatch0009 ProofBatch0006 ProofBatch0020 ProofBatch0028 ProofBatch0023 ProofBatch0011 ProofBatch0029 ProofBatch0040 ProofBatch0060 ProofBatch0069 ProofBatch0071 ProofBatch0047 ProofBatch0055 ProofBatch0057 ProofBatch0056 ProofBatch0037 ProofBatch0059 ProofBatch0068 ProofBatch0038 ProofBatch0007 ProofBatch0039 ProofBatch0058 ProofBatch0026 ProofBatch0032 ProofBatch0004 ProofBatch0008 ProofBatch0001 ProofBatch0054 ProofBatch0051 ProofBatch0025 ProofBatch0072 ProofBatch0014 ProofBatch0013 ProofBatch0046 ProofBatch0036 ProofBatch0035 ProofBatch0024 ProofBatch0018 ProofBatch0119 ProofBatch0070 ProofBatch0079 ProofBatch0073 ProofBatch0019 ProofBatch0076 ProofBatch0049 ProofBatch0031 ProofBatch0075 ProofBatch0064 ProofBatch0081 ProofBatch0082 ProofBatch0052 ProofBatch0041 ProofBatch0095 ProofBatch0063 ProofBatch0065 ProofBatch0015 ProofBatch0017 ProofBatch0091 ProofBatch0043 ProofBatch0042 ProofBatch0022 ProofBatch0084 ProofBatch0083 ProofBatch0085 ProofBatch0078 ProofBatch0090 ProofBatch0066 ProofBatch0077 ProofBatch0086 ProofBatch0045 ProofBatch0089 ProofBatch0096 ProofBatch0100 ProofBatch0111 ProofBatch0080 ProofBatch0061 ProofBatch0034 ProofBatch0062 ProofBatch0092 ProofBatch0053 ProofBatch0087 ProofBatch0097 ProofBatch0074 ProofBatch0093 ProofBatch0094 ProofBatch0114 ProofBatch0098 ProofBatch0101 ProofBatch0102 ProofBatch0099.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE Observations SubmissionModel SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From InitE.Baseline Require Submission.
Module QcJI.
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
Import QN QT Qaa Qbe Qf0 QaQ Qau QZ7.
Import alignment.
Import Qat QNP Qfu Qa9.
Import Qks.
Import QN QT Qaa Qab QgM Qjy QJ QaQ Qau QZ7.
Import SourceSemantics.
Import extra.
Import Qks Qjy.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import QqU.
Import QCe.
Import Base.
Import QmZ QaX QCe QqU.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtM.
  Definition YSb(l:word 64)(n:N):=l=(n2w 1:word 64) /\n=24.
Definition read_segments(Q:word 64->table_instance->Prop)(b:word 64)(n:N):=exists rec q,Q rec q/\YV q b n.
Definition YzK(X:word 64->N->Prop)(Q:word 64->table_instance->Prop)(b:word 64)(n:N):=X b n \/read_segments Q b n.
Record read_tables {F}(s:state 64 F)(hp:word 64)(rows:word 64->table_instance->Prop)(X:word 64->N->Prop)(Q:word 64->table_instance->Prop):Prop:={
read_ready:forall rec q,Q rec q ->YeHt s hp q YSb;read_named:forall rec q,Q rec q ->memory s(rec+n2w 8)%w=Word(Yo q) /\exists r,rows rec r;read_total:forall rec r,rows rec r ->exists q,Q rec q;read_pairs:forall rec q rec' q',Q rec q ->Q rec' q' ->(rec=rec' /\q=q') \/Yau(YV q')q;read_outer:forall rec q,Q rec q ->Yau X q }.
  Definition Yqa {F}(X:word 64->N->Prop)(s:state 64 F)hp acc rows R out Q:=Yd6(YzK X Q)s s hp rows R out/\YgV s hp acc rows R(YzK X Q) /\read_tables s hp rows X Q.
Lemma Yhsr {F}(X Y:word 64->N->Prop)(s0 s:state 64 F)hp rows R out: (forall b n,Y b n ->X b n) ->Yd6 X s0 s hp rows R out ->Yd6 Y s0 s hp rows R out.
Proof.
intros Sub((G&XS&Fz) &Reg);split;[split;[exact G|split]|exact Reg].
- intros b n Yb;exact(XS b n(Sub b n Yb)).
- intros b n a Yb Ca;exact(Fz b n a(Sub b n Yb)Ca).
Qed.
Lemma Yhss {F}(X:word 64->N->Prop)(s0 s:state 64 F)hp rows R out:Yd6 X s0 s hp rows R out ->Yd6 X s s hp rows R out.
Proof. intros((G&XS&_) &Reg);split;[split;[exact G|split;[exact XS|intros b n a _ _;reflexivity]]|exact Reg]. Qed.
Lemma Yhst {F}(X Y:word 64->N->Prop)(s:state 64 F)hp acc rows R: (forall b n,Y b n ->X b n) ->YgV s hp acc rows R X ->YgV s hp acc rows R Y.
Proof.
intros Sub(Acc&Base&AS);split;[exact Acc|split;[exact Base|]].
apply(YeLl s s hp hp acc _ _ _ _ AS(N.le_refl _)eq_refl eq_refl);[|intros v H;exact H|intros;reflexivity].
intros b len[Rb|[Yb|Rw]];left;[left;exact Rb|right;left;exact(Sub b len Yb)|right;right;exact Rw].
Qed.
  Lemma Yhsu {F}(s t:state 64 F)hp stop q:YeHt s hp q YSb ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall c k a,YV q c k ->YD c k a ->memory t a=memory s a) ->YeHt t stop q YSb.
Proof.
intros(B32&Row&Apart&Owned)Le Dom Be Same.
split;[exact B32|split;[exact(Ysp t hp stop q(Yfc s t hp q Row Dom Be Same)Le)|split;[exact Apart|]]].
exact(Y0q s t hp q _ _ Row Dom Same Owned).
Qed.
Lemma reads_kept {F}(s t:state 64 F)hp stop rows rows' R out X Q:Yd6(YzK X Q)s s hp rows R out ->read_tables s hp rows X Q ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall rec r,rows rec r ->exists r',rows' rec r') ->(forall rec r',rows' rec r' ->exists r,rows rec r) -> (forall b n a,YtK rows R(YzK X Q)b n ->YD b n a ->memory t a=memory s a) ->read_tables t stop rows' X Q.
Proof.
intros Inv[Ready Named Total Pairs Outer]Le Dom Be Up Down Keep;split.
- intros rec q H;apply(Yhsu s t hp stop q(Ready rec q H)Le Dom Be).
intros c k a Seg;apply(Keep c k a);right;left;right;exists rec,q;auto.
- intros rec q H;destruct(Named rec q H)as(Cell&r&Hr);split;[|exact(Up rec r Hr)].
rewrite<-Cell;apply(Keep rec 24);[right;right;exists rec,r;split;[exact Hr|right;split;reflexivity]|].
destruct(YeLy _ _ _ _ _ _ _ Inv rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ r(conj Hr(or_intror(conj eq_refl eq_refl))))))))as(_&_&B).
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros rec r' H;destruct(Down rec r' H)as(r&Hr);exact(Total rec r Hr).
- exact Pairs.
- exact Outer.
Qed.
End QcJI.
Module QcJJ.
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
Import QN QT QU Qaa QaB Qvb Qbe Qf0 QZ Qag Qae Qad QaQ Qau Q0p QZ7.
Import alignment.
Import Qat QNP Qa9.
Import Qbg Qcq.
Import Qks.
Import QN QT QU QZ Qaa Qad QQ Qae Qab Qax QaB QgM Qjy QJ QaQ Qau QcH Qvg QZU QFU Qvb QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qks QFU Qjy QaB Qvb QZU Qvg.
Import QaxO.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP Q8a QR8.
Import QqU.
Import QCe.
Import Base.
Import QmZ QWV QWq QaX QCe QqU Q8a.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Quw Qev QES ProtectedGlobal.
Import QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtM QsF QcJH QcJI.
Lemma YLV {F}(X:word 64->N->Prop)(s t:state 64 F)hp acc rows R out Q:Yj t=Yj s ->Yqa X s hp acc rows R out Q ->Yqa X t hp acc rows R out Q.
Proof.
intros E(I&A& [Ready Named Total Pairs Outer]).
assert(Mt:memory t=memory s)by exact(f_equal(fun q:state 64 F=>memory q)E).
assert(Dt:memaddrs t=memaddrs s)by exact(f_equal(fun q:state 64 F=>memaddrs q)E).
assert(Bt:be t=be s)by exact(f_equal(fun q:state 64 F=>be q)E).
split;[|split].
- exact(Yhss _ s t hp rows R out(Yl0 _ s s t hp rows R out E I)).
- change(YgV(Yj t)hp acc rows R(YzK X Q));rewrite E;exact A.
- split;[| |exact Total|exact Pairs|exact Outer].
+intros rec q H;apply(Yhsu s t hp hp q(Ready rec q H)(N.le_refl _)Dt Bt);intros;now rewrite Mt.
+intros rec q H;rewrite Mt;exact(Named rec q H).
Qed.
  Theorem Yhsv {F}(X:word 64->N->Prop)(s t:state 64 F)heap acc rows R out Q key ptr:Yqa X s heap acc rows R out Q ->mapped s ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b n,X b n/\YD b n a) ->w2n key+20<=dimword 64 ->evaluate(YDp,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists heap' rows' Q',w2n heap<=w2n heap' /\YAc rows' ptr/\Yqa X t heap' acc rows' R out Q' /\ (forall p r,rows' p r ->rows p r \/exists l,p=ptr/\ptr=heap/\Yl t ptr 16=Word l/\forall c k,YV r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\ (forall p r,Q' p r ->Q p r \/exists l,p=ptr/\ptr=heap/\Yl t ptr 16=Word l/\forall c k,YV r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\ forall b n a,X b n ->YD b n a ->memory t a=memory s a.
Proof.
intros(Inv&AI&Rt)M K Qk Fit Run;pose proof AI as(Acc&Base&AS);set(W:=YzK X Q)in*.
pose proof Inv as(G&Reg);pose proof Reg as(Below&Data&Disj&Formed&Ro&Hp&Al&Limit).
pose proof(YeLz s heap acc _ _ AS)as AccB.
destruct(Below out 96 Ro)as(O1&_&O3).
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&Args&Look&CallA&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of CallA with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 40)val(proj1 M)eq_refl CallA)as(p&Ptr&Grow&Lim2& -> &Mem&Gz)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;pose proof Hp as Hp';unfold Yn in Hp';rewrite Hp' in Ptr;injection Ptr as<-.
set(tab1:=Yac heap(n2w 40))in*.
specialize(Grow Limit);change(w2n heap+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Me:mapped entry)by exact(YI _ _ _ _ CallA M).
assert(He:Yn entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite Gz,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord acc))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gz,FLOOKUP_UPDATE;exact Acc).
assert(Ke:FLOOKUP(locals entry)(strlit "addr")=Some(ValWord key))by(unfold entry;rewrite Yke by discriminate;exact K).
destruct(evaluate_invariants _ _ _ _ CallA)as(DomZ&_&BeZ&_).
destruct(Yhsq entry u heap tab1 _ Me He ltac:(unfold sourceBase in*;lia)Lim2 ltac:(apply aligned_align)(YaS _ _ _)Grow Tail)as(caller&fin&tab2&stop&HA&KA&At&Pub&FrU&Mc&AdC&Hc&Bd1& (Bd8&Bd9) &Before&T1&l1&C16&L1&T2).
assert(Kc:FLOOKUP(locals caller)(strlit "addr")=Some(ValWord key))by(rewrite KA;exact Ke).
destruct accounts_key_preserved as(Entries&Good).
assert(Ac:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord acc))by(rewrite(proj2(Yaf _ _ Entries _ _ _ _(proj1 Me)Good At));exact Te).
assert(DomC:memaddrs caller=memaddrs s)by(rewrite(proj2 Mc);exact(eq_sym(proj2 M))).
assert(BeC:be caller=be s)by(rewrite(reached_byte_order _ _ _ _ At);change(be z=be s);exact BeZ).
assert(MemKeep:forall a,w2n a+8<=w2n heap ->memory caller a=memory s a).
{ intros a Ba;rewrite(Before a Ba);change(memory z a=memory s a);rewrite Mem;reflexivity. }
pose proof(YeLT W s s caller heap heap rows R R G(N.le_refl _)DomC BeC(fun a _ B=>MemKeep a B)(fun b l H=>or_introl H)(fun l H=>H))as G1.
destruct T1 as((Dom0&Cell0) &T88&Empty1).
destruct(YeLP caller tab2 tab1 R YBT ltac:(unfold sourceBase in*;lia)Empty1 ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);lia))as(ks&ns&ord&half&St0&Segs).
set(rn:=fresh_row tab1 ks ns ord half)in*.
assert(High1:forall c k,YV rn c k ->w2n c+k<=w2n tab2)by(intros c k Seg;exact(Yjz caller tab2 rn c k(proj1(proj2 St0))Seg)).
assert(St:YeHt caller stop rn R)by(destruct St0 as(B&Rw&Rest);exact(conj B(conj(Ysp caller tab2 stop rn Rw ltac:(lia))Rest))).
assert(Cell:memory caller heap=Word(Yo rn)).
{ unfold Yl in Cell0;rewrite(proj1 WORD_ADD_0)in Cell0;exact Cell0. }
assert(DomH:memaddrs caller heap)by(rewrite(proj1 WORD_ADD_0)in Dom0;exact Dom0).
pose proof(YeLw W s caller heap stop rows R heap rn G1(N.le_refl _)ltac:(lia)ltac:(change(w2n heap+40<=w2n tab1);lia)ltac:(lia)Cell DomH St ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);right;lia)Segs ltac:(intros b0 n0 Rb;exact(proj2(proj2(Below b0 n0 Rb))))ltac:(lia))as G2.
set(rows':=fun rec q=>rows rec q \/(rec=heap/\q=rn))in*.
pose proof(HA stop Hc)as AlC.
assert(RegC:Y8X caller stop R out).
{ apply(regions_kept s caller heap stop R out Reg Hc AlC ltac:(lia)).
intros b0 n0 a0 Rb Ca;apply MemKeep;destruct(Below b0 n0 Rb);unfold YD in Ca;lia. }
assert(InvC:Yd6 W s caller stop rows' R out)by exact(conj G2 RegC).
destruct Rt as[Ready Named Total Pairs Outer].
destruct T2 as((Dom2t&Cell2) &_&Empty2).
destruct(YeLP caller l1 tab2 YSb YBT ltac:(unfold sourceBase in*;lia)Empty2 ltac:(intros b0 n0(-> & ->);change(w2n(n2w 1:word 64))with 1;unfold sourceBase in*;lia))as(ks2&ns2&ord2&half2&St2l&Segs2).
set(qn:=fresh_row tab2 ks2 ns2 ord2 half2)in*.
assert(HighQ:forall c k,YV qn c k ->w2n c+k<=w2n l1)by(intros c k Seg;exact(Yjz caller l1 qn c k(proj1(proj2 St2l))Seg)).
assert(St2:YeHt caller stop qn YSb)by(destruct St2l as(B&Rw&Rest);exact(conj B(conj(Ysp caller l1 stop qn Rw ltac:(lia))Rest))).
set(Q':=fun rec q=>Q rec q \/(rec=heap/\q=qn)).
assert(Lows:forall rec q,Q rec q ->forall c k,YV q c k ->w2n c+k<=w2n heap)by(intros rec q H c k Seg;exact(Yjz s heap q c k(proj1(proj2(Ready rec q H)))Seg)).
assert(QnB:forall c k,YV qn c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n stop)by(intros c k Seg;exact(YCN caller stop qn c k(proj1(proj2 St2))Seg)).
assert(XB:forall b n,X b n ->w2n b+n<=w2n heap).
{ intros b n Xb;destruct(YeLy W s s heap rows R out Inv b n(or_intror(or_introl(or_introl Xb))))as(_&_&B3);exact B3. }
assert(OldRow:forall rec r,rows rec r ->w2n rec+24<=w2n heap/\forall c k,YV r c k ->w2n c+k<=w2n heap).
{ intros rec r H;destruct(proj1(proj1(proj1 Inv))rec r H)as(_&_& (_&Rw&_) &_&_&B2);split;[exact B2|].
intros c k Seg;exact(Yjz s heap r c k Rw Seg). }
assert(Wide:YeM5 stop rows' R(YV qn)).
{ intros b n Seg;destruct(QnB b n Seg)as(B1&B2&B3);pose proof(Segs2 b n Seg)as Hi;split;[exact B1|split;[exact B2|split;[exact B3|split]]].
- intros b' n' Rb;destruct(Below b' n' Rb);right;lia.
- intros rec r[H|(-> & ->)].
+destruct(OldRow rec r H)as(O4&O5);split;[intros c k Sr;pose proof(O5 c k Sr);right;lia|right;lia].
+split;[intros c k Sr;pose proof(High1 c k Sr);right;lia|right;lia]. }
set(W':=YzK X Q').
assert(Sub:forall b n,W' b n ->W b n \/YV qn b n).
{ intros b n[Xb|(rec&q& [H|(-> & ->)] &Seg)];[left;left;exact Xb|left;right;exists rec,q;auto|right;exact Seg]. }
assert(InvC':Yd6 W' caller caller stop rows' R out)by exact(Yhsr _ W' caller caller stop rows' R out Sub(YeM6 W(YV qn)s caller stop rows' R out InvC Wide)).
assert(ASc:YTJ caller stop acc(YtK rows' R W')(YAc rows')).
{ apply(YeLl s caller heap stop acc _ _ _ _ AS ltac:(lia)DomC BeC);[|intros v(r&H);exists r;left;exact H|exact MemKeep].
intros b0 n0[Rb|[Wb|(rec&r& [H|(-> & ->)] & [Seg|(-> & ->)])]].
- left;left;exact Rb.
- destruct(Sub b0 n0 Wb)as[Wo|Seg];[left;right;left;exact Wo|right;pose proof(Segs2 b0 n0 Seg);lia].
- left;right;right;exists rec,r;split;[exact H|left;exact Seg].
- left;right;right;exists rec,r;split;[exact H|right;split;reflexivity].
- right;pose proof(Segs b0 n0 Seg)as Hs;lia.
- right;lia. }
assert(RtC:read_tables caller stop rows' X Q').
{ split.
- intros rec q[H|(-> & ->)];[|exact St2].
apply(Yhsu s caller heap stop q(Ready rec q H)ltac:(lia)DomC BeC).
intros c k a Seg Ca;apply MemKeep;pose proof(Lows rec q H c k Seg);unfold YD in Ca;lia.
- intros rec q[H|(-> & ->)].
+destruct(Named rec q H)as(Cn&r&Hr);split;[|exists r;left;exact Hr].
rewrite<-Cn;apply MemKeep;destruct(OldRow rec r Hr)as(O4&_);rewrite Yq by(pose proof(w2n_lt heap);lia);lia.
+split;[exact Cell2|exists rn;right;split;reflexivity].
- intros rec r[H|(-> & ->)];[destruct(Total rec r H)as(q&Hq);exists q;left;exact Hq|exists qn;right;split;reflexivity].
- intros rec q rec' q'[H|(-> & ->)][H'|(-> & ->)].
+exact(Pairs rec q rec' q' H H').
+right;intros b n c k Sb Sc;pose proof(Segs2 b n Sb);pose proof(Lows rec q H c k Sc);right;lia.
+right;intros b n c k Sb Sc;pose proof(Segs2 c k Sc);pose proof(Lows rec' q' H' b n Sb);left;lia.
+left;split;reflexivity.
- intros rec q[H|(-> & ->)];[exact(Outer rec q H)|].
intros b n c k Xb Sc;pose proof(Segs2 c k Sc);pose proof(XB b n Xb);left;lia. }
unfold YZ0 in Pub.
destruct(YaG(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Pub)as(mid&CallP&Back).
destruct(call_none _ _ _ _ CallP)as(b2&ls2&rt2&v2&z2&EntryP&BodyP& ->).
pose proof EntryP as(vs2&Args2&Look2&_).
change(extra.OPT_MMAP(eval caller)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ac,Kc,AdC in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 Mc),YeIH in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in*end.
destruct(YeLm en2 z2 stop acc(YtK rows' R W')(YAc rows')key heap v2 ASc(YeLy W' caller caller stop rows' R out InvC')ltac:(intros a0 Qa;destruct(Qk a0 Qa)as(b0&n0&Xb&Ca);exists b0,n0;split;[right;left;left;exact Xb|exact Ca])Fit Hc AlC Bd9 ltac:(lia)Mc eq_refl eq_refl eq_refl ltac:(exists rn;right;split;reflexivity)BodyP)as(stop2&Ht2&At2&Bound2&AS2&Keep2).
destruct(evaluate_invariants _ _ _ _ BodyP)as(Dom2&_&Be2&_).
pose proof(return_var _ _ _ _ Back)as Rv;cbn[set_locals locals]in Rv;rewrite AdC in Rv;injection Rv as<-.
pose proof(Yao(strlit "bal_accounts")Yht Entries(Yh guestFn_htab_set,en2)(proj1 Mc)setter_keeps_accounts _ _ BodyP)as GA.
assert(Fz:Yj(set_locals(locals caller)z2)=Yj z2)by reflexivity.
assert(Fin:Yj u=Yj z2)by(rewrite FrU,(return_state _ _ _ _ Back);reflexivity).
assert(MemU:memory u=memory z2)by exact(f_equal(fun q:state 64 F=>memory q)Fin).
assert(RdyZ:Yqa X z2 stop2 acc rows' R out Q').
{ split;[|split].
- apply(Yhss W' caller).
split;[exact(YeLx W' caller caller z2 stop stop2 rows' R(proj1 InvC')ltac:(lia)Dom2 Be2 Keep2)|].
apply(regions_kept caller z2 stop stop2 R out RegC Ht2 At2 ltac:(lia)).
intros b0 n0 a0 Rb Ca;exact(Keep2 b0 n0 a0(or_introl Rb)Ca).
- split;[rewrite GA;exact Ac|split;[exact Base|exact AS2]].
- refine(reads_kept caller z2 stop stop2 rows' rows' R out X Q' InvC' RtC ltac:(lia)Dom2 Be2 _ _ Keep2);intros rec r H;exists r;exact H. }
assert(C16t:Yl z2 heap 16=Word l1).
{ refine(eq_trans(Keep2 heap 24(heap+n2w 16)%w(or_intror(or_intror(ex_intro _ heap(ex_intro _ rn(conj(or_intror(conj eq_refl eq_refl))(or_intror(conj eq_refl eq_refl)))))))_)C16).
unfold YD;rewrite Yq by(pose proof(w2n_lt tab1);lia);lia. }
assert(C16u:Yl u heap 16=Word l1)by(unfold Yl;rewrite MemU;exact C16t).
exists stop2,rows',Q';split;[lia|split;[exists rn;right;split;reflexivity|split;[|split;[|split]]]].
- refine(YLV X z2 _ stop2 acc rows' R out Q' _ RdyZ).
transitivity(Yj u);[reflexivity|exact Fin].
- intros p r[H|(-> & ->)];[left;exact H|right;exists l1;split;[reflexivity|split;[reflexivity|split;[exact C16u|]]]].
intros c k Seg;pose proof(Segs c k Seg);pose proof(High1 c k Seg);lia.
- intros p r[H|(-> & ->)];[left;exact H|right;exists l1;split;[reflexivity|split;[reflexivity|split;[exact C16u|]]]].
intros c k Seg;pose proof(Segs2 c k Seg);pose proof(HighQ c k Seg);lia.
- intros b n a Xb Ca;change(memory u a=memory s a);rewrite MemU,(Keep2 b n a(or_intror(or_introl(or_introl Xb)))Ca).
apply MemKeep;pose proof(XB b n Xb);unfold YD in Ca;lia.
Qed.
  Theorem Yhsw {F}(X:word 64->N->Prop)(s t:state 64 F)heap acc rows R out Q key ptr:Yqa X s heap acc rows R out Q ->mapped s ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b n,X b n/\YD b n a) ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists heap' rows' Q',w2n heap<=w2n heap' /\YAc rows' ptr/\Yqa X t heap' acc rows' R out Q' /\ (forall p r,rows' p r ->rows p r \/exists l,p=ptr/\ptr=heap/\Yl t ptr 16=Word l/\forall c k,YV r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\ (forall p r,Q' p r ->Q p r \/exists l,p=ptr/\ptr=heap/\Yl t ptr 16=Word l/\forall c k,YV r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\ forall b n a,X b n ->YD b n a ->memory t a=memory s a.
Proof.
intros Rd M K Qk Fit Run;pose proof Rd as(Inv&AI&_).
pose proof AI as(Acc&Base&AS).
rewrite ensure_body_exact in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Ybmu in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")acc)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
pose proof(YeM2 s heap acc rows R(YzK X Q)AS)as Outer.
pose proof(Ysl en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yj s1=Yj s)by(transitivity(Yj z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yj s1));rewrite F1;exact M).
assert(R1:Yqa X s1 heap acc rows R out Q)by exact(YLV X s s1 heap acc rows R out Q F1 Rd).
assert(Mm1:memory s1=memory s)by exact(f_equal(fun q:state 64 F=>memory q)F1).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YnZ).
assert(K1:Ya s1(strlit "addr")key)by(unfold Ya,s1;rewrite Yke by discriminate;exact K).
clearbody s1.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
- injection Tail as Eres Eu;subst u1 res.
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YHP en z1 val Get)as[Missing|(st&v&_&_&Hit)].
{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;discriminate Gd. }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
pose proof(YeM1 _ _ _ _ Gd)as Ev;cbn[eval]in Ev;rewrite Ms,Hit in Ev;cbn in Ev;injection Ev as ->.
rewrite Hit in Get.
pose proof(YJ0 en z1 acc key ptr _ Cen Te Ke Outer Get)as Own.
pose proof(YeIM _ _ _ _ Gd)as Fu.
exists heap,rows,Q;split;[lia|split;[exact Own|split;[|split;[intros p r H;left;exact H|split;[intros p r H;left;exact H|]]]]].
+refine(YLV X s1 _ heap acc rows R out Q _ R1);lazymatch type of Fu with Yj ?w=_=>transitivity(Yj w);[reflexivity|exact Fu]end.
+intros b0 n0 a0 _ _;rewrite<-Mm1;lazymatch type of Fu with Yj ?w=_=>change(memory w a0=memory s1 a0)end.
exact(f_equal(fun q:state 64 F=>memory q a0)Fu).
- unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YHP en z1 val Get)as[Missing|(st&v&_&_&Hit)].
2:{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YeIL _ _ _ Gd)). }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as<-.
destruct(Yhsv X s1 u heap acc rows R out Q key ptr R1 M1 K1 Qk Fit Tail)as(heap' &rows' &Q' &Le&Own&R2&Cr&Cq&Keep).
exists heap',rows',Q';split;[exact Le|split;[exact Own|split;[|split;[exact Cr|split;[exact Cq|]]]]].
+refine(YLV X u _ heap' acc rows' R out Q' _ R2);reflexivity.
+intros b0 n0 a0 Xb Ca;change(memory u a0=memory s a0);rewrite(Keep b0 n0 a0 Xb Ca),Mm1;reflexivity.
Qed.
End QcJJ.
Module QcJK.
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
Import QN QT QU Qaa Qbe Qf0 Qag Qae Qad QaQ Qau QZ7.
Import alignment.
Import Qat QNP Qa9.
Import Qkk QHF.
Import Qks.
Import QN QT QU Qaa Qad QQ Qae Qab QgM Qjy QJ QaQ Qau QcH QZ7.
Import SourceSemantics.
Import extra.
Import Qks Qjy.
Import Qs2 QjR QuP.
Import Q79.
Import QiF Qa7 Qap QgI QdH Q7T Qr7 Q6R Q8B QDu QYL Qhl QaBh QpN QaxD QaT.
Import Qef Qnj Qha QgV Qkb Qox QiP QR8.
Import QqU.
Import Base.
Import QmZ QaX QqU.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qev QES ProtectedGlobal.
Import QbX QtM.
Import QaM QaH QfF Qqb QtK QsF QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Import QcJI.
  Lemma Yhsx {F}(X:word 64->N->Prop)(s:state 64 F)heap r(V:word 64->N->Prop)key:YeHt s heap r V ->(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n heap) ->Yau X r ->w2n heap<=w2n Yy -> (forall a,YcI key 32 a ->exists b n,X b n/\YD b n a) ->YpU(Yo r)heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yde(table_arrays_at r))(Qat.table_stride r)key 32.
Proof.
intros(B32&Row&_&_)XS Rw Limit Q.
pose proof Row as((_&_&Wide& (_&Aks&_&_&End&pos&next&live&slots&Lay&_)) &_).
pose proof Lay as((TR&NR&OR) &KF&KN&_).
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n Yy)with 2952790016 in OR,Limit.
assert(Cell:forall a,YcI key 32 a ->w2n a+8<=w2n heap/\forall c k,YV r c k ->Yxq a c k).
{ intros a Qa;destruct(Q a Qa)as(b&n&Xb&Ca);destruct(XS b n Xb)as(B1&B2&B3);pose proof(fun c k Seg=>Rw b n c k Xb Seg)as Sg.
split;[unfold YD in Ca;lia|intros c k Seg;pose proof(Sg c k Seg)as Ap;unfold YU,YD,Yxq in*;lia]. }
apply aligned_iff in Aks.
assert(Q0:YcI key 32(byte_align(byte_offset key 0)))by(exists 0;split;[lia|reflexivity]).
assert(W0:w2n(byte_align(byte_offset key 0))=w2n key/8*8).
{ unfold byte_align;rewrite w2n_align,YA7 by(pose proof(w2n_lt key);lia);rewrite N.add_0_r;reflexivity. }
destruct(Cell _ Q0)as(K8&_);rewrite W0 in K8.
assert(Kd:w2n key<w2n key/8*8+8)by(pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.mod_lt(w2n key)8 ltac:(lia));lia).
assert(Fit:w2n key+32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Wj:forall j,j<32 ->w2n(byte_align(byte_offset key j))=(w2n key+j)/8*8)by(intros j J;exact(YoW key 32 j Fit J)).
assert(Top:w2n key+32<=w2n heap).
{ assert(Q31:YcI key 32(byte_align(byte_offset key 31)))by(exists 31;split;[lia|reflexivity]).
destruct(Cell _ Q31)as(T8&_);rewrite Wj in T8 by lia.
pose proof(N.div_mod(w2n key+31)8 ltac:(lia));pose proof(N.mod_lt(w2n key+31)8 ltac:(lia));lia. }
split;[intros a Qa;destruct(Cell a Qa)as(A8&Out);split;[exact A8|exact(Out _ 88(or_introl(conj eq_refl eq_refl)))]|split;[exact Top|split]].
- set(len:=(Yde(table_arrays_at r)+1)*Qat.table_stride r)in*.
set(ks:=array_keys(table_arrays_at r))in*.
change(w2n ks mod 2^3=0)in Aks;change(2^3)with 8 in Aks.
assert(Lm:len mod 8=0).
{ unfold len,Qat.table_stride;rewrite N.mul_comm,<-N.mul_assoc,N.mul_comm,N.Div0.mod_mul;reflexivity. }
assert(Lp:0<len)by(unfold len;unfold Qat.table_stride in*;nia).
destruct(classical_dec(w2n key+32<=w2n ks \/w2n ks+len<=w2n key))as[Ok|Bad];[exact Ok|exfalso].
destruct(N.le_gt_cases(w2n ks)(w2n key))as[Lo|Hi].
+destruct(Cell _ Q0)as(_&Out);pose proof(Out ks len(or_intror(or_introl(conj eq_refl eq_refl))))as O;unfold Yxq in O.
rewrite W0 in O.
pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.mod_lt(w2n key)8 ltac:(lia)).
pose proof(N.div_mod(w2n ks)8 ltac:(lia));pose proof(N.div_mod len 8 ltac:(lia)).
assert(D1:w2n ks/8<=w2n key/8)by(apply N.Div0.div_le_mono;lia).
assert(D3:(w2n ks+len)/8=w2n ks/8+len/8).
{ replace(w2n ks+len)with((w2n ks/8+len/8)*8)by lia;rewrite N.div_mul by lia;reflexivity. }
lia.
+set(j:=w2n ks-w2n key).
assert(J:j<32)by(unfold j;lia).
assert(Wq:YcI key 32(byte_align(byte_offset key j)))by(exists j;split;[exact J|reflexivity]).
destruct(Cell _ Wq)as(_&Out);pose proof(Out ks len(or_intror(or_introl(conj eq_refl eq_refl))))as O;unfold Yxq in O.
rewrite Wj in O by exact J;unfold j in O.
replace(w2n key+(w2n ks-w2n key))with(w2n ks)in O by lia.
pose proof(N.div_mod(w2n ks)8 ltac:(lia));lia.
- intros a Qa;destruct(Cell a Qa)as(_&Out).
split;[exact(Out _ 88(or_introl(conj eq_refl eq_refl)))|split;[exact(Out _ _(or_intror(or_introl(conj eq_refl eq_refl))))|split;[exact(Out _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))|exact(Out _ _(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))]]].
Qed.
  Theorem Yhsy {F}(X:word 64->N->Prop)(s t:state 64 F)hp acc rows R out Q rec q slot ret:Yqa X s hp acc rows R out Q ->Q rec q ->mapped s ->Ya s(strlit "t")(Yo q) ->Ya s(strlit "key")slot ->FLOOKUP(locals s)(strlit "value")=Some(ValWord(n2w 1)) -> (forall a,YcI slot 32 a ->exists b n,X b n/\YD b n a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop Q',w2n hp<=w2n stop/\Yqa X t stop acc rows R out Q' /\ (forall p r,Q' p r ->forall c k,YV r c k ->(exists old,Q p old/\YV old c k) \/w2n hp<=w2n c) /\ (forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV q c k ->YU b len c k) ->YD b len x ->memory t x=memory s x) /\ forall b n a,X b n ->YD b n a ->memory t a=memory s a.
Proof.
intros(Inv&AI&Rt)Hq M T K V QS Run.
pose proof Rt as[Ready Named Total Pairs Outer].
pose proof Inv as(G&Reg);pose proof G as(Gr&XS&_);pose proof Reg as(Below&_&_&_&_&Hp&Al&Limit).
pose proof(Ready rec q Hq)as St;pose proof St as(B32&Row&ApV&Owned).
assert(XB:forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp)by(intros b n Xb;destruct(XS b n(or_introl Xb))as(B1&B2&B3&_);auto).
pose proof(Yhsx X s hp q YSb slot St XB(Outer rec q Hq)Limit QS)as Rel.
rewrite<-B32 in Rel,Owned.
destruct(YeIp s t hp q slot(n2w 1)ret(fun l=>YSb l 24)Row Hp Al Limit Rel M T K V(conj eq_refl eq_refl)Owned Run)as(Rows' &Out').
pose proof(Ylk s t hp q slot(n2w 1)ret(proj1 Row)Hp Limit M T K V Run)as Frame0.
assert(Frame:forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV q c k ->YU b len c k) ->YD b len x ->memory t x=memory s x).
{ intros b len x B1 B2 B3 Ap Cx;refine(Frame0 b len x B1 B2 B3 _ Cx).
refine(proj1(YfV(fun b0 n0=>b0=b/\n0=len)q)_ b len(conj eq_refl eq_refl)).
intros b0 n0 c k(-> & ->)Seg;exact(Ap c k Seg). }
destruct(YIQ(w2n hp)s t _ M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Limit)))Run Logic.I)as(stop&H&Grows&Fits).
destruct(Y2t s t _ M(ex_intro _ hp(conj Hp Al))Run Logic.I)as(h&P&Ah).
rewrite H in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(New:exists r1,Yo r1=Yo q/\YeHt t stop r1 YSb/\ forall c k,YV r1 c k ->YV q c k \/w2n hp<=w2n c).
{ destruct Rows' as[Same|(nodes&order&stop' &H' &_&Grown)].
- exists q;split;[reflexivity|split;[|intros c k S;left;exact S]].
split;[exact B32|split;[exact(Ysp t hp stop q Same Grows)|split;[exact ApV|rewrite<-B32;exact Out']]].
- unfold Yn in H';rewrite H in H';injection H' as<-.
set(r1:=QuP.relocated_row q hp nodes order)in*.
pose proof Grown as((_&_&_& (_&_&_&_&_&pos' &nx&lv&sl&Lay' &_)) &_).
unfold r1,QuP.relocated_row in Lay';cbn[table_arrays_at array_keys array_nodes array_order Yo]in Lay'.
pose proof Lay' as((_&NR&_) &_&KN&_).
assert(Segs:forall c k,YV r1 c k ->YV q c k \/w2n hp<=w2n c).
{ intros c k Seg;unfold YV,YIi,Yr5,r1,QuP.relocated_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order Yo]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;split;reflexivity|right;lia|right;lia|right;lia]. }
exists r1;split;[reflexivity|split;[|exact Segs]].
split;[exact B32|split;[exact Grown|split;[|rewrite<-B32;exact Out']]].
intros b n c k(-> & ->)Seg;left;change(w2n(n2w 1:word 64))with 1.
destruct(YCN t stop r1 c k Grown Seg)as(C1&_);lia. }
clear Rows' Out';destruct New as(r1&Addr&St1&Segs).
assert(SegB:forall c k,YV r1 c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n stop)by(intros c k Seg;exact(YCN t stop r1 c k(proj1(proj2 St1))Seg)).
assert(QX:forall c k,YV q c k ->YzK X Q c k)by(intros c k Seg;right;exists rec,q;auto).
set(Q0:=fun rec' q'=>rec'<>rec/\Q rec' q').
set(Q':=Y2f Q rec r1).
set(W0:=YzK X Q0).
assert(ApQ0:forall b n c k,W0 b n ->YV q c k ->YU b n c k).
{ intros b n c k[Xb|(rec' &q' & (Ne&Hq') &Seg')]Seg;[exact(Outer rec q Hq b n c k Xb Seg)|].
destruct(Pairs rec' q' rec q Hq' Hq)as[(E&_)|Ap];[contradiction|].
pose proof(Ap c k b n Seg Seg')as A;unfold YU in*;lia. }
assert(Sub0:forall b n,W0 b n ->YzK X Q b n)by(intros b n[Xb|(rec' &q' & (_&Hq') &Seg)];[left;exact Xb|right;exists rec',q';auto]).
pose proof(Yhsr _ W0 s s hp rows R out Sub0 Inv)as Inv0.
assert(Keep:forall b n a,YtK rows R W0 b n ->YD b n a ->memory t a=memory s a).
{ intros b n a Pb Ca;destruct(YeLy W0 s s hp rows R out Inv0 b n Pb)as(B1&B2&B3).
apply(Frame b n a B1 B2 B3);[|exact Ca].
intros c k Seg;destruct(XS c k(QX c k Seg))as(_&_&_&ApR&ApRows).
destruct Pb as[Rb|[Wb|(rec' &r' &Hr& [Seg'|(-> & ->)])]].
- pose proof(ApR b n Rb)as A;unfold YU in*;lia.
- exact(ApQ0 b n c k Wb Seg).
- pose proof(proj1(ApRows rec' r' Hr)b n Seg')as A;unfold YU in*;lia.
- pose proof(proj2(ApRows rec' r' Hr))as A;unfold YU in*;lia. }
assert(InvT:Yd6 W0 t t stop rows R out).
{ apply(Yhss W0 s);split;[exact(YeLx W0 s s t hp stop rows R(proj1 Inv0)Grows Dom Be Keep)|].
apply(regions_kept s t hp stop R out Reg H Ah ltac:(lia)).
intros b n a Rb Ca;exact(Keep b n a(or_introl Rb)Ca). }
assert(Wide:YeM5 stop rows R(YV r1)).
{ intros b n Seg;destruct(SegB b n Seg)as(B1&B2&B3);split;[exact B1|split;[exact B2|split;[exact B3|]]].
destruct(Segs b n Seg)as[Old|High].
- destruct(XS b n(QX b n Old))as(_&_&_&ApR&ApRows);split;[exact ApR|exact ApRows].
- split;[intros b' n' Rb;destruct(Below b' n' Rb)as(_&_&B4);right;lia|].
intros rec' r' Hr;split;[intros c k Sr|].
+destruct(YeLy W0 s s hp rows R out Inv0 c k ltac:(right;right;exists rec',r';split;[exact Hr|left;exact Sr]))as(_&_&B4);right;lia.
+destruct(YeLy W0 s s hp rows R out Inv0 rec' 24 ltac:(right;right;exists rec',r';split;[exact Hr|right;split;reflexivity]))as(_&_&B4);right;lia. }
assert(Sub1:forall b n,YzK X Q' b n ->W0 b n \/YV r1 b n).
{ intros b n[Xb|(rec' &q' & [(Ne&Hq')|(-> & ->)] &Seg)];[left;left;exact Xb|left;right;exists rec',q';split;[split;assumption|exact Seg]|right;exact Seg]. }
exists stop,Q';split;[exact Grows|split;[split;[|split]|split;[|split;[exact Frame|]]]].
- exact(Yhsr _ _ t t stop rows R out Sub1(YeM6 W0(YV r1)t t stop rows R out InvT Wide)).
- destruct AI as(Acc&Base&AS);destruct(YGp _ _ _ _ _ AS)as(ks&ns&ord&half&AT).
pose proof(YeM4 s hp acc _ _ ks ns ord half Base AT)as Fit.
destruct accounts_key_preserved as(Entries&Good).
pose proof(Yao(strlit "bal_accounts")Yht Entries(Yh guestFn_htab_set,s)(proj1 M)setter_keeps_accounts _ _ Run)as GA.
split;[rewrite GA;exact Acc|split;[exact Base|]].
apply(Y4Q t stop acc _ _ ks ns ord half).
apply(Y9j s t hp stop acc _ _ _ _ ks ns ord half AT Grows Dom Be);[| |intros v Hv;exact Hv].
+intros c k a Seg Ca;destruct(Fit c k Seg)as(C1&C2&C3&Ap).
apply(Frame c k a C1 C2 C3);[|exact Ca].
intros c' k' Seg';exact(Ap c' k'(or_intror(or_introl(QX c' k' Seg')))).
+apply YeM9;intros b n O c k Seg;destruct(Fit c k Seg)as(C1&C2&C3&Ap).
destruct O as[Rb|[Wb|Rw]];[exact(Ap b n(or_introl Rb))| |exact(Ap b n(or_intror(or_intror Rw)))].
destruct(Sub1 b n Wb)as[Wo|S1];[exact(Ap b n(or_intror(or_introl(Sub0 b n Wo))))|].
destruct(Segs b n S1)as[Old|High];[exact(Ap b n(or_intror(or_introl(QX b n Old))))|left;lia].
- assert(Cells:forall rec' r',rows rec' r' ->memory t(rec'+n2w 8)%w=memory s(rec'+n2w 8)%w).
{ intros rec' r' Hr;apply(Keep rec' 24);[right;right;exists rec',r';split;[exact Hr|right;split;reflexivity]|].
destruct(YeLy W0 s s hp rows R out Inv0 rec' 24 ltac:(right;right;exists rec',r';split;[exact Hr|right;split;reflexivity]))as(_&_&B4).
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Low:forall rec' q',Q rec' q' ->forall c k,YV q' c k ->w2n c+k<=w2n hp)by(intros rec' q' Hq' c k Seg;exact(Yjz s hp q' c k(proj1(proj2(Ready rec' q' Hq')))Seg)).
split.
+intros rec' q'[(Ne&Hq')|(-> & ->)];[|exact St1].
apply(Yhsu s t hp stop q'(Ready rec' q' Hq')Grows Dom Be).
intros c k a Seg Ca;apply(Keep c k a);[right;left;right;exists rec',q';split;[split;assumption|exact Seg]|exact Ca].
+intros rec' q'[(Ne&Hq')|(-> & ->)].
*destruct(Named rec' q' Hq')as(Cn&r' &Hr);split;[rewrite(Cells rec' r' Hr);exact Cn|exists r';exact Hr].
*destruct(Named rec q Hq)as(Cn&r' &Hr);split;[rewrite(Cells rec r' Hr),Addr;exact Cn|exists r';exact Hr].
+intros rec' r' Hr;destruct(classical_dec(rec'=rec))as[->|Ne];[exists r1;right;split;reflexivity|].
destruct(Total rec' r' Hr)as(q' &Hq');exists q';left;split;assumption.
+assert(One:forall rec' q',rec'<>rec ->Q rec' q' ->forall b n c k,YV q' b n ->YV r1 c k ->YU b n c k).
{ intros rec' q' Ne Hq' b n c k Sb Sc;destruct(Segs c k Sc)as[Old|High].
- exact(ApQ0 b n c k(or_intror(ex_intro _ rec'(ex_intro _ q'(conj(conj Ne Hq')Sb))))Old).
- pose proof(Low rec' q' Hq' b n Sb);left;lia. }
intros a1 q1 a2 q2[(N1&H1)|(-> & ->)][(N2&H2)|(-> & ->)].
*exact(Pairs a1 q1 a2 q2 H1 H2).
*right;intros b n c k Sb Sc;pose proof(One a1 q1 N1 H1 c k b n Sc Sb)as A;unfold YU in*;lia.
*right;intros b n c k Sb Sc;exact(One a2 q2 N2 H2 b n c k Sb Sc).
*left;split;reflexivity.
+intros rec' q'[(Ne&Hq')|(-> & ->)];[exact(Outer rec' q' Hq')|].
intros b n c k Xb Sc;destruct(Segs c k Sc)as[Old|High];[exact(Outer rec q Hq b n c k Xb Old)|].
destruct(XB b n Xb)as(_&_&B4);left;lia.
- intros p r[(Ne&H1)|(-> & ->)]c k Seg;[left;exists r;split;assumption|].
destruct(Segs c k Seg)as[Old|High];[left;exists q;split;assumption|right;exact High].
- intros b n a Xb Ca;exact(Keep b n a(or_intror(or_introl(or_introl Xb)))Ca).
Qed.
End QcJK.
Module QcJL.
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
Import QN QT QU QaB Qvb Qbe Qf0 QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QU QQ Qab Qax QaB QgM Qjy QJ QaQ Qau QcH Qvb QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qjy QaB Qvb.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QcZ QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Import QcJI QcJJ QcJK.
  Lemma Yhsz {F}(y y':state 64 F)f args:evaluate(panLang.Call(Some(None,None))f args,y)=(None,y') ->exists vs pc ls sh v u,extra.OPT_MMAP(eval y)args=Some vs/\lookup_code(code y)f vs=Some(pc,(ls,sh)) /\clock y<>0/\ evaluate(pc,set_locals ls(dec_clock y))=(Some(panSem.Return v),u) /\shape_of v=sh/\y'=set_locals(locals y)u.
Proof.
intro E;pose proof E as E0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock y=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]u]eqn:Bd;[|discriminate E].
destruct r as[| | | |v|tag exn|evt];try discriminate E;try(repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E).
destruct(negb _)eqn:Sh in E;[discriminate E|];injection E as<-.
apply Bool.negb_false_iff,bool_decide_spec in Sh.
exists vs,pc,ls,sh,v,u;repeat split;first[assumption|reflexivity].
Qed.
Example read_body_shape:Yh guestFn_add_storage_read=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")] (Seq(Call(Some(None,None))(strlit "htab_set")[panLang.Load One(Op asm.Add[Var Local(strlit "ad");Const(n2w 8)]);Var Local(strlit "slot");Const(n2w 1)]) (panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Example touch_body_shape:Yh guestFn_add_touched_account=Seq(Call(Some(None,None))(strlit "bal_ensure_account")[Var Local(strlit "addr")])(panLang.Return(Const(n2w 0))).
Proof. reflexivity. Qed.
  Theorem Yht0 {F}(X:word 64->N->Prop)(s z:state 64 F)hp acc rows R out Q key slot ret:Yqa X s hp acc rows R out Q ->mapped s ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot -> (forall a,YcI key 20 a ->exists b n,X b n/\YD b n a) ->w2n key+20<=dimword 64 -> (forall a,YcI slot 32 a ->exists b n,X b n/\YD b n a) ->evaluate(Yh guestFn_add_storage_read,s)=(Some(panSem.Return ret),z) ->exists hp' rows' Q',w2n hp<=w2n hp' /\Yqa X z hp' acc rows' R out Q' /\ forall b n a,X b n ->YD b n a ->memory z a=memory s a.
Proof.
intros Rd M K SL QK FitK QS Run;rewrite read_body_shape in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Call1&Tail& ->).
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct val as[[w]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ren:Yqa X en hp acc rows R out Q)by exact(YLV X s en hp acc rows R out Q eq_refl Rd).
destruct(Yhsw X en z1 hp acc rows R out Q key w Ren M eq_refl QK FitK Call1)as(hp1&rows1&Q1&Le1& (r&Hr) &R1&_&_&Keep1).
lazymatch type of Tail with evaluate(_,?x)=_=>set(s2:=x)in*end.
assert(R2:Yqa X s2 hp1 acc rows1 R out Q1)by exact(YLV X z1 s2 hp1 acc rows1 R out Q1 eq_refl R1).
assert(Ad2:FLOOKUP(locals s2)(strlit "ad")=Some(ValWord w))by(unfold s2;apply YnZ).
assert(Sl2:FLOOKUP(locals s2)(strlit "slot")=Some(ValWord slot))by(unfold s2;rewrite Yke by discriminate;exact SL).
assert(M2:mapped s2)by exact(YI _ _ _ _ Call1 M).
assert(K2:forall b n a,X b n ->YD b n a ->memory s2 a=memory s a)by exact Keep1.
clearbody s2.
destruct(YaG(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Tail)as(mid&CallP&Back).
destruct(call_none _ _ _ _ CallP)as(b2&ls2&rt2&v2&z2&EntryP&BodyP& ->).
pose proof EntryP as(vs2&Args2&Look2&_).
destruct(read_total _ _ _ _ _(proj2(proj2 R2))w r Hr)as(q&Hq).
destruct(read_named _ _ _ _ _(proj2(proj2 R2))w q Hq)as(Cell&_).
cbn[eval extra.OPT_MMAP]in Args2;rewrite Ad2,Sl2 in Args2;cbn in Args2.
rewrite !(proj1 WORD_ADD_0)in Args2.
destruct(classical_dec _)in Args2;[|discriminate Args2].
rewrite Cell in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 M2),YeIH in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in*end.
assert(Ren2:Yqa X en2 hp1 acc rows1 R out Q1)by exact(YLV X s2 en2 hp1 acc rows1 R out Q1 eq_refl R2).
destruct(Yhsy X en2 z2 hp1 acc rows1 R out Q1 w q slot v2 Ren2 Hq M2 eq_refl eq_refl eq_refl QS BodyP)as(hp2&Q2&Le2&R3&_&_&Keep2).
pose proof(return_state _ _ _ _ Back)as Eu.
exists hp2,rows1,Q2;split;[lia|split].
- refine(YLV X z2 _ hp2 acc rows1 R out Q2 _ R3).
transitivity(Yj u);[reflexivity|rewrite Eu;reflexivity].
- intros b0 n0 a0 Xb Ca;transitivity(memory u a0);[reflexivity|rewrite Eu].
exact(eq_trans(Keep2 b0 n0 a0 Xb Ca)(K2 b0 n0 a0 Xb Ca)).
Qed.
  End QcJL.
Module QcJM.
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
Import QN QT QU QaB Qvb Qbe Qf0 QZ Qag Qae QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import QG.
Import Qks.
Import QN QT QU QZ QQ Qae Qab QaB QgM Qjy QJ QaQ Qau QcH Qvb QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qks Qjy QaB Qvb.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV QY Qkb QiP.
Import Base.
Import QmZ Qfv QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qac QES ProtectedGlobal.
Import QcZ QbX QtM.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcJL QcJK QcJJ QcJI Ql7 QiL QdO QG Qfv Qat QCf QeB Qb7B Qb7A Qb7K QAW QE0 Qld QQ.
Import QrT.
Definition none(b:word 64)(n:N):=False.
  Definition YA3 {F}(X Y:word 64->N->Prop)(s:state 64 F)hp acc rows R(Q:word 64->table_instance->Prop)parts records zones:=YcW s hp acc parts records zones/\YlM rows R records zones/\YlM Q none records zones/\ (forall b n,Y b n ->Yyy parts b n) /\forall b n c k,X b n ->YNG records zones c k ->YU b n c k.
Lemma Yht1 {F}X Y(s t:state 64 F)hp acc rows R Q parts records zones:Yj t=Yj s ->YA3 X Y s hp acc rows R Q parts records zones ->YA3 X Y t hp acc rows R Q parts records zones.
Proof. intros E(C&Rest);exact(conj(YuX s t hp acc parts records zones E C)Rest). Qed.
Lemma Yht2 {F}(s u:state 64 F)hp h rows nextrows R tab parts records zones more rs zs ptr: (forall c k,(R c k \/exists p r,rows p r/\YV r c k) ->w2n c+k<=w2n hp) ->YcW s hp tab parts records zones ->YcW u h tab more rs zs ->YpJ hp parts records zones more rs zs ->YexZ u ptr records zones rs zs -> (forall p r,nextrows p r ->rows p r \/exists l,p=ptr/\ptr=hp/\Yl u ptr 16=Word l/\ forall c k,YV r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) ->YlM rows R records zones ->YlM nextrows R rs zs.
Proof.
intros Below Cat Dir(_&GrowRecords&GrowZones)(Created&NewZones)Registry Apart c k Source.
destruct Cat as(_&_&_&Bounds&_& [Lists Recs Covers RA LA Limit]).
assert(Carry:(R c k \/exists p r,rows p r/\YV r c k) -> (forall ad,rs ad ->YU ad 40 c k) /\forall b len,YNG rs zs b len ->YU b len c k).
{ intros Member;pose proof(Below c k Member)as End;destruct(Apart c k Member)as(OldRec&OldZone);split.
- intros p Known;destruct(GrowRecords p Known);[apply OldRec;assumption|right;lia].
- intros b len Known;destruct(GrowZones b len Known);[apply OldZone;assumption|right;lia]. }
destruct Source as[L|(p&r&Member&Seg)];[apply Carry;left;exact L|].
destruct(Registry p r Member)as[Was|(l& -> & -> &Field&Ext)];[apply Carry;right;exists p,r;auto|].
destruct(Ext c k Seg)as(Low&High);split.
- intros ad Known;destruct(Created ad Known)as[Old| ->];[|left;exact Low].
destruct(Recs ad Old)as(b&n&O&Start&End);specialize(Bounds b n O);left;lia.
- intros b len Known;destruct(NewZones b len Known)as[(p&j&Old&Z)|(l' &Seen&Start)].
+specialize(Limit p j b len Old Z);left;lia.
+rewrite Field in Seen;injection Seen as<-;right;lia.
Qed.
Theorem Yht3 {F}(X Y:word 64->N->Prop)(start s t:state 64 F)heap acc rows R out Q parts records zones key ptr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->Yqa X s heap acc rows R out Q ->YA3 X Y s heap acc rows R Q parts records zones ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b n,(X b n/\Y b n) /\YD b n a) ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists heap' rows' Q' parts' records' zones',w2n heap<=w2n heap' /\YAc rows' ptr/\Yqa X t heap' acc rows' R out Q' /\ YA3 X Y t heap' acc rows' R Q' parts' records' zones' /\forall b n a,X b n ->YD b n a ->memory t a=memory s a.
Proof.
intros M0 Base Root Rd(Cat&PR&PQ&Ys&XZ)K QK Fit Run.
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(Yhsw X s t heap acc rows R out Q key ptr Rd M K ltac:(intros a A;destruct(QK a A)as(b&n& (Xb&_) &C);exists b,n;exact(conj Xb C))Fit Run)as(heap' &rows' &Q' &Le&Val&Rd' &Cr&Cq&Keep).
pose proof Rd as(Inv&_&Rt);pose proof(proj2 Inv)as(Below&_&_&_&_&H&Al&Limit).
destruct(Yexb start s t heap acc parts records zones key ptr M0 Base Root Cat Al Limit K ltac:(intros a A;destruct(QK a A)as(b&n& (_&Yb) &C);destruct(Ys b n Yb)as(c&k&P&Lo&Hi);exists c,k;split;[exact P|unfold YD in*;lia])Fit Run)as(stop&more&rs&zs&_&_&_&Ext&_&Growth&Private&Final).
pose proof(proj1 Final)as Ptr;pose proof(proj2(proj1 Rd'))as(_&_&_&_&_&Ph&_);unfold Yn in Ptr,Ph;rewrite Ptr in Ph;injection Ph as<-.
exists stop,rows',Q',more,rs,zs;split;[exact Le|split;[exact Val|split;[exact Rd'|split;[|exact Keep]]]].
split;[exact Final|split;[|split;[|split]]].
- refine(Yht2 s t heap stop rows rows' R acc parts records zones more rs zs ptr _ Cat Final Growth Private Cr PR).
intros c k[Rc|(p&r&Hr&Seg)];[exact(proj2(proj2(Below c k Rc)))|].
destruct(proj1(proj1(proj1 Inv))p r Hr)as(_&_& (_&Ready&_) &_);exact(Yjz s heap r c k Ready Seg).
- refine(Yht2 s t heap stop Q Q' none acc parts records zones more rs zs ptr _ Cat Final Growth Private Cq PQ).
intros c k[Bad|(p&q&Hq&Seg)];[contradiction|].
exact(Yjz s heap q c k(proj1(proj2(read_ready _ _ _ _ _ Rt p q Hq)))Seg).
- intros b n Yb;destruct(Ys b n Yb)as(c&k&P&Cov);exists c,k;exact(conj(Ext c k P)Cov).
- intros b n c k Xb Z;destruct(proj2(proj2 Growth)c k Z)as[Old|High];[exact(XZ b n c k Xb Old)|].
destruct(YeLy(YzK X Q)s s heap rows R out Inv b n(or_intror(or_introl(or_introl Xb))))as(_&_&B3);left;lia.
Qed.
  Lemma Yht4 {F}(s:state 64 F)hp tab rows R W parts records zones(Q:word 64->table_instance->Prop)p q:YgV s hp tab rows R W ->(forall c k,YV q c k ->W c k) ->YcW s hp tab parts records zones ->YlM Q none records zones ->Q p q ->forall b len,YeW s hp tab parts records zones b len ->forall c k,YV q c k ->YU b len c k.
Proof.
intros(_&_&AS)Sub Cat Apart Hq b len Piece c k Seg.
destruct(Apart c k(or_intror(ex_intro _ p(ex_intro _ q(conj Hq Seg)))))as(Recs&Zones).
destruct Piece as[Table|[(Rb& ->)|(ad&kind&Ra&Slot& ->)]].
- refine(YLT s hp tab(YtK rows R W)(YAc rows)parts b len c k AS Table _).
right;left;exact(Sub c k Seg).
- exact(Recs b Rb).
- destruct(YeA0 s hp parts records zones ad kind b(proj2(proj2(proj2(proj2(proj2 Cat)))))Ra Slot)as(v&n&Z&Start&End).
pose proof(Zones v n(ex_intro _ ad(ex_intro _ kind(conj Ra Z))))as A;unfold YU in*;lia.
Qed.
Theorem Yht5 {F}(X Y:word 64->N->Prop)(s t:state 64 F)hp acc rows R out Q parts records zones p q slot ret:Yqa X s hp acc rows R out Q ->YA3 X Y s hp acc rows R Q parts records zones ->Q p q ->mapped s ->Ya s(strlit "t")(Yo q) ->Ya s(strlit "key")slot ->FLOOKUP(locals s)(strlit "value")=Some(ValWord(n2w 1)) -> (forall a,YcI slot 32 a ->exists b n,X b n/\YD b n a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop Q',w2n hp<=w2n stop/\Yqa X t stop acc rows R out Q' /\YA3 X Y t stop acc rows R Q' parts records zones/\ forall b n a,X b n ->YD b n a ->memory t a=memory s a.
Proof.
intros Rd(Cat&PR&PQ&Ys&XZ)Hq M T K V QS Run.
destruct(Yhsy X s t hp acc rows R out Q p q slot ret Rd Hq M T K V QS Run)as(stop&Q' &Le&Rd' &Class&Frame&Keep).
exists stop,Q';split;[exact Le|split;[exact Rd'|split;[|exact Keep]]].
pose proof(proj2(proj1 Rd'))as(_&_&_&_&_&Ph&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
split;[|split;[exact PR|split;[|split;[exact Ys|exact XZ]]]].
- refine(YqC s t hp stop acc parts parts records zones Cat M D Be Ph Le(or_introl eq_refl)_ _).
+exact(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run).
+intros b len Piece a Ca;destruct(Yon s hp acc parts records zones Cat b len Piece)as(B1&B2&B3).
refine(Frame b len a B1 B2 B3 _ Ca).
refine(Yht4 s hp acc rows R(YzK X Q)parts records zones Q p q(proj1(proj2 Rd))_ Cat PQ Hq b len Piece).
intros c k Seg;right;exists p,q;exact(conj Hq Seg).
- refine(Yexs s hp acc parts records zones Q Q' none none Cat PQ(fun c k Bad=>False_ind _ Bad)Class).
Qed.
Theorem Yht6 {F}(X Y:word 64->N->Prop)(start s z:state 64 F)hp acc rows R out Q parts records zones key slot ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_add_storage_read)s ->Yqa X s hp acc rows R out Q ->YA3 X Y s hp acc rows R Q parts records zones ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot -> (forall a,YcI key 20 a ->exists b n,(X b n/\Y b n) /\YD b n a) ->w2n key+20<=dimword 64 -> (forall a,YcI slot 32 a ->exists b n,X b n/\YD b n a) ->evaluate(Yh guestFn_add_storage_read,s)=(Some(panSem.Return ret),z) ->exists hp' rows' Q' parts' records' zones',w2n hp<=w2n hp' /\Yqa X z hp' acc rows' R out Q' /\ YA3 X Y z hp' acc rows' R Q' parts' records' zones' /\forall b n a,X b n ->YD b n a ->memory z a=memory s a.
Proof.
intros M0 Base Root Rd Wc K SL QK FitK QS Run;pose proof(path_mapped _ _ _ _ M0 Root)as M;pose proof(reached_root(Yh guestFn_add_storage_read)s)as At.
rewrite read_body_shape in Run;rewrite read_body_shape in At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Visit&Call1&_&Tail&Exit&_).
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct val as[[w]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ren:Yqa X en hp acc rows R out Q)by exact(YLV X s en hp acc rows R out Q eq_refl Rd).
assert(Wen:YA3 X Y en hp acc rows R Q parts records zones)by exact(Yht1 X Y s en hp acc rows R Q parts records zones eq_refl Wc).
destruct(Yht3 X Y start en z1 hp acc rows R out Q parts records zones key w M0 Base(reached_trans _ _ _ _ _ _ Root Visit)Ren Wen eq_refl QK FitK Call1)as(hp1&rows1&Q1&parts1&records1&zones1&Le1& (r&Hr) &R1&W1&Keep1).
lazymatch type of Tail with evaluate(_,?x)=_=>set(s2:=x)in*end.
assert(R2:Yqa X s2 hp1 acc rows1 R out Q1)by exact(YLV X z1 s2 hp1 acc rows1 R out Q1 eq_refl R1).
assert(W2:YA3 X Y s2 hp1 acc rows1 R Q1 parts1 records1 zones1)by exact(Yht1 X Y z1 s2 hp1 acc rows1 R Q1 parts1 records1 zones1 eq_refl W1).
assert(Ad2:FLOOKUP(locals s2)(strlit "ad")=Some(ValWord w))by(unfold s2;apply YnZ).
assert(Sl2:FLOOKUP(locals s2)(strlit "slot")=Some(ValWord slot))by(unfold s2;rewrite Yke by discriminate;exact SL).
assert(M2:mapped s2)by exact(YI _ _ _ _ Call1 M).
assert(K2:forall b n a,X b n ->YD b n a ->memory s2 a=memory s a)by exact Keep1.
clearbody s2.
destruct(YaG(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Tail)as(mid&CallP&Back).
destruct(call_none _ _ _ _ CallP)as(b2&ls2&rt2&v2&z2&EntryP&BodyP& ->).
pose proof EntryP as(vs2&Args2&Look2&_).
destruct(read_total _ _ _ _ _(proj2(proj2 R2))w r Hr)as(q&Hq).
destruct(read_named _ _ _ _ _(proj2(proj2 R2))w q Hq)as(Cell&_).
cbn[eval extra.OPT_MMAP]in Args2;rewrite Ad2,Sl2 in Args2;cbn in Args2.
rewrite !(proj1 WORD_ADD_0)in Args2.
destruct(classical_dec _)in Args2;[|discriminate Args2].
rewrite Cell in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 M2),YeIH in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in*end.
assert(Ren2:Yqa X en2 hp1 acc rows1 R out Q1)by exact(YLV X s2 en2 hp1 acc rows1 R out Q1 eq_refl R2).
assert(Wen2:YA3 X Y en2 hp1 acc rows1 R Q1 parts1 records1 zones1)by exact(Yht1 X Y s2 en2 hp1 acc rows1 R Q1 parts1 records1 zones1 eq_refl W2).
destruct(Yht5 X Y en2 z2 hp1 acc rows1 R out Q1 parts1 records1 zones1 w q slot v2 Ren2 Wen2 Hq M2 eq_refl eq_refl eq_refl QS BodyP)as(hp2&Q2&Le2&R3&W3&Keep2).
pose proof(return_state _ _ _ _ Back)as Eu.
assert(Fz:Yj z=Yj z2)by(rewrite Exit,Eu;reflexivity).
exists hp2,rows1,Q2,parts1,records1,zones1;split;[lia|split;[exact(YLV X z2 z hp2 acc rows1 R out Q2 Fz R3)|split;[exact(Yht1 X Y z2 z hp2 acc rows1 R Q2 parts1 records1 zones1 Fz W3)|]]].
intros b0 n0 a0 Xb Ca;refine(eq_trans(f_equal(fun q0:state 64 F=>memory q0 a0)Fz)_).
exact(eq_trans(Keep2 b0 n0 a0 Xb Ca)(K2 b0 n0 a0 Xb Ca)).
Qed.
Theorem Yht7 {F}(X Y:word 64->N->Prop)(start s z:state 64 F)hp acc rows R out Q parts records zones key ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_add_touched_account)s ->Yqa X s hp acc rows R out Q ->YA3 X Y s hp acc rows R Q parts records zones ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b n,(X b n/\Y b n) /\YD b n a) ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_add_touched_account,s)=(Some(panSem.Return ret),z) ->exists hp' rows' Q' parts' records' zones',w2n hp<=w2n hp' /\Yqa X z hp' acc rows' R out Q' /\ YA3 X Y z hp' acc rows' R Q' parts' records' zones' /\forall b n a,X b n ->YD b n a ->memory z a=memory s a.
Proof.
intros M0 Base Root Rd Wc K QK FitK Run;pose proof(path_mapped _ _ _ _ M0 Root)as M;pose proof(reached_root(Yh guestFn_add_touched_account)s)as At.
rewrite touch_body_shape in Run;rewrite touch_body_shape in At.
destruct(YaG(Call(Some(None,None))(strlit "bal_ensure_account")_)_ _ _ _ eq_refl Run)as(mid&CallP&Back).
destruct(Yhsz _ _ _ _ CallP)as(vs2&b2&ls2&sh2&v2&z2&Args2&Look2&Entry&BodyP&Shp& ->).
assert(Visit:reached(Yh guestFn_add_touched_account)s b2(set_locals ls2(dec_clock s)))by(eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|exact(called_run _ _ _ _ _ _ sh2(ex_intro _ vs2(conj Args2(conj Look2 Entry))))]).
cbn[extra.OPT_MMAP eval]in Args2;rewrite K in Args2;injection Args2 as<-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite(proj1 M),Decl in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
destruct v2 as[[w]|vs'|nm fs];try discriminate Shp.
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ren:Yqa X en hp acc rows R out Q)by exact(YLV X s en hp acc rows R out Q eq_refl Rd).
assert(Wen:YA3 X Y en hp acc rows R Q parts records zones)by exact(Yht1 X Y s en hp acc rows R Q parts records zones eq_refl Wc).
destruct(Yht3 X Y start en z2 hp acc rows R out Q parts records zones key w M0 Base(reached_trans _ _ _ _ _ _ Root Visit)Ren Wen eq_refl QK FitK BodyP)as(hp1&rows1&Q1&parts1&records1&zones1&Le1&_&R1&W1&Keep1).
pose proof(return_state _ _ _ _ Back)as Eu.
assert(Fz:Yj z=Yj z2)by(rewrite Eu;reflexivity).
exists hp1,rows1,Q1,parts1,records1,zones1;split;[exact Le1|split;[exact(YLV X z2 z hp1 acc rows1 R out Q1 Fz R1)|split;[exact(Yht1 X Y z2 z hp1 acc rows1 R Q1 parts1 records1 zones1 Fz W1)|]]].
intros b0 n0 a0 Xb Ca;refine(eq_trans(f_equal(fun q0:state 64 F=>memory q0 a0)Fz)_);exact(Keep1 b0 n0 a0 Xb Ca).
Qed.
End QcJM.
Module QcJN.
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
Import QN QT Qbe Qf0 QaZ QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QQ Qab QgM Qjy QJ QaQ Qau QcH QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QiF Qa7 Qap QgI QdH Q7T Qr7 Q6R Q8B QsX QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP QmI Qpj QoC Qek.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QaDz QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Import QcJI QcJJ QwW QoC Qek QcJL.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Definition record_loop src name f(args:list(exp 64)):prog 64:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap"))) (DecCall name(Comb[One;One;One])(strlit "htab_item")[Var Local src;Var Local(strlit "i")] (Seq(If(Cmp NotEqual(RField 0(Var Local name))(Const(n2w 0)))(Call(Some(None,None))f args)panLang.Skip) (Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)])))).
Definition read_loop:=record_loop(strlit "sr")(strlit "s")(strlit "add_storage_read") [RField 1(Var Local(strlit "s"));Op asm.Add[RField 1(Var Local(strlit "s"));Const(n2w 20)]].
Definition touched_loop:=record_loop(strlit "ar")(strlit "s2")(strlit "add_touched_account")[RField 1(Var Local(strlit "s2"))].
  Definition recording {F}(X:word 64->N->Prop)(u:state 64 F)(hp0 acc:word 64)R out(s:state 64 F):=mapped s/\memaddrs s=memaddrs u/\ (exists hp rows Q,w2n hp0<=w2n hp/\Yqa X s hp acc rows R out Q) /\ forall b n a,X b n ->YD b n a ->memory s a=memory u a.
Lemma Yht8 {F}(s t:state 64 F)v:code s=Yi ->evaluate(item_body,s)=(Some(panSem.Return v),t) ->Yj t=Yj s.
Proof. intros C Run;exact(YFJ item_body eq_refl s t _ C Run). Qed.
  Lemma Yht9(X:word 64->N->Prop)size owns key off len:Ycg size owns key ->off+len<=size ->(forall b n,owns b n ->X b n) ->w2n(byte_offset key off)+len<=dimword 64/\forall a,YcI(byte_offset key off)len a ->exists b n,X b n/\YD b n a.
Proof.
intros(Fit&Words)Part Sub.
destruct(N.eq_dec len 0)as[->|Pos].
{ split;[pose proof(w2n_lt(byte_offset key off));lia|intros a(j&J&_);lia]. }
split;[rewrite YA7 by lia;lia|].
intros a(j&J& ->).
assert(E:byte_offset(byte_offset key off)j=byte_offset key(off+j)).
{ apply word_eq_w2n;rewrite !YA7;[lia|lia|lia|rewrite YA7 by lia;lia]. }
rewrite E;destruct(Words(byte_align(byte_offset key(off+j)))ltac:(exists(off+j);split;[lia|reflexivity]))as(b&n&O&C).
exists b,n;split;[exact(Sub b n O)|exact C].
Qed.
Local Lemma YhtA {F}(X:word 64->N->Prop)(u s z t:state 64 F)hp0 acc R out(hp hp':word 64)rows' Q':w2n hp0<=w2n hp ->mapped s ->memaddrs s=memaddrs u -> (forall b n a,X b n ->YD b n a ->memory s a=memory u a) ->w2n hp<=w2n hp' ->Yqa X z hp' acc rows' R out Q' -> (forall b n a,X b n ->YD b n a ->memory z a=memory s a) ->mapped z ->memaddrs z=memaddrs s ->recording X u hp0 acc R out(set_locals(locals t)z).
Proof.
intros Le M D Same Le' Rd Keep Mz Dz;split;[exact Mz|split;[exact(eq_trans Dz D)|split]].
- exists hp',rows',Q';split;[lia|exact(YLV X z(set_locals(locals t)z)hp' acc rows' R out Q' eq_refl Rd)].
- intros b n a Xb Ca;exact(eq_trans(Keep b n a Xb Ca)(Same b n a Xb Ca)).
Qed.
Lemma read_step {F}(X:word 64->N->Prop)(u s t:state 64 F)hp0 acc R out size owns key val:52<=size ->(forall b n,owns b n ->X b n) ->recording X u hp0 acc R out s ->FLOOKUP(locals s)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;val]) ->Ycg size owns key ->evaluate(Call(Some(None,None))(strlit "add_storage_read")[RField 1(Var Local(strlit "s"));Op asm.Add[RField 1(Var Local(strlit "s"));Const(n2w 20)]],s)=(None,t) ->recording X u hp0 acc R out t.
Proof.
intros Size Sub(M&D& (hp&rows&Q&Le&Rd) &Same)L Own Run.
destruct(Yht9 X size owns key 0 20 Own ltac:(lia)Sub)as(FitK&QK).
destruct(Yht9 X size owns key 20 32 Own ltac:(lia)Sub)as(_&QS).
assert(K0:byte_offset key 0=key)by(apply word_eq_w2n;rewrite YA7;[lia|pose proof(w2n_lt key);lia]).
rewrite K0 in FitK,QK.
destruct(Yhsz _ _ _ _ Run)as(vs&b&ls&sh&v&z&Args&Look&_&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite L in Args;cbn in Args.
injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "add_storage_read")=Some([(strlit "addr",One);(strlit "slot",One)],(Yh guestFn_add_storage_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
rewrite ?(proj1 WORD_ADD_0)in Body.
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ren:Yqa X en hp acc rows R out Q)by exact(YLV X s en hp acc rows R out Q eq_refl Rd).
destruct(Yht0 X en z hp acc rows R out Q key(byte_offset key 20)v Ren M eq_refl eq_refl QK FitK QS Body)as(hp' &rows' &Q' &Le' &R' &Keep).
exact(YhtA X u s z s hp0 acc R out hp hp' rows' Q' Le M D Same Le' R' Keep(YI _ _ _ _ Body M) (proj1(evaluate_invariants _ _ _ _ Body))).
Qed.
  End QcJN.
Module QcJO.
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
Import QN QT QU Qbe Qf0 QaZ QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QU QQ Qab QgM Qjy QJ QaQ Qvg QZU QFU Q0c QZ7.
Import SourceSemantics.
Import extra.
Import QFU Qjy QZU Qvg.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QaEN QaEO QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO Qat QCf QAW QQ.
Import QcJM QcJI QwW.
Import Qvg QFU.
Local Abbreviation YqM:=(Yh guestFn_htab_get).
  Import Qfj.
  Lemma YhtB {F}(s:state 64 F)e a w:mapped s ->eval s e=Some(ValWord a) ->eval s(panLang.Load One e)=Some w ->ordinaryDomain a.
Proof.
intros(_&D)E Run;cbn[eval]in Run;rewrite E in Run;cbn in Run.
destruct(classical_dec _)as[In|]in Run;[|discriminate Run].
rewrite D in In;exact In.
Qed.
Lemma YhtC {F}(s:state 64 F)x off w:mapped s ->Ya s x(n2w 0) ->off<=4096 ->eval s(panLang.Load One(Op asm.Add[Var Local x;Const(n2w off)]))=Some w ->False.
Proof.
intros M X Off Run.
assert(E:eval s(Op asm.Add[Var Local x;Const(n2w off)])=Some(ValWord(n2w off))).
{ cbn[eval extra.OPT_MMAP];rewrite X;cbn;do 2 f_equal;f_equal;f_equal;apply word_eq_w2n;rewrite ?YhtD;cbn;rewrite ?N.add_0_r,?N.Div0.mod_mod;reflexivity. }
pose proof(YDy _(YhtB s _ _ w M E Run))as B.
rewrite w2n_n2w in B;change(sourceBase<=off mod 18446744073709551616/\off mod 18446744073709551616+8<=heapEnd)in B;rewrite N.mod_small in B by lia;unfold sourceBase in B;lia.
Qed.
End QcJO.
Module QcJP.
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
Import QN QT Qbe Qf0 QZ QaQ Qau Qgw QHH QZ7.
Import alignment.
Import Qat Qa9.
Import Qgw QHH Qkk QgU QdQ.
Import QN QT QZ QQ Qab QgM Qjy QJ QaQ Qau QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QgU.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX QtM.
Import QaM QaH QfF Qqb QtK QsF QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QCz QdO Qat QCf QeB QAW QQ.
Import QcJM QcJI QwW.
Import QtM QrT QsF QxX QE0 Qgw QHH QZ7 Qau.
  Lemma YhtE {F}(s:state 64 F)hp acc parts P vals owns ks ns ord half c k:Yo6 s hp acc 20 24 parts owns ->accounts_at s hp acc P vals ks ns ord half ->Yr5 acc ks ns ord(2*half)24 c k ->YT2 s hp acc 20 24 parts c k.
Proof.
intros Ix At Seg.
assert(V:exists ks' ns' ord' pos cap,YdN s acc ks' ns' ord' pos 20 24 cap/\w2n ord'+(cap+1)*8<=w2n hp/\2<=cap/\ Yl s acc 80=Word(n2w cap) /\Yxb parts acc 24 ks' ns' ord' cap).
{ destruct Ix as[(k1&n1&o1&h1&Ly&Head&_&Half&_&_&_&End&Sep)|((k1&n1&o1&h1&p1&x1&Sep& ((Ly&Head) &_) &_&_&Half&_&_&_&End) &_)].
- exists k1,n1,o1,(n2w 0),(2*h1);split;[exact Ly|split;[exact End|split;[lia|split;[exact(proj2(Head 80(n2w(2*h1))ltac:(auto)))|exact Sep]]]].
- exists k1,n1,o1,p1,(2*h1);split;[exact Ly|split;[exact End|split;[lia|split;[exact(proj2(Head 80(n2w(2*h1))ltac:(auto)))|exact Sep]]]]. }
destruct V as(k1&n1&o1&p1&cap&Ly&End&Min&Cap&Sep).
assert(U:exists pos,YdN s acc ks ns ord pos 20 24(2*half) /\w2n ord+(2*half+1)*8<=w2n hp/\Yl s acc 80=Word(n2w(2*half))).
{ destruct At as[(Ly' &Head&_&_&_&_&_&End' &_)|(p2&x2&_& ((Ly' &Head) &_) &_&_&_&_&_&_&End' &_)].
- exists(n2w 0);split;[exact Ly'|split;[exact End'|exact(proj2(Head 80(n2w(2*half))ltac:(auto)))]].
- exists p2;split;[exact Ly'|split;[exact End'|exact(proj2(Head 80(n2w(2*half))ltac:(auto)))]]. }
destruct U as(p2&Ly' &End' &Cap').
pose proof Ly as(_&_&_&_&_&_&_& (_&Keys) & (_&Nodes) &_& (_&Order)).
pose proof Ly' as(_&_&_&_&_&_&_& (_&Keys') & (_&Nodes') &_& (_&Order')).
rewrite Keys in Keys';injection Keys' as ->;rewrite Nodes in Nodes';injection Nodes' as ->;rewrite Order in Order';injection Order' as ->.
pose proof(f_equal(fun v=>match v with Word w=>w2n w end)(eq_trans(eq_sym Cap)Cap'))as Eq;change(w2n(n2w cap:word 64)=w2n(n2w(2*half):word 64))in Eq.
rewrite !w2n_n2w,!N.mod_small in Eq by(pose proof(w2n_lt hp);lia);clear Cap';subst cap.
exists ks,ns,ord,p1,(2*half);split;[exact Ly|split;[exact End|split;[exact Min|split;[exact Cap|split;[exact Sep|exact Seg]]]]].
Qed.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAR).
Hypothesis Rd:Yqa X s1 hp acc rows R out Q.
Hypothesis Wc:YA3 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
  Definition YhtF ad kind l b cap:=records ad/\Yl s1 ad(Yvu kind)=Word l/\ exists c,YeR s1 l b c cap/\c<=cap/\0<cap/\w2n l+24<=w2n b/\Yyy(zones ad kind)l 24/\Yyy(zones ad kind)b(cap*YtM kind).
Definition YhtG l b cap:=R l 24/\exists c,YLA s1 out l b c cap 40.
Definition sortable b n:=(exists ad kind l cap,YhtF ad kind l b cap/\n=cap*YtM kind) \/(exists l cap,YhtG l b cap/\n=cap*40).
Definition away c k:=forall b n,sortable b n ->YU c k b n.
Lemma YhtH(Z:word 64->N->Prop)b n c k:Yyy Z b n ->(forall p m,Z p m ->YU p m c k) ->YU b n c k.
Proof. intros(p&m&H&L1&L2)A;specialize(A p m H);unfold YU in*;lia. Qed.
Lemma apart_sym b n c k:YU b n c k ->YU c k b n.
Proof. unfold YU;tauto. Qed.
  Lemma YhtI c k:(forall ad kind p m,records ad ->zones ad kind p m ->YU p m c k) ->(forall p m,R p m ->YU p m c k) ->away c k.
Proof.
intros Za Ra b n[(ad&kind&l&cap& (Rec&_&cn&_&_&_&_&_&Cov) & ->)|(l&cap& (Rl&cn&Sl) & ->)].
- apply apart_sym,(YhtH(zones ad kind));[exact Cov|intros p m Z;exact(Za ad kind p m Rec Z)].
- apply apart_sym;pose proof(proj2 Rd);pose proof(proj2(proj1 Rd))as(_&Own&_);exact(Ra b(cap*40)(Own l b cn cap Rl Sl)).
Qed.
Lemma YhtJ l:R l 24 ->away l 24.
Proof.
intros Hl b n[(ad&kind&l' &cap& (Rec&_&cn&_&_&_&_&_&Cov) & ->)|(l' &cap& (Rl&cn&Sl) & ->)].
- apply apart_sym,(YhtH(zones ad kind));[exact Cov|].
intros p m Z;exact(proj2(proj1(proj2 Wc)l 24(or_introl Hl))p m(ex_intro _ ad(ex_intro _ kind(conj Rec Z)))).
- pose proof(proj2(proj1 Rd))as(_&Own&Dj&_);pose proof(Own l' b cn cap Rl Sl)as Hb.
destruct(Dj l 24 b(cap*40)Hl Hb)as[(_&Bad)|A];[lia|exact A].
Qed.
Lemma YhtK c k:YeW s1 hp acc parts records zones c k ->away c k.
Proof.
intros Piece b n S;pose proof Wc as(Cat&PR&_);pose proof(proj2(proj2(proj2(proj2(proj2 Cat)))))as Al.
destruct S as[(ad&kind&l&cap& (Rec&Cell&cn&Vec&_&_&Gap&Hd&Cov) & ->)|(l&cap& (Rl&cn&Sl) & ->)].
- destruct Cov as(p&m&Z&L1&L2).
destruct Piece as[Table|[(Rc& ->)|(ad' &kind' &Ra&Slot& ->)]].
+destruct(catalog_coverage _ _ _ _ _ Al ad kind p m Rec Z)as(p' &m' &Pp&L3&L4).
destruct Table as(ks&ns&ord&pos&cp&Ly&End&Min&_&Sep&Seg);destruct(Sep p' m' Pp)as(T1&T2&T3&T4).
destruct Seg as[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];unfold YU in*;lia.
+pose proof(catalog_record_apart _ _ _ _ _ Al c ad kind p m Rc Rec Z)as A;unfold YU in*;lia.
+destruct(classic((ad',kind')=(ad,kind)))as[E|Ne].
*injection E as -> ->;rewrite Cell in Slot;injection Slot as<-;left;lia.
*destruct(YeA0 s1 hp parts records zones ad' kind' c Al Ra Slot)as(p' &m' &Z' &L3&L4).
pose proof(catalog_lists_apart _ _ _ _ _ Al ad' ad kind' kind Ra Rec ltac:(destruct(classic(ad'=ad))as[->|N1];[right;intros ->;exact(Ne eq_refl)|left;exact N1])p' m' p m Z' Z)as A.
unfold YU in*;lia.
- pose proof(proj2(proj1 Rd))as(_&Own&_);pose proof(Own l b cn cap Rl Sl)as Hb.
destruct(PR b(cap*40)(or_introl Hb))as(Pa&Pz).
destruct Piece as[Table|[(Rc& ->)|(ad' &kind' &Ra&Slot& ->)]].
+exact(YLT s1 hp acc(YtK rows R(YzK X Q))(YAc rows)parts c k b(cap*40)(proj2(proj2(proj1(proj2 Rd))))Table(or_introl Hb)).
+exact(Pa c Rc).
+apply(YhtH(zones ad' kind'));[exact(YeA0 s1 hp parts records zones ad' kind' c Al Ra Slot)|].
intros p m Z;exact(Pz p m(ex_intro _ ad'(ex_intro _ kind'(conj Ra Z)))).
Qed.
Lemma YhtL c k:X c k ->away c k.
Proof.
intros Xc;apply YhtI.
- intros ad kind p m Rec Z;apply apart_sym;exact(proj2(proj2(proj2(proj2 Wc)))c k p m Xc(ex_intro _ ad(ex_intro _ kind(conj Rec Z)))).
- intros p m Hr;apply apart_sym;exact(proj1(proj2(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))c k(or_introl Xc)))))p m Hr).
Qed.
Lemma YhtM p q c k:Q p q ->YV q c k ->away c k.
Proof.
intros Hq Seg;apply YhtI.
- intros ad kind b n Rec Z;exact(proj2(proj1(proj2(proj2 Wc))c k(or_intror(ex_intro _ p(ex_intro _ q(conj Hq Seg)))))b n(ex_intro _ ad(ex_intro _ kind(conj Rec Z)))).
- intros b n Hr;apply apart_sym;exact(proj1(proj2(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))c k(or_intror(ex_intro _ p(ex_intro _ q(conj Hq Seg))))))))b n Hr).
Qed.
Lemma YhtN p r c k:rows p r ->YV r c k ->away c k.
Proof.
intros Hr Seg;apply YhtI.
- intros ad kind b n Rec Z;exact(proj2(proj1(proj2 Wc)c k(or_intror(ex_intro _ p(ex_intro _ r(conj Hr Seg)))))b n(ex_intro _ ad(ex_intro _ kind(conj Rec Z)))).
- intros b n Hb;destruct(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_&_& (_&_&A&_) &_);exact(A b n c k Hb Seg).
Qed.
End Encoding.
End QcJP.
Module QcJQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QdH QT QN QJ QaN QaC QaZ Qda Qa6C QQ Qak Qab QsX Qbe Qr7 Qd0 QVI Qae Qad Qeu Qaa Qjy Qmv QeS Qic Qax QaB Qa1 Qaj QaSX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma small_less(a b:word 64):w2n a<9223372036854775808 ->w2n b<9223372036854775808 ->word_lt a b=(w2n a<?w2n b).
Proof. intros A B;pose proof(YejJ _ _ A B)as E;rewrite !n2w_w2n in E;exact E. Qed.
Lemma YhtO(a:word 64):w2n a<9223372036854775808 ->w2n(a+n2w 1)%w=w2n a+1.
Proof. intros H;apply Yq;change(dimword 64)with 18446744073709551616;lia. Qed.
Lemma look {F}key v(s:state 64 F)x:FLOOKUP(locals(set_var key v s))x=if decide(key=x)then Some v else FLOOKUP(locals s)x.
Proof. cbn[set_var set_locals locals];apply FLOOKUP_UPDATE. Qed.
Ltac looks:=rewrite ?look;repeat(let E:=fresh in destruct(decide _)as[E|E];[try discriminate E|try(exfalso;apply E;reflexivity)];clear E).
  Lemma YhtP {F}(P:state 64 F->Prop)g body:ordinary_with_bytes body=true ->(forall s,P s ->P(dec_clock s)) ->(forall s:state 64 F,eval(dec_clock s)g=eval s g) -> (forall s t w,P s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->evaluate(body,s)=(None,t) ->P t) ->forall s t,P s ->evaluate(While g body,s)=(None,t) ->P t/\eval t g=Some(ValWord(n2w 0)).
Proof.
intros Safe Tick Same Step s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t Inv Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate Run.
destruct(bool_decide(w=n2w 0))eqn:On in Run;cbn[negb]in Run.
{ injection Run as<-;apply bool_decide_spec in On;subst w;exact(conj Inv G). }
destruct(clock s=?0)eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,dec_clock s))as[[r|]u]eqn:B in Run.
- pose proof(YfU body Safe _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as C;change(clock u<=clock s-1)in C.
refine(IH(clock u)ltac:(lia)u eq_refl t(Step _ _ w(Tick _ Inv)_ _ B)Run);[rewrite Same;exact G|intros ->].
rewrite(proj2(bool_decide_spec _)eq_refl)in On;discriminate On.
Qed.
Section Sort.
Context {F:Type}(v0:state 64 F)(p n esz h:word 64).
Hypothesis Esz:0<w2n esz<=64.
Hypothesis Nsmall:w2n n<=4294967296.
Hypothesis Fit:w2n p+w2n n*w2n esz<=w2n h.
Hypothesis Top:w2n h+w2n n*w2n esz<=2952790016.
  Definition YhtQ(a:word 64):=(w2n a+8<=w2n p \/w2n p+w2n n*w2n esz<=w2n a) /\w2n a+8<=w2n h.
Definition core(s:state 64 F):=mapped s/\globals s=globals v0/\memaddrs s=memaddrs v0/\forall a,YhtQ a ->memory s a=memory v0 a.
Definition room(d:word 64)(len:N):=(w2n p<=w2n d/\w2n d+len<=w2n p+w2n n*w2n esz) \/(w2n h<=w2n d/\w2n d+len<=2952790016).
Definition buffer(b:word 64):=b=p \/b=h.
Lemma YhtR(s t:state 64 F):code t=code s ->Yj t=Yj s ->core s ->core t.
Proof.
intros C E(M&G&D&K);pose proof(f_equal(@memaddrs _ _)E)as Dm;pose proof(f_equal(@globals _ _)E)as Gl;pose proof(f_equal(@memory _ _)E)as Me.
change(memaddrs t=memaddrs s)in Dm;change(globals t=globals s)in Gl;change(memory t=memory s)in Me.
split;[split;[rewrite C;exact(proj1 M)|rewrite Dm;exact(proj2 M)]|split;[congruence|split;[congruence|intros a A;rewrite Me;exact(K a A)]]].
Qed.
Lemma YhtS(s t:state 64 F)e1 e2 e3 d len:core s ->eval s e1=Some(ValWord d) ->eval s e3=Some(ValWord len) ->room d(w2n len) ->evaluate(panLang.Call(Some(None,None))(strlit "memcpy")[e1;e2;e3],s)=(None,t) ->core t/\locals t=locals s.
Proof.
intros(M&G&D&K)E1 E3 Rm Run;destruct(call_none _ _ _ _ Run)as(b&ls&rt&v&z& (vs&Args&Look&_) &Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite E1,E3 in Args;destruct(eval s e2)as[sv|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
assert(Ls:FLOOKUP ls(strlit "dst")=Some(ValWord d) /\FLOOKUP ls(strlit "n")=Some(ValWord len)).
{ unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _;split;reflexivity|discriminate Look]. }
assert(Small:w2n len+32<dimword 64/\w2n d+w2n len<=dimword 64)by(change(dimword 64)with 18446744073709551616;destruct Rm as[Rm|Rm];lia).
pose proof(YYC(set_locals ls(dec_clock s))z d(w2n len)v(proj1 Ls)ltac:(rewrite n2w_w2n;exact(proj2 Ls))(proj1 Small)(proj2 Small)Body)as Range.
split;[|reflexivity].
split;[exact(YI _ _ _ _ Body M)|split;[|split]].
- exact(eq_trans(YOW(set_locals ls(dec_clock s))z _(proj1 M)Body)G).
- exact(eq_trans(proj1(evaluate_invariants _ _ _ _ Body))D).
- intros a A;refine(eq_trans(Range a _)(K a A));destruct A as(Out&Lo),Rm as[Rm|Rm];lia.
Qed.
Lemma slot_value(d k:word 64):buffer d ->w2n k<w2n n ->w2n(d+k*esz)%w=w2n d+w2n k*w2n esz/\room(d+k*esz)%w(w2n esz).
Proof.
intros B K.
assert(Mul:(w2n k+1)*w2n esz<=w2n n*w2n esz)by(apply N.mul_le_mono_r;lia).
assert(P:w2n(k*esz)%w=w2n k*w2n esz)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(V:w2n(d+k*esz)%w=w2n d+w2n k*w2n esz).
{ unfold word_add;rewrite w2n_n2w,P;apply N.mod_small;change(dimword 64)with 18446744073709551616;destruct B as[->| ->];lia. }
split;[exact V|unfold room;rewrite V;destruct B as[->| ->];lia].
Qed.
  Definition fixed(s:state 64 F)(dst:word 64):=Ya s(strlit "n")n/\Ya s(strlit "esz")esz/\Ya s(strlit "dst")dst/\buffer dst.
Definition cursors(s:state 64 F)(m r:word 64):=Ya s(strlit "mid")m/\Ya s(strlit "right")r/\w2n m<=w2n r/\w2n r<=w2n n/\ exists i j k,Ya s(strlit "i")i/\Ya s(strlit "j")j/\Ya s(strlit "k")k/\ w2n k+w2n m=w2n i+w2n j/\w2n i<=w2n m/\w2n j<=w2n r/\w2n m<=w2n j.
Definition pass(dst m r:word 64)(s:state 64 F):=core s/\fixed s dst/\cursors s m r.
Lemma YhtT(s t:state 64 F)dst m r:core t ->locals t=locals s ->pass dst m r s ->pass dst m r t.
Proof. intros C L(_&Fx&Cu);split;[exact C|];unfold fixed,cursors,Ya in*;rewrite L;exact(conj Fx Cu). Qed.
Lemma YhtU(s t:state 64 F)dst m r:core t -> (forall k,List.In k[strlit "n";strlit "esz";strlit "dst";strlit "mid";strlit "right";strlit "i";strlit "j";strlit "k"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->pass dst m r s ->pass dst m r t.
Proof.
intros C L(_&Fx&Cu);split;[exact C|];unfold fixed,cursors,Ya in*.
rewrite !L by(cbn;tauto);split;[exact Fx|].
destruct Cu as(A1&A2&A3&A4&i&j&k&I&J&K&Rest).
split;[exact A1|split;[exact A2|split;[exact A3|split;[exact A4|]]]].
exists i,j,k;exact(conj I(conj J(conj K Rest))).
Qed.
Definition YhtV:=Op Add[loc "dst";Panop Mul[loc "k";loc "esz"]].
Lemma slot_eval(s:state 64 F)dst k:fixed s dst ->Ya s(strlit "k")k ->eval s YhtV=Some(ValWord(dst+k*esz)%w).
Proof.
intros(_&Ez&Ds&_)K;unfold YhtV,loc;cbn[eval extra.OPT_MMAP];unfold Ya in*;rewrite Ez,Ds,K.
change(Some(ValWord(dst+(k*esz+n2w 0))%w)=Some(ValWord(dst+k*esz)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition bump key:prog 64:=Assign Local key(Op Add[Var Local key;Const(n2w 1)]).
Lemma YhtW(s t:state 64 F)key w:Ya s key w ->evaluate(bump key,s)=(None,t) ->t=set_var key(ValWord(w+n2w 1)%w)s.
Proof.
intros W Run;destruct(YF2 _ _ _ _ Run)as(v&E& ->);cbn[eval extra.OPT_MMAP]in E;unfold Ya in W;rewrite W in E.
change(Some(ValWord(w+(n2w 1+n2w 0))%w)=Some v)in E;rewrite(proj1 WORD_ADD_0)in E;injection E as<-;reflexivity.
Qed.
  Lemma copy_row(s t:state 64 F)dst m r src2 sz(key:mlstring): (key=strlit "i" \/key=strlit "j") ->sz=loc "esz" ->pass dst m r s -> (forall i j,Ya s(strlit "i")i ->Ya s(strlit "j")j ->(key=strlit "i" ->w2n i<w2n m) /\(key=strlit "j" ->w2n j<w2n r)) ->forall a b,evaluate(panLang.Call(Some(None,None))(strlit "memcpy")[YhtV;src2;sz],s)=(None,a) ->evaluate(bump key,a)=(None,b) ->evaluate(bump(strlit "k"),b)=(None,t) ->pass dst m r t.
Proof.
intros Key ->Inv Guard a b Copy Bump1 Bump2.
pose proof Inv as(C&Fx&Mi&Ri&MR&RN&i&j&k&I&J&K&Sum&Im&Jr&Mj).
destruct(Guard i j I J)as(Gi&Gj).
assert(Kn:w2n k<w2n n)by(destruct Key as[E|E];[specialize(Gi E)|specialize(Gj E)];lia).
destruct(slot_value dst k(proj2(proj2(proj2 Fx)))Kn)as(_&Rm).
destruct(YhtS s a YhtV src2(loc "esz")_ esz C(slot_eval s dst k Fx K)(proj1(proj2 Fx))Rm Copy)as(Ca&La).
pose proof(YhtT s a dst m r Ca La Inv)as(_&Fa&Cua).
assert(Ia:Ya a(strlit "i")i)by(unfold Ya;rewrite La;exact I).
assert(Ja:Ya a(strlit "j")j)by(unfold Ya;rewrite La;exact J).
assert(Ka:Ya a(strlit "k")k)by(unfold Ya;rewrite La;exact K).
assert(Ma:Ya a(strlit "mid")m)by(unfold Ya;rewrite La;exact Mi).
assert(Ra:Ya a(strlit "right")r)by(unfold Ya;rewrite La;exact Ri).
destruct Fa as(F1&F2&F3&F4).
assert(Any:forall z,core(set_locals z a))by(intros z;exact(YhtR a(set_locals z a)eq_refl eq_refl Ca)).
destruct Key as[-> | ->].
- pose proof(YhtW _ _ _ i Ia Bump1)as ->.
assert(Kb:Ya(set_var(strlit "i")(ValWord(i+n2w 1)%w)a)(strlit "k")k)by(unfold Ya;rewrite Yke by discriminate;exact Ka).
pose proof(YhtW _ _ _ k Kb Bump2)as ->.
split;[exact(Any _)|split].
+unfold fixed,Ya in*;rewrite !Yke by discriminate;auto.
+unfold cursors,Ya in*;rewrite !Yke by discriminate.
refine(conj Ma(conj Ra(conj MR(conj RN _)))).
exists(i+n2w 1)%w,j,(k+n2w 1)%w;looks.
specialize(Gi eq_refl);rewrite !YhtO by lia.
refine(conj eq_refl(conj Ja(conj eq_refl _)));lia.
- pose proof(YhtW _ _ _ j Ja Bump1)as ->.
assert(Kb:Ya(set_var(strlit "j")(ValWord(j+n2w 1)%w)a)(strlit "k")k)by(unfold Ya;rewrite Yke by discriminate;exact Ka).
pose proof(YhtW _ _ _ k Kb Bump2)as ->.
split;[exact(Any _)|split].
+unfold fixed,Ya in*;rewrite !Yke by discriminate;auto.
+unfold cursors,Ya in*;rewrite !Yke by discriminate.
refine(conj Ma(conj Ra(conj MR(conj RN _)))).
exists i,(j+n2w 1)%w,(k+n2w 1)%w;looks.
specialize(Gj eq_refl);rewrite !YhtO by lia.
refine(conj Ia(conj eq_refl(conj eq_refl _)));lia.
Qed.
Lemma YhtX(s:state 64 F)i j m r w:Ya s(strlit "i")i ->Ya s(strlit "j")j ->Ya s(strlit "mid")m ->Ya s(strlit "right")r ->eval s(fst Y5P)=Some(ValWord w) ->w<>n2w 0 ->word_lt i m=true/\word_lt j r=true.
Proof.
intros I J Mi Ri E Ne;unfold Ya in*.
change(fst Y5P)with(Op And[Cmp NotEqual(Const(n2w 0))(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "mid")));Cmp NotEqual(Const(n2w 0))(Cmp Less(Var Local(strlit "j"))(Var Local(strlit "right")))]:exp 64)in E.
cbn[eval extra.OPT_MMAP]in E;rewrite I,J,Mi,Ri in E;cbn[ValWord word_cmp]in E.
destruct(word_lt i m),(word_lt j r);[split;reflexivity|exfalso..];apply Ne;injection E as<-;vm_compute;reflexivity.
Qed.
Lemma YhtY(s:state 64 F)x y a b w:Ya s x a ->Ya s y b ->eval s(Cmp Less(Var Local x)(Var Local y))=Some(ValWord w) ->w<>n2w 0 ->word_lt a b=true.
Proof.
intros A B E Ne;unfold Ya in*;cbn[eval]in E;rewrite A,B in E;cbn[ValWord word_cmp]in E.
destruct(word_lt a b);[reflexivity|exfalso;apply Ne;injection E as<-;reflexivity].
Qed.
Lemma YhtZ dst m r(s:state 64 F):pass dst m r s ->pass dst m r(dec_clock s).
Proof. intros I;refine(YhtT s(dec_clock s)dst m r(YhtR s(dec_clock s)eq_refl eq_refl(proj1 I))eq_refl I). Qed.
Lemma Yhta dst m r(s t:state 64 F):pass dst m r s ->evaluate(YBt Yb0Y,s)=(None,t) ->pass dst m r t.
Proof.
intros I Run;refine(proj1(YhtP(pass dst m r)(fst Yb0Y)(snd Yb0Y)ltac:(vm_compute;reflexivity)(YhtZ dst m r)(fun _=>eq_refl)_ s t I Run)).
clear s t I Run;intros s t w I G Ne Run.
change(snd Yb0Y)with(Seq(panLang.Call(Some(None,None))(strlit "memcpy")[YhtV;Op Add[loc "src";Panop Mul[loc "i";loc "esz"]];loc "esz"]) (Seq(bump(strlit "i"))(bump(strlit "k"))))in Run.
destruct(seq_none _ _ _ _ Run)as(a&R1&Rest);destruct(seq_none _ _ _ _ Rest)as(b&R2&R3).
pose proof I as(_&_&Mi&Ri&MR&RN&_).
refine(copy_row s t dst m r _ _(strlit "i")(or_introl eq_refl)eq_refl I _ a b R1 R2 R3).
intros i j Hi Hj;split;[intros _|discriminate].
pose proof(YhtY s _ _ i m w Hi Mi G Ne)as L.
destruct I as(_&_&_&_&_&_&i' &j' &k' &I' &J' &K' &Sum&Im&Jr&Mj).
unfold Ya in Hi,I';rewrite Hi in I';injection I' as<-.
rewrite small_less in L by lia;apply N.ltb_lt in L;exact L.
Qed.
Lemma Yhtb dst m r(s t:state 64 F):pass dst m r s ->evaluate(YBt Yb0Z,s)=(None,t) ->pass dst m r t.
Proof.
intros I Run;refine(proj1(YhtP(pass dst m r)(fst Yb0Z)(snd Yb0Z)ltac:(vm_compute;reflexivity)(YhtZ dst m r)(fun _=>eq_refl)_ s t I Run)).
clear s t I Run;intros s t w I G Ne Run.
change(snd Yb0Z)with(Seq(panLang.Call(Some(None,None))(strlit "memcpy")[YhtV;Op Add[loc "src";Panop Mul[loc "j";loc "esz"]];loc "esz"]) (Seq(bump(strlit "j"))(bump(strlit "k"))))in Run.
destruct(seq_none _ _ _ _ Run)as(a&R1&Rest);destruct(seq_none _ _ _ _ Rest)as(b&R2&R3).
pose proof I as(_&_&Mi&Ri&MR&RN&_).
refine(copy_row s t dst m r _ _(strlit "j")(or_intror eq_refl)eq_refl I _ a b R1 R2 R3).
intros i j Hi Hj;split;[discriminate|intros _].
pose proof(YhtY s _ _ j r w Hj Ri G Ne)as L.
destruct I as(_&_&_&_&_&_&i' &j' &k' &I' &J' &K' &Sum&Im&Jr&Mj).
unfold Ya in Hj,J';rewrite Hj in J';injection J' as<-.
rewrite small_less in L by lia;apply N.ltb_lt in L;exact L.
Qed.
Example gt_reads:YmY(fun _=>false)(Yh guestFn_bal_sort_gt)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhtc dst m r(s t:state 64 F):code t=code s ->Yj t=Yj s -> (forall k,List.In k[strlit "n";strlit "esz";strlit "dst";strlit "mid";strlit "right";strlit "i";strlit "j";strlit "k"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->pass dst m r s ->pass dst m r t.
Proof. intros C E L I;exact(YhtU s t dst m r(YhtR s t C E(proj1 I))L I). Qed.
Definition Yhtd:=If(Cmp Equal(loc "gt")(Const(n2w 0))) (Seq(panLang.Call(Some(None,None))(strlit "memcpy")[YhtV;loc "a";loc "esz"])(bump(strlit "i"))) (Seq(panLang.Call(Some(None,None))(strlit "memcpy")[YhtV;loc "b";loc "esz"])(bump(strlit "j"))).
Lemma Yhte(s u:state 64 F)key x:key<>x ->FLOOKUP(locals(YcX s u key))x=FLOOKUP(locals u)x.
Proof.
intros Ne;unfold YcX,res_var;cbn[set_locals locals].
destruct(FLOOKUP(locals s)key);[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _);congruence.
Qed.
Lemma Yhtf k:List.In k[strlit "a";strlit "b";strlit "gt"] ->List.In k[strlit "n";strlit "esz";strlit "dst";strlit "mid";strlit "right";strlit "i";strlit "j";strlit "k"] ->False.
Proof.
intros A B;cbn[List.In]in A;repeat(destruct A as[A|A];[subst k;cbn[List.In]in B;repeat(destruct B as[B|B];[discriminate B|]);exact B|]);exact A.
Qed.
Lemma Yhtg dst m r(s u:state 64 F)key:List.In key[strlit "a";strlit "b";strlit "gt"] ->pass dst m r u ->pass dst m r(YcX s u key).
Proof.
intros In I;refine(Yhtc dst m r u(YcX s u key)eq_refl eq_refl _ I);intros k K;apply Yhte;intros ->;exact(Yhtf _ In K).
Qed.
Lemma Yhth dst m r(u:state 64 F)key v:List.In key[strlit "a";strlit "b";strlit "gt"] ->pass dst m r u ->pass dst m r(set_var key v u).
Proof.
intros In I;refine(Yhtc dst m r u(set_var key v u)eq_refl eq_refl _ I);intros k K;rewrite look;destruct(decide _)as[->|];[|reflexivity].
exfalso;exact(Yhtf _ In K).
Qed.
Lemma Yhti dst m r(s t:state 64 F):pass dst m r s ->evaluate(YBt Y5P,s)=(None,t) ->pass dst m r t.
Proof.
intros I Run;refine(proj1(YhtP(pass dst m r)(fst Y5P)(snd Y5P)ltac:(vm_compute;reflexivity)(YhtZ dst m r)(fun _=>eq_refl)_ s t I Run)).
clear s t I Run;intros s t w I G Ne Run.
change(snd Y5P)with(Dec(strlit "a")One(Op Add[loc "src";Panop Mul[loc "i";loc "esz"]])(Dec(strlit "b")One(Op Add[loc "src";Panop Mul[loc "j";loc "esz"]]) (DecCall(strlit "gt")One(strlit "bal_sort_gt")[loc "a";loc "b";loc "kind"](Seq Yhtd(bump(strlit "k"))))))in Run.
pose proof I as(_&_&Mi&Ri&MR&RN&i&j&k&Hi&Hj&Hk&Sum&Im&Jr&Mj).
destruct(YhtX s i j m r w Hi Hj Mi Ri G Ne)as(L1&L2).
rewrite small_less in L1 by lia;rewrite small_less in L2 by lia;apply N.ltb_lt in L1,L2.
destruct(Yd3 _ _ _ _ _ _ Run)as(va&u1&_&Run1& ->);clear Run.
destruct(Yd3 _ _ _ _ _ _ Run1)as(vb&u2&_&Run2& ->);clear Run1.
destruct(Yhn _ _ _ _ _ _ _ Run2)as(vs&b&ls&rt&gv&z&u3&Args&Look&Cmp1&Run3& ->);clear Run2.
apply Yhtg;[cbn;tauto|];apply Yhtg;[cbn;tauto|];apply Yhtg;[cbn;tauto|].
set(s2:=set_var(strlit "b")vb(set_var(strlit "a")va s))in*.
assert(I2:pass dst m r s2)by(unfold s2;apply Yhth;[cbn;tauto|];apply Yhth;[cbn;tauto|exact I]).
assert(Cu:cursors s2 m r)by exact(proj2(proj2 I2)).
assert(Fn:FLOOKUP Yi(strlit "bal_sort_gt")=Some([(strlit "a",One);(strlit "b",One);(strlit "kind",One)],(Yh guestFn_bal_sort_gt,One)))by(vm_compute;reflexivity).
pose proof(proj1(proj1 I2))as M2.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M2)Fn Look)as ->.
pose proof(YFJ(Yh guestFn_bal_sort_gt)gt_reads(set_locals ls(dec_clock s2))z _(proj1 M2)Cmp1)as Fz.
pose proof(YI _ _ _ _ Cmp1 M2)as Mz.
assert(I3:pass dst m r(set_locals(locals s2)z)).
{ refine(YhtT s2(set_locals(locals s2)z)dst m r(YhtR s2(set_locals(locals s2)z)_ _(proj1 I2))eq_refl I2);[exact(eq_trans(proj1 Mz)(eq_sym(proj1 M2)))|exact Fz]. }
set(s3:=set_var(strlit "gt")gv(set_locals(locals s2)z))in*.
assert(I4:pass dst m r s3)by(unfold s3;apply Yhth;[cbn;tauto|exact I3]).
assert(Hi3:Ya s3(strlit "i")i)by(unfold Ya,s3,s2;rewrite look;change(locals(set_locals(locals(set_var(strlit "b")vb(set_var(strlit "a")va s)))z))with(locals(set_var(strlit "b")vb(set_var(strlit "a")va s)));looks;exact Hi).
assert(Hj3:Ya s3(strlit "j")j)by(unfold Ya,s3,s2;rewrite look;change(locals(set_locals(locals(set_var(strlit "b")vb(set_var(strlit "a")va s)))z))with(locals(set_var(strlit "b")vb(set_var(strlit "a")va s)));looks;exact Hj).
destruct(seq_none _ _ _ _ Run3)as(c&Choice&R3).
assert(Lim:forall key i0 j0,Ya s3(strlit "i")i0 ->Ya s3(strlit "j")j0 ->(key=strlit "i" ->w2n i0<w2n m) /\(key=strlit "j" ->w2n j0<w2n r)).
{ intros key i0 j0 X Y;unfold Ya in X,Y,Hi3,Hj3;rewrite Hi3 in X;rewrite Hj3 in Y;injection X as<-;injection Y as<-;split;intros _;assumption. }
unfold Yhtd in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval s3 _)as[[[g]|vs'|nm fs]|]in Choice;try discriminate Choice.
destruct(negb _)in Choice;destruct(seq_none _ _ _ _ Choice)as(e&R1&R2).
- exact(copy_row s3 u3 dst m r _ _(strlit "i")(or_introl eq_refl)eq_refl I4(Lim _)e c R1 R2 R3).
- exact(copy_row s3 u3 dst m r _ _(strlit "j")(or_intror eq_refl)eq_refl I4(Lim _)e c R1 R2 R3).
Qed.
  Lemma Yhtj key x y body(s t:state 64 F)a b:key=strlit "mid" \/key=strlit "right" ->Ya s x a ->Ya s y b ->Ya s(strlit "n")n ->evaluate(Yb0g key x y body,s)=(None,t) ->exists mid out,evaluate(body,mid)=(None,out) /\t=YcX s out key/\code mid=code s/\Yj mid=Yj s/\ Ya mid key(clipped n a b) /\(forall k,k<>key ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
Proof.
intros Key A B N E;assert(Diff:key<>strlit "n")by(destruct Key as[->| ->];discriminate).
destruct(Yd3 _ _ _ _ _ _ E)as(v&z&V&SQ&End).
cbn[eval extra.OPT_MMAP]in V;unfold Ya in A,B;rewrite A,B in V.
change(Some(ValWord(a+(b+n2w 0))%w)=Some v)in V;rewrite(proj1 WORD_ADD_0)in V;injection V as<-.
destruct(seq_none _ _ _ _ SQ)as(mid&C&Tail).
set(entry:=set_var key(ValWord(a+b)%w)s)in*.
assert(Kept:forall k,k<>key ->FLOOKUP(locals entry)k=FLOOKUP(locals s)k)by(intros k K;unfold entry;rewrite look;destruct(decide _);congruence).
assert(Ne:Ya entry(strlit "n")n)by(unfold Ya;rewrite Kept by congruence;exact N).
assert(Ve:Ya entry key(a+b)%w)by(unfold Ya,entry;rewrite look;destruct(decide _);congruence).
destruct(Yb0h key entry mid n _ Diff Ne Ve C)as(Vm&Rest).
assert(Fr:code mid=code entry/\Yj mid=Yj entry).
{ unfold Yb0f in C;rewrite evaluate_eqn in C;cbn[evaluate_body]in C.
destruct(eval entry _)as[[[g]|vs|nm fs]|]in C;try discriminate C.
destruct(negb _)in C.
- destruct(YF2 _ _ _ _ C)as(v&_& ->);split;reflexivity.
- rewrite evaluate_eqn in C;cbn[evaluate_body]in C;injection C as<-;split;reflexivity. }
exists mid,z;split;[exact Tail|split;[exact End|split;[exact(proj1 Fr)|split;[exact(proj2 Fr)|split;[exact Vm|]]]]].
intros k K;rewrite Rest,Kept by exact K;reflexivity.
Qed.
Lemma Yhtk(s u:state 64 F)key:core u ->core(YcX s u key).
Proof. exact(YhtR u(YcX s u key)eq_refl eq_refl). Qed.
Lemma Yhtl(s t:state 64 F)dst left width:core s ->fixed s dst ->Ya s(strlit "left")left ->Ya s(strlit "width")width ->w2n left<w2n n ->w2n width<=8589934592 ->evaluate(snd YQJ,s)=(None,t) ->core t.
Proof.
intros C(N1&Ez&Ds&Bf)L W Less Wide Run;rewrite Yb0k in Run.
destruct(Yhtj(strlit "mid")_ _ _ _ _ _ _(or_introl eq_refl)L W N1 Run)as(a&o&Next& -> &Ca&Fa&Mid&Ka).
assert(Wa:Ya a(strlit "width")width)by(unfold Ya;rewrite Ka by discriminate;exact W).
assert(Na:Ya a(strlit "n")n)by(unfold Ya;rewrite Ka by discriminate;exact N1).
destruct(Yhtj(strlit "right")_ _ _ _ _ _ _(or_intror eq_refl)Mid Wa Na Next)as(c&d&End& -> &Cc&Fc&Right&Kc).
apply Yhtk,Yhtk.
set(m:=clipped n left width)in*;set(r:=clipped n m width)in*.
assert(Vm:w2n m=N.min(w2n n)(w2n left+w2n width))by(apply Yb0o;lia).
assert(Vr:w2n r=N.min(w2n n)(w2n m+w2n width))by(apply Yb0o;lia).
assert(Get:forall k v,k<>strlit "mid" ->k<>strlit "right" ->Ya s k v ->Ya c k v).
{ intros k v K1 K2 H0;unfold Ya;rewrite Kc by exact K2;rewrite Ka by exact K1;exact H0. }
assert(Mc:Ya c(strlit "mid")m)by(unfold Ya;rewrite Kc by discriminate;exact Mid).
assert(Lc:Ya c(strlit "left")left)by(apply Get;[discriminate|discriminate|exact L]).
assert(Core:core c)by exact(YhtR s c(eq_trans Cc Ca)(eq_trans Fc Fa)C).
change Yb0j with(Dec(strlit "i")One(loc "left") (Dec(strlit "j")One(loc "mid")(Dec(strlit "k")One(loc "left") (Seq(YBt Y5P)(Seq(YBt Yb0Y)(Seq(YBt Yb0Z)Yb0l))))))in End.
destruct(Yd3 _ _ _ _ _ _ End)as(vi&u1&Ei&Run1& ->);clear End.
change(FLOOKUP(locals c)(strlit "left")=Some vi)in Ei;unfold Ya in Lc;rewrite Lc in Ei;injection Ei as<-.
destruct(Yd3 _ _ _ _ _ _ Run1)as(vj&u2&Ej&Run2& ->);clear Run1.
change(FLOOKUP(locals(set_var(strlit "i")(ValWord left)c))(strlit "mid")=Some vj)in Ej;rewrite look in Ej.
destruct(decide _)as[Bad|_]in Ej;[discriminate Bad|];unfold Ya in Mc;rewrite Mc in Ej;injection Ej as<-.
destruct(Yd3 _ _ _ _ _ _ Run2)as(vk&u3&Ek&Run3& ->);clear Run2.
change(FLOOKUP(locals(set_var(strlit "j")(ValWord m)(set_var(strlit "i")(ValWord left)c)))(strlit "left")=Some vk)in Ek;rewrite !look in Ek.
destruct(decide _)as[Bad|_]in Ek;[discriminate Bad|];destruct(decide _)as[Bad|_]in Ek;[discriminate Bad|];rewrite Lc in Ek;injection Ek as<-.
do 3 apply Yhtk.
destruct(seq_none _ _ _ _ Run3)as(x1&R1&Q1);destruct(seq_none _ _ _ _ Q1)as(x2&R2&Q2);destruct(seq_none _ _ _ _ Q2)as(x3&R3&R4).
lazymatch type of R1 with evaluate(_,?st)=_=>set(e:=st)in*end.
assert(I0:pass dst m r e).
{ split;[exact(YhtR c e eq_refl eq_refl Core)|split].
- unfold fixed,Ya,e;rewrite !look;looks.
refine(conj(Get _ _ _ _ N1)(conj(Get _ _ _ _ Ez)(conj(Get _ _ _ _ Ds)Bf)));discriminate.
- unfold cursors,Ya,e;rewrite !look;looks.
refine(conj Mc(conj Right(conj _(conj _ _))));[lia|lia|].
exists left,m,left;refine(conj eq_refl(conj eq_refl(conj eq_refl _)));lia. }
pose proof(Yhtb dst m r _ _(Yhta dst m r _ _(Yhti dst m r _ _ I0 R1)R2)R3)as I3.
destruct(YF2 _ _ _ _ R4)as(v&_& ->).
exact(YhtR x3 _ eq_refl eq_refl(proj1 I3)).
Qed.
Definition Yhtm(dst width:word 64)(s:state 64 F):=core s/\fixed s dst/\Ya s(strlit "width")width/\exists l,Ya s(strlit "left")l/\w2n l<=w2n n.
Lemma Yhtn(s t:state 64 F)dst width:0<w2n width<=4294967296 ->Yhtm dst width s ->evaluate(YBt YQJ,s)=(None,t) ->Yhtm dst width t.
Proof.
intros Wide I Run;refine(proj1(YhtP(Yhtm dst width)(fst YQJ)(snd YQJ)ltac:(vm_compute;reflexivity)_(fun _=>eq_refl)_ s t I Run)).
{ intros x(C&R);exact(conj(YhtR x(dec_clock x)eq_refl eq_refl C)R). }
clear s t I Run;intros s t w(C&Fx&W&l&L&Le)G Ne Run.
pose proof(YhtY s _ _ l n w L(proj1 Fx)G Ne)as Lt.
rewrite small_less in Lt by lia;apply N.ltb_lt in Lt.
split;[exact(Yhtl s t dst l width C Fx L W Lt ltac:(lia)Run)|].
destruct Fx as(F1&F2&F3&F4).
assert(Keep:forall key v,QaN.framed key(snd YQJ)=true ->Ya s key v ->Ya t key v)by(intros key v K H0;exact(kept_word key _ s t v K Run H0)).
split;[split;[|split;[|split]];[..|exact F4];apply Keep;try assumption;vm_compute;reflexivity|].
split;[apply Keep;[vm_compute;reflexivity|exact W]|].
destruct(Yb0p s t l width n L W F1 Lt Wide Nsmall Run)as(next&Nx&V&_).
exists next;split;[exact Nx|lia].
Qed.
Definition passes(s:state 64 F):=core s/\Ya s(strlit "n")n/\Ya s(strlit "esz")esz/\Ya s(strlit "p")p/\ (exists a b,Ya s(strlit "src")a/\Ya s(strlit "dst")b/\buffer a/\buffer b) /\ exists w,Ya s(strlit "width")w/\0<w2n w<=8589934592.
Lemma Yhto(s t:state 64 F):passes s ->evaluate(YBt Yum,s)=(None,t) ->passes t.
Proof.
intros I Run;refine(proj1(YhtP passes(fst Yum)(snd Yum)ltac:(vm_compute;reflexivity)_(fun _=>eq_refl)_ s t I Run)).
{ intros x(C&R);exact(conj(YhtR x(dec_clock x)eq_refl eq_refl C)R). }
clear s t I Run;intros s t g(C&N1&Ez&P1& (a&b&Sa&Db&Ba&Bb) &w&W&Wp)G Ne Run.
pose proof(YhtY s _ _ w n g W N1 G Ne)as Lt.
rewrite small_less in Lt by lia;apply N.ltb_lt in Lt.
pose proof(Yb0e s t w W Run)as Wt.
assert(Keep:forall key v,QaN.framed key(snd Yum)=true ->Ya s key v ->Ya t key v)by(intros key v K H0;exact(kept_word key _ s t v K Run H0)).
assert(Nt:Ya t(strlit "n")n)by(apply Keep;[vm_compute;reflexivity|exact N1]).
assert(Et:Ya t(strlit "esz")esz)by(apply Keep;[vm_compute;reflexivity|exact Ez]).
assert(Pt:Ya t(strlit "p")p)by(apply Keep;[vm_compute;reflexivity|exact P1]).
rewrite Yb0d in Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(v0' &out&V&SeqRun& ->);clear Run;cbn[eval]in V;injection V as<-.
destruct(seq_none _ _ _ _ SeqRun)as(mid&Pre&Tail).
change Yb0a with(YBt YQJ)in Pre.
assert(I0:Yhtm b w(set_var(strlit "left")(ValWord(n2w 0))s)).
{ split;[exact(YhtR s _ eq_refl eq_refl C)|split;[|split]].
- unfold fixed,Ya;rewrite !look;looks;auto.
- unfold Ya;rewrite look;looks;exact W.
- exists(n2w 0);split;[unfold Ya;rewrite look;looks;reflexivity|apply N.le_0_l]. }
pose proof(Yhtn _ _ b w ltac:(lia)I0 Pre)as(Cm& (_&_&Dm&_) &_).
assert(Sm:Ya mid(strlit "src")a).
{ refine(kept_word(strlit "src")(YBt YQJ)_ mid a _ Pre _);[vm_compute;reflexivity|unfold Ya;rewrite look;looks;exact Sa]. }
destruct(Yd3 _ _ _ _ _ _ Tail)as(tmp&e&Tmp&Swaps& ->).
change(FLOOKUP(locals mid)(strlit "src")=Some tmp)in Tmp;unfold Ya in Sm,Dm;rewrite Sm in Tmp;injection Tmp as<-.
destruct(seq_none _ _ _ _ Swaps)as(x1&A1&Q1);destruct(seq_none _ _ _ _ Q1)as(x2&A2&A3).
destruct(YF2 _ _ _ _ A1)as(y1&E1& ->).
change(FLOOKUP(locals(set_var(strlit "swap")(ValWord a)mid))(strlit "dst")=Some y1)in E1;rewrite look in E1;destruct(decide _)as[Bad|_]in E1;[discriminate Bad|].
rewrite Dm in E1;injection E1 as<-.
destruct(YF2 _ _ _ _ A2)as(y2&E2& ->).
change(FLOOKUP(locals(set_var(strlit "src")(ValWord b)(set_var(strlit "swap")(ValWord a)mid)))(strlit "swap")=Some y2)in E2;rewrite !look in E2.
destruct(decide _)as[Bad|_]in E2;[discriminate Bad|];destruct(decide _)as[_|Bad]in E2;[|exfalso;apply Bad;reflexivity];injection E2 as<-.
destruct(YF2 _ _ _ _ A3)as(y3&_& ->).
split;[apply Yhtk,Yhtk;exact(YhtR mid _ eq_refl eq_refl Cm)|].
split;[exact Nt|split;[exact Et|split;[exact Pt|split]]].
- exists b,a;unfold Ya;rewrite !Yhte by discriminate;rewrite !look;looks.
exact(conj eq_refl(conj eq_refl(conj Bb Ba))).
- exists(w*n2w 2)%w;split;[exact Wt|].
assert(V:w2n(w*n2w 2)%w=w2n w*2)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;change(w2n(n2w 2:word 64))with 2;lia).
rewrite V;lia.
Qed.
End Sort.
Lemma Yhtp {F}a b(s t:state 64 F)v:ordinary_with_bytes a=true ->evaluate(Seq a b,s)=(Some(panSem.Return v),t) ->exists u,evaluate(a,s)=(None,u) /\evaluate(b,u)=(Some(panSem.Return v),t).
Proof.
intros Ord Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(a,s))as[[r|]u]eqn:A in Run;[|exists u;exact(conj A Run)].
pose proof(YfU a Ord _ _ _ A)as X;injection Run as -> <-;exact(False_rect _ X).
Qed.
Lemma Yhtq {F}(s t:state 64 F)w v:Ya s(strlit "m")w ->evaluate(Yh guestFn_heap_release,s)=(Some(panSem.Return v),t) ->memory t=memory s/\globals t=globals s|+(strlit "heap_ptr",ValWord w).
Proof.
intros W R;unfold Yh in R;cbn[guestFn_heap_release body]in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
rewrite(evaluate_eqn(Assign _ _ _))in R;cbn[evaluate_body eval lookup_kvar]in R;unfold Ya in W;rewrite W in R.
destruct(is_valid_value _ _ _ _)in R;[|discriminate R];rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R.
destruct(_<=?_)in R;[injection R as _<-|discriminate R];split;reflexivity.
Qed.
Lemma Yhtr {F}(g:fmap decname(panSem.v 64))(s:state 64 F)q h:globals s=g ->Yn s h -> (g|+(strlit "heap_ptr",ValWord q))|+(strlit "heap_ptr",ValWord h)=g.
Proof.
intros<- H;apply fmap_eq_flookup;intros x;rewrite !FLOOKUP_UPDATE;unfold Yn in H.
destruct(decide _)as[<-|];[exact(eq_sym H)|reflexivity].
Qed.
  Theorem Yhts {F}(s t:state 64 F)p n esz h ret:mapped s ->Yn s h ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->Ya s(strlit "esz")esz ->0<w2n esz<=64 ->w2n n<=4294967296 ->w2n p+w2n n*w2n esz<=w2n h ->w2n h<=w2n Yy ->evaluate(Yh guestFn_sort_elems,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\memaddrs t=memaddrs s/\forall a,YhtQ p n esz h a ->memory t a=memory s a.
Proof.
intros M H P N1 Ez Esz Small Fit Lim Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Hl:w2n Yy=2952790016)by(vm_compute;reflexivity).
assert(Goal2:globals t=globals s/\forall a,YhtQ p n esz h a ->memory t a=memory s a);[|exact(conj(proj1 Goal2)(conj Dom(proj2 Goal2)))].
change(Yh guestFn_sort_elems)with(Seq(If(Cmp Lower(loc "n")(Const(n2w 2)))(panLang.Return(Const(n2w 0)))panLang.Skip) (DecCall(strlit "mark")One(strlit "heap_mark")[] (DecCall(strlit "aux")One(strlit "alloc")[Panop Mul[loc "n";loc "esz"]] (Dec(strlit "src")One(loc "p")(Dec(strlit "dst")One(loc "aux")(Dec(strlit "width")One(Const(n2w 1)) (Seq(YBt Yum) (Seq(If(Cmp NotEqual(loc "src")(loc "p"))(panLang.Call(Some(None,None))(strlit "memcpy")[loc "p";loc "src";Panop Mul[loc "n";loc "esz"]])panLang.Skip) (Seq(panLang.Call(Some(None,None))(strlit "heap_release")[loc "mark"])(panLang.Return(Const(n2w 0))))))))))))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If _ _ _,s))as[r0 u]eqn:First in Run.
rewrite evaluate_eqn in First;cbn[evaluate_body]in First.
destruct(eval s _)as[[[g]|vs|nm fs]|]in First;try(injection First as<- <-;discriminate Run).
destruct(negb _)in First.
{ destruct r0 as[r0|];[|exfalso;rewrite evaluate_eqn in First;cbn[evaluate_body]in First;destruct(eval s _)in First;[destruct(_<=?_)in First|];discriminate First].
injection Run as -> <-;pose proof(Ykz _ _ _ _ First)as E.
split;[exact(f_equal(@globals _ _)E)|intros a _;exact(f_equal(fun q:state 64 F=>memory q a)E)]. }
rewrite evaluate_eqn in First;cbn[evaluate_body]in First;injection First as<- <-.
destruct(YceZ s t _ h ret M H Run)as(b&fin&Mb&Lb&MG&Run1&Mt&Gt);clear Run.
pose proof(f_equal fst MG)as Me;pose proof(f_equal snd MG)as Gl;cbn[fst snd Yx]in Me,Gl.
assert(Get:forall k v,k<>strlit "mark" ->Ya s k v ->Ya b k v).
{ intros k v Ne V;unfold Ya;rewrite Lb,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact V]. }
assert(Mk:Ya b(strlit "mark")h)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;destruct(decide _);congruence).
pose proof(Get(strlit "p")p ltac:(discriminate)P)as Pb;pose proof(Get(strlit "n")n ltac:(discriminate)N1)as Nb;pose proof(Get(strlit "esz")esz ltac:(discriminate)Ez)as Eb.
destruct(Ybd _ _ _ _ _ _ _ _ Run1)as(vs1&bd&ls&rt&aux&z&u1&Args&Look&Al&Run2&Ef);clear Run1.
assert(Ev:forall x:state 64 F,Ya x(strlit "n")n ->Ya x(strlit "esz")esz ->eval x(Panop Mul[loc "n";loc "esz"])=Some(ValWord(n*esz)%w)).
{ intros x Nx Ex;unfold loc;cbn[eval extra.OPT_MMAP];unfold Ya in*;rewrite Nx,Ex;reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite(Ev b Nb Eb)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
assert(Ln:FLOOKUP ls(strlit "n")=Some(ValWord(n*esz)%w)).
{ unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _;reflexivity|discriminate Look]. }
destruct(Yd8(set_locals ls(dec_clock b))z(n*esz)%w aux(proj1 Mb)Ln Al)as(h' &H' &Grow&Hi& -> &Mz&Gz).
change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord h'))in H';rewrite Gl in H';unfold Yn in H;rewrite H in H';injection H' as<-.
change(memory z=memory b)in Mz;change(globals z=globals b|+(strlit "heap_ptr",ValWord(Yac h(n*esz)%w)))in Gz.
assert(Bytes:w2n(n*esz)%w=w2n n*w2n esz)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
specialize(Grow Lim);rewrite Bytes in Grow.
pose proof(YI _ _ _ _ Al Mb)as Mz'.
set(v0:=set_var(strlit "aux")(ValWord h)(set_locals(locals b)z))in*.
assert(Top:w2n h+w2n n*w2n esz<=2952790016)by lia.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(x1&w1&E1&Run3& ->);clear Run2.
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(x2&w2&E2&Run4& ->);clear Run3.
destruct(returned_decl _ _ _ _ _ _ _ Run4)as(x3&w3&E3&Run5& ->);clear Run4.
assert(V0:forall k v,k<>strlit "aux" ->Ya b k v ->Ya v0 k v).
{ intros k v Ne V;unfold Ya,v0;rewrite look;destruct(decide _);[congruence|exact V]. }
change(FLOOKUP(locals v0)(strlit "p")=Some x1)in E1;pose proof(V0(strlit "p")p ltac:(discriminate)Pb)as P0;unfold Ya in P0;rewrite P0 in E1;injection E1 as<-.
change(FLOOKUP(locals(set_var(strlit "src")(ValWord p)v0))(strlit "aux")=Some x2)in E2;unfold v0 in E2;rewrite !look in E2.
destruct(decide _)as[Bad|_]in E2;[discriminate Bad|];destruct(decide _)as[_|Bad]in E2;[|exfalso;apply Bad;reflexivity];injection E2 as<-.
cbn[eval]in E3;injection E3 as<-.
lazymatch type of Run5 with evaluate(_,?st)=_=>set(e:=st)in*end.
assert(C0:core v0 p n esz h v0)by(split;[exact Mz'|split;[reflexivity|split;[reflexivity|reflexivity]]]).
assert(I0:passes v0 p n esz h e).
{ split;[exact(YhtR v0 p n esz h v0 e eq_refl eq_refl C0)|].
assert(Ge:forall k v,k<>strlit "src" ->k<>strlit "dst" ->k<>strlit "width" ->Ya v0 k v ->Ya e k v).
{ intros k v K1 K2 K3 V;unfold Ya,e;rewrite !look;repeat(destruct(decide _);[congruence|]);exact V. }
pose proof(V0(strlit "n")n ltac:(discriminate)Nb)as N0;pose proof(V0(strlit "esz")esz ltac:(discriminate)Eb)as E0.
refine(conj(Ge(strlit "n")n ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)N0)(conj(Ge(strlit "esz")esz ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)E0) (conj(Ge(strlit "p")p ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)P0)(conj _ _)))).
- exists p,h;unfold Ya,e;split;[looks;reflexivity|split;[looks;reflexivity|split;[left;reflexivity|right;reflexivity]]].
- exists(n2w 1);unfold Ya,e;split;[looks;reflexivity|change(w2n(n2w 1:word 64))with 1;lia]. }
destruct(Yhtp(YBt Yum)_ _ _ _ ltac:(vm_compute;reflexivity)Run5)as(y1&Loop&Run6);clear Run5.
pose proof(Yhto v0 p n esz h Esz Small Fit Top _ _ I0 Loop)as(Cy&Ny&Ey&Py& (sa&da&Sy&_&Bs&_) &_).
assert(My:Ya y1(strlit "mark")h).
{ refine(kept_word(strlit "mark")(YBt Yum)e y1 h _ Loop _);[vm_compute;reflexivity|].
unfold Ya,e,v0;looks;exact Mk. }
lazymatch type of Run6 with evaluate(Seq ?a ?b,_)=_=>destruct(YaG a b _ _ _ eq_refl Run6)as(y2&Copy&Run7)end;clear Run6.
assert(C2:core v0 p n esz h y2/\locals y2=locals y1).
{ rewrite evaluate_eqn in Copy;cbn[evaluate_body]in Copy.
destruct(eval y1 _)as[[[g2]|vs|nm fs]|]in Copy;try discriminate Copy.
destruct(negb _)in Copy.
- refine(YhtS v0 p n esz h Esz Small Fit Top y1 y2(loc "p")(loc "src")(Panop Mul[loc "n";loc "esz"])p(n*esz)%w Cy Py(Ev y1 Ny Ey)_ Copy).
left;rewrite Bytes;lia.
- rewrite evaluate_eqn in Copy;cbn[evaluate_body]in Copy;injection Copy as<-;exact(conj Cy eq_refl). }
destruct C2 as(C2&L2).
lazymatch type of Run7 with evaluate(Seq ?a ?b,_)=_=>destruct(YaG a b _ _ _ eq_refl Run7)as(y3&Rel&Last)end;clear Run7.
destruct(call_none _ _ _ _ Rel)as(bd2&ls2&rt2&rv2&z2& (vs2&Args2&Look2&_) &Body2& ->).
assert(My2:Ya y2(strlit "mark")h)by(unfold Ya;rewrite L2;exact My).
cbn[extra.OPT_MMAP]in Args2;change(eval y2(loc "mark"))with(FLOOKUP(locals y2)(strlit "mark"))in Args2;unfold Ya in My2;rewrite My2 in Args2;injection Args2 as<-.
assert(Fr:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
destruct C2 as(M2&G2&D2&K2).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M2)Fr Look2)as ->.
assert(Lm:FLOOKUP ls2(strlit "m")=Some(ValWord h)).
{ unfold lookup_code in Look2;rewrite(proj1 M2),Fr in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- _;reflexivity|discriminate Look2]. }
destruct(Yhtq(set_locals ls2(dec_clock y2))z2 h _ Lm Body2)as(Mr&Gr).
change(memory z2=memory y2)in Mr;change(globals z2=globals y2|+(strlit "heap_ptr",ValWord h))in Gr.
pose proof(Ykz _ _ _ _ Last)as Fl.
pose proof(f_equal(@globals _ _)Fl)as Gw;pose proof(f_equal(@memory _ _)Fl)as Mw.
change(globals w3=globals z2)in Gw;change(memory w3=memory z2)in Mw.
rewrite Mt,Gt,Ef;split.
- change(globals w3=globals s);rewrite Gw,Gr,G2;change(globals z|+(strlit "heap_ptr",ValWord h)=globals s);rewrite Gz.
rewrite Gl;exact(Yhtr(globals s)s _ h eq_refl H).
- intros a A;change(memory w3 a=memory s a);rewrite Mw,Mr,(K2 a A);change(memory z a=memory s a);rewrite Mz,Me;reflexivity.
Qed.
End QcJQ.
Module QcJR.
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
Import QN QT QU Qaa Qbe Qf0 QaZ QZ Qae Qad QaQ Qau QZ7.
Import alignment.
Import Qat QcU Qfu Qa9.
Import Qkk QgU Qpa.
Import Qks.
Import QN QT QU QZ Qaa Qad QQ Qae Qab QgM Qjy QJ QaQ Qau Qvg QZU QFU Q0c Qth QZ7.
Import SourceSemantics.
Import extra.
Import Qks QFU Qjy QZU Qvg.
Import QgU.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QaEN QaEO QbX QtM.
Import QaM QaH QfF Qqb QtK QsF QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QCz QdO Qat QCf QeB QAW Qld QQ.
Import QcJM QcJI QwW.
Import Qth Qvg QFU QtM QcJO QsF Qks QZ7 Qau.
Import QcJP QcJQ.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAR).
Hypothesis Rd:Yqa X s1 hp acc rows R out Q.
Hypothesis Wc:YA3 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Local Abbreviation arrays:=(sortable s1 R out records zones).
Local Abbreviation clear_of:=(away s1 R out records zones).
  Definition spared(a:word 64):=w2n a+8<=w2n hp/\forall b n,arrays b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a.
Definition encoding(s:state 64 F):=mapped s/\be s=be s1/\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals s)k=FLOOKUP(globals s1)k) /\ (exists h,Yn s h/\w2n hp<=w2n h<=w2n Yy) /\forall a,spared a ->memory s a=memory s1 a.
Lemma Yhtt s:encoding s ->memaddrs s=memaddrs s1.
Proof. intros(M&_);rewrite(proj2 M),(proj2 M1);reflexivity. Qed.
Lemma Yhtu(s t:state 64 F):code t=code s ->Yj t=Yj s ->encoding s ->encoding t.
Proof.
intros C E(M&B&G& (h&H&Hh) &K);pose proof(f_equal(@memaddrs _ _)E)as Dm;pose proof(f_equal(@globals _ _)E)as Gl;pose proof(f_equal(@memory _ _)E)as Me;pose proof(f_equal(@be _ _)E)as Bm.
change(memaddrs t=memaddrs s)in Dm;change(globals t=globals s)in Gl;change(memory t=memory s)in Me;change(be t=be s)in Bm.
split;[split;[rewrite C;exact(proj1 M)|rewrite Dm;exact(proj2 M)]|split;[rewrite Bm;exact B|split;[rewrite Gl;exact G|split;[exists h;split;[unfold Yn;rewrite Gl;exact H|exact Hh]|rewrite Me;exact K]]]].
Qed.
Lemma Yhtv:encoding s1.
Proof.
pose proof(proj2(proj1 Rd))as(_&_&_&_&_&H&_&L).
split;[exact M1|split;[reflexivity|split;[reflexivity|split;[exists hp;split;[exact H|lia]|reflexivity]]]].
Qed.
Lemma Yhtw c k a:clear_of c k ->w2n c+k<=w2n hp ->YD c k a ->spared a.
Proof. intros A B C;split;[unfold YD in C;lia|intros b n S;specialize(A b n S);unfold YD,YU in*;lia]. Qed.
Lemma kept_region s c k a:encoding s ->clear_of c k ->w2n c+k<=w2n hp ->YD c k a ->memory s a=memory s1 a.
Proof. intros(_&_&_&_&K)A B C;exact(K a(Yhtw c k a A B C)). Qed.
Lemma Yhtx s c k off:encoding s ->clear_of c k ->w2n c+k<=w2n hp ->off+8<=k ->Yl s c off=Yl s1 c off.
Proof.
intros E A B O;refine(kept_region s c k _ E A B _);pose proof(w2n_lt hp).
unfold YD;rewrite Yq by lia;lia.
Qed.
Lemma Yhty s r c0:encoding s ->YaT s1 hp r ->(forall c k,YV r c k ->clear_of c k) ->Yhr s1(Yo r)(n2w(Yaw r)*n2w 8)%w c0 ->YaT s hp r/\YmE s(Yo r)c0.
Proof.
intros E Row A Own;pose proof E as(_&B&_).
assert(Same:forall c k a,YV r c k ->YD c k a ->memory s a=memory s1 a)by(intros c k a Seg C;exact(kept_region s c k a E(A c k Seg)(Yjz s1 hp r c k Row Seg)C)).
pose proof(Yfc s1 s hp r Row(Yhtt s E)B Same)as Rs.
split;[exact Rs|].
exact(YXk s hp r _ c0 eq_refl Rs(Y0q s1 s hp r _ c0 Row(Yhtt s E)Same Own)).
Qed.
  Lemma Yhtz s:encoding s ->exists h,Yn s h/\YcW s h acc parts records zones.
Proof.
intros E;pose proof E as(M&B&G& (h&H&Hh) &K);exists h;split;[exact H|].
pose proof Wc as(Cat&_).
refine(YqC s1 s hp h acc parts parts records zones Cat M1(Yhtt s E)B H(proj1 Hh)(or_introl eq_refl)(G(strlit "bal_accounts")ltac:(discriminate))_).
intros b n P a C;refine(kept_region s b n a E _ _ C).
- exact(YhtK X Y s1 hp acc rows R out Q parts records zones Rd Wc b n P).
- exact(proj2(proj2(Yon s1 hp acc parts records zones Cat b n P))).
Qed.
Lemma Yhu0 s:encoding s ->YmE s acc(YAc rows).
Proof.
intros E;pose proof E as(M&B&_).
pose proof(proj1(proj2 Rd))as(_&Base&AS);pose proof AS as AS0.
destruct(YGp _ _ _ _ _ AS0)as(ks&ns&ord&half&At).
pose proof Wc as(Cat&_);pose proof Cat as(_&_&_&_&Ix&_).
assert(Same:forall c k a,Yr5 acc ks ns ord(2*half)24 c k ->YD c k a ->memory s a=memory s1 a).
{ intros c k a Seg C;refine(kept_region s c k a E _ _ C).
- refine(YhtK X Y s1 hp acc rows R out Q parts records zones Rd Wc c k(or_introl _)).
exact(YhtE s1 hp acc parts _ _ _ ks ns ord half c k Ix At Seg).
- exact(proj1(proj2(proj2(YeM4 s1 hp acc _ _ ks ns ord half Base At c k Seg)))). }
assert(Sep:Yxb(YtK rows R(YzK X Q))acc 24 ks ns ord(2*half)).
{ destruct At as[(_&_&_&_&_&_&_&_&Sep)|(p&x&Sep&_)];exact Sep. }
pose proof(Y9j s1 s hp hp acc _ _ _ _ ks ns ord half At ltac:(lia)(Yhtt s E)B Same Sep(fun v H=>H))as At'.
exact(YeM2 s hp acc rows R(YzK X Q)(Y4Q s hp acc _ _ ks ns ord half At')).
Qed.
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Lemma Yhu1 s t key f v:encoding s ->Ya s(strlit "t")acc ->Ya s(strlit "key")key ->evaluate(YqM,s)=(Some(panSem.Return(panSem.RStruct[ValWord f;ValWord v])),t) ->Yj t=Yj s/\((f=n2w 0/\v=n2w 0) \/(f=n2w 1/\(exists r,rows v r) /\(exists q,Q v q) /\records v)).
Proof.
intros E T K Run;pose proof E as(M&_).
split;[exact(Ysl s t _(proj1 M)Run)|].
destruct(YHP s t _ Run)as[Miss|(st&val&_&_&Hit)].
{ left;injection Miss as -> ->;split;reflexivity. }
assert(Fv:f=n2w 1)by(injection Hit as ->_;reflexivity);subst f.
right;split;[reflexivity|].
pose proof(YJ0 s t acc key v _(proj1 M)T K(Yhu0 s E)Run)as Own.
split;[exact Own|split].
- destruct Own as(r&Hr);exact(read_total _ _ _ _ _(proj2(proj2 Rd))v r Hr).
- destruct(Yhtz s E)as(h&_& (_&_&_&_&Index&_)).
assert(Outer:YmE s acc(Ye3k s parts(fun _ ad=>records ad))).
{ destruct Index as[(ks&ns&ord&half&_&_&Empty&_)|(Owned&Rows)];[left;exact Empty|exact(YbnU s acc h 20 24 _ _ Owned Rows)]. }
exact(YJ0 s t acc key v _(proj1 M)T K Outer Run s(fun b len a _ _=>eq_refl)).
Qed.
Lemma Ydzq s t p r key f v:encoding s ->rows p r ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->evaluate(YqM,s)=(Some(panSem.Return(panSem.RStruct[ValWord f;ValWord v])),t) ->Yj t=Yj s/\((f=n2w 0/\v=n2w 0) \/(f=n2w 1/\R v 24)).
Proof.
intros E Hr T K Run;pose proof E as(M&_).
split;[exact(Ysl s t _(proj1 M)Run)|].
destruct(YHP s t _ Run)as[Miss|(st&val&_&_&Hit)].
{ left;injection Miss as -> ->;split;reflexivity. }
assert(Fv:f=n2w 1)by(injection Hit as ->_;reflexivity);subst f.
right;split;[reflexivity|].
destruct(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_&_& (B32&Row&_&Own) &_).
rewrite<-B32 in Own.
destruct(Yhty s r _ E Row(fun c k=>YhtN X Y s1 hp acc rows R out Q parts records zones Rd Wc p r c k Hr)Own)as(_&Outer).
exact(YJ0 s t(Yo r)key v _(proj1 M)T K Outer Run).
Qed.
End Encoding.
End QcJR.
Module QcJS.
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
Import QN QT QU Qa1 QaA Qbe Qf0 QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QU QQ Qab Qa1 Qax QgM Qjy QJ QaQ QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QiF QaC Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Import QcJI QeS QaC QwW Qbe Qr7.
  Fixpoint tame_dst(p:prog 64):bool:=match p with|Skip|StoreByte _ _|panLang.Return _|Call None _ _|Call(Some(None,None))_ _=>true|Assign Local k _=>negb(bool_decide(k=strlit "dst")) |Seq a b|If _ a b=>(tame_dst a&&tame_dst b)%bool|Dec k _ _ b|DecCall k _ _ _ b=>(negb(bool_decide(k=strlit "dst"))&&tame_dst b)%bool|_=>false end.
Definition Yhu2(known:mlstring->bool)f(args:list(exp 64)):bool:=match args with Var Local d::_=>(bool_decide(d=strlit "dst")&&known f)%bool|_=>false end.
  Fixpoint stores_dst(known:mlstring->bool)(p:prog 64):bool*bool:=match p with|StoreByte(Var Local k)_=>(bool_decide(k=strlit "dst"),true) |Seq a b=>let x:=stores_dst known a in let y:=stores_dst known b in((fst x||fst y)%bool,(snd x&&(fst x||snd y))%bool) |If _ a b=>let x:=stores_dst known a in let y:=stores_dst known b in((fst x&&fst y)%bool,(snd x&&snd y)%bool) |Dec _ _ _ b=>stores_dst known b|DecCall _ _ f args b=>if Yhu2 known f args then(true,true)else stores_dst known b|Call None f args=>(false,Yhu2 known f args) |Skip|StoreByte _ _|Assign _ _ _|Call(Some(None,None))_ _=>(false,true) |_=>(false,false)end.
Definition in_domain(w:word 64):=ordinaryDomain(byte_align w).
Local Opaque ordinaryDomain.
Definition Yhu3 {F}(known:mlstring->bool):=forall f,known f=true ->exists rest body rt,FLOOKUP Yi f=Some((strlit "dst",One)::rest,(body,rt)) /\~List.In(strlit "dst")(List.map fst rest) /\ forall(s t:state 64 F)w v,mapped s ->Ya s(strlit "dst")w ->evaluate(body,s)=(Some(panSem.Return v),t) ->in_domain w.
Lemma Yhu4 {A}(k:mlstring)(v:A)(rest:list(mlstring*A)):~List.In k(List.map fst rest) ->FLOOKUP(FEMPTY|++((k,v)::rest))k=Some v.
Proof.
intros Away;change(FEMPTY|++((k,v)::rest))with((FEMPTY|+(k,v))|++rest).
assert(G:forall(l:list(mlstring*A))m,~List.In k(List.map fst l) ->FLOOKUP(m|++l)k=FLOOKUP m k).
{ induction l as[|[a b]l IH];intros m No;[reflexivity|].
change(m|++((a,b)::l))with((m|+(a,b))|++l);rewrite IH by(intros X;apply No;right;exact X).
rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[exfalso;apply No;left;reflexivity|reflexivity]. }
rewrite G by exact Away;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma zip_names {A B C}(k:A)(ps:list(A*B))(vs:list C):List.In k(List.map fst(list.ZIP(list.MAP fst ps,vs))) ->List.In k(List.map fst ps).
Proof.
revert vs;induction ps as[|[a b]ps IH];intros[|v vs]H;cbn in*;try contradiction.
destruct H as[H|H];[left;exact H|right;exact(IH vs H)].
Qed.
Lemma known_call {F}known(s:state 64 F)f args vs b ls rt w:@Yhu3 F known ->Yhu2 known f args=true ->mapped s ->Ya s(strlit "dst")w ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->forall z v,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->in_domain w.
Proof.
intros K B M D Args Look z v Run;destruct args as[|a more];[discriminate B|].
destruct a;try discriminate B;lazymatch type of B with Yhu2 _ _(Var ?sc _::_)=_=>destruct sc;try discriminate B end.
lazymatch type of B with Yhu2 _ _(Var _ ?d::_)=_=>rename d into d0 end.
cbn[Yhu2]in B;apply Bool.andb_true_iff in B as(Dd&Kf);apply bool_decide_spec in Dd;subst d0.
destruct(K f Kf)as(rest&body&r2&Fn&Away&Sem).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in D;rewrite D in Args;destruct(extra.OPT_MMAP(eval s)more)as[vals|]in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
apply(Sem(set_locals(FEMPTY|++ ((strlit "dst",ValWord w)::list.ZIP(list.MAP fst rest,vals)))(dec_clock s))z w v M);[|exact Run].
unfold Ya;cbn[set_locals locals];apply Yhu4;intros X;exact(Away(zip_names _ _ _ X)).
Qed.
Lemma Yhu5 {F}known:@Yhu3 F known ->forall p,tame_dst p=true ->forall(s t:state 64 F)r w,evaluate(p,s)=(r,t) ->mapped s ->Ya s(strlit "dst")w -> (r=None ->Ya t(strlit "dst")w/\(fst(stores_dst known p)=true ->in_domain w)) /\(forall v,r=Some(panSem.Return v) ->snd(stores_dst known p)=true ->in_domain w).
Proof.
intros K;induction p;try rename s into shp;intros Tame s t r w Run M D;try discriminate Tame.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<- <-;split;[intros _;split;[exact D|discriminate]|discriminate].
- rename m into k;cbn[tame_dst]in Tame;apply Bool.andb_true_iff in Tame as(Nk&Tame);apply Bool.negb_true_iff,not_true_iff_false in Nk.
assert(Ne:k<>strlit "dst")by(intros E;apply Nk;apply bool_decide_spec;exact E);cbn[stores_dst].
split.
+intros ->;destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&_&Sub& ->).
destruct(IHp Tame _ _ _ w Sub M ltac:(unfold Ya;rewrite Yke by congruence;exact D))as(N&_).
destruct(N eq_refl)as(Du&Hit);split;[apply YcJ;[congruence|exact Du]|exact Hit].
+intros v0 ->;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&_&Sub& ->).
exact(proj2(IHp Tame _ _ _ w Sub M ltac:(unfold Ya;rewrite Yke by congruence;exact D))v0 eq_refl).
-   destruct v;[|discriminate Tame];cbn[tame_dst]in Tame;apply Bool.negb_true_iff,not_true_iff_false in Tame.
assert(Ne:m<>strlit "dst")by(intros E;apply Tame;apply bool_decide_spec;exact E).
split;[intros ->|intros v0 ->].
+destruct(YF2 _ _ _ _ Run)as(v&_& ->);split;[unfold Ya;rewrite Yke by congruence;exact D|discriminate].
+rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)in Run;[destruct(is_valid_value _ _ _ _)in Run|];discriminate Run.
-   rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[ad]|vs|nm fs]|]eqn:Ea in Run;try(injection Run as<- <-;split;[discriminate|intros v0 Bad;discriminate Bad]).
destruct(eval s e0)as[[[val]|vs|nm fs]|]in Run;try(injection Run as<- <-;split;[discriminate|intros v0 Bad;discriminate Bad]).
unfold mem_store_byte in Run.
destruct(memory s(byte_align ad))as[cell]in Run.
destruct(classical_dec _)as[Dom|No]in Run;injection Run as<- <-;[|split;[discriminate|intros v0 Bad;discriminate Bad]].
split;[intros _;split;[exact D|]|intros v0 Bad;discriminate Bad].
cbn[stores_dst];destruct e;try(cbn[fst];discriminate);destruct v;try(cbn[fst];discriminate).
intros Eq;cbn[fst]in Eq;apply bool_decide_spec in Eq;subst m.
cbn[eval]in Ea;unfold Ya in D;rewrite D in Ea;injection Ea as<-.
unfold in_domain;rewrite<-(proj2 M);exact Dom.
-   cbn[tame_dst]in Tame;apply Bool.andb_true_iff in Tame as(T1&T2);cbn[stores_dst fst snd].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s))as[[r1|]u]eqn:R1 in Run.
+injection Run as<- <-;split;[discriminate|intros v0[= ->]Hit;apply Bool.andb_true_iff in Hit as(H1&_)].
exact(proj2(IHp1 T1 _ _ _ w R1 M D)v0 eq_refl H1).
+destruct(proj1(IHp1 T1 _ _ _ w R1 M D)eq_refl)as(Du&Hit1).
destruct(IHp2 T2 _ _ _ w Run(YI _ _ _ _ R1 M)Du)as(N&Rt);split.
*intros E;destruct(N E)as(Dt&Hit2);split;[exact Dt|intros Hh;apply Bool.orb_true_iff in Hh as[Hh|Hh];auto].
*intros v0 E Hh;apply Bool.andb_true_iff in Hh as(_&Hh);apply Bool.orb_true_iff in Hh as[Hh|Hh];[exact(Hit1 Hh)|exact(Rt v0 E Hh)].
-   cbn[tame_dst]in Tame;apply Bool.andb_true_iff in Tame as(T1&T2);cbn[stores_dst fst snd].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[g]|vs|nm fs]|]in Run;try(injection Run as<- <-;split;[discriminate|intros v0 Bad;discriminate Bad]).
destruct(negb _)in Run;[destruct(IHp1 T1 _ _ _ w Run M D)as(N&Rt)|destruct(IHp2 T2 _ _ _ w Run M D)as(N&Rt)]; (split;[intros E;destruct(N E)as(Dt&Hh);split;[exact Dt|intros B;apply Bool.andb_true_iff in B as(B1&B2);auto]|intros v0 E B;apply Bool.andb_true_iff in B as(B1&B2);eauto]).
-   destruct o as[[[kd|][hd|]]|];try discriminate Tame.
+split.
*intros ->;destruct(call_none _ _ _ _ Run)as(b&ls&rt&v&z&_&_& ->);split;[exact D|discriminate].
*intros v0 ->;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&u&_&_&_&Bad&_);discriminate Bad.
+cbn[stores_dst fst snd];split;[intros ->|intros v0 ->Hit].
*exfalso;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(extra.OPT_MMAP _ _)in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]in Run;[|discriminate Run];destruct(clock s=?0)in Run;[discriminate Run|].
destruct(fix_clock _ _)as[[[]|]z]in Run;try discriminate Run;destruct(negb _)in Run;discriminate Run.
*rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look in Run;[|discriminate Run];destruct(clock s=?0)in Run;[discriminate Run|].
rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[[]|]z]eqn:Sub in Run;try discriminate Run.
exact(known_call known s _ _ vs b ls rt w K Hit M D Args Look z _ Sub).
-   rename m into k;cbn[tame_dst]in Tame;apply Bool.andb_true_iff in Tame as(Nk&Tame);apply Bool.negb_true_iff,not_true_iff_false in Nk.
assert(Ne:k<>strlit "dst")by(intros E;apply Nk;apply bool_decide_spec;exact E);cbn[stores_dst].
split.
+intros ->;destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&Args&Look&Call1&Sub& ->).
destruct(IHp Tame _ _ _ w Sub(YI _ _ _ _ Call1 M)ltac:(unfold Ya;rewrite Yke by congruence;exact D))as(N&_).
destruct(N eq_refl)as(Du&Hit);split;[apply YcJ;[congruence|exact Du]|].
destruct(Yhu2 _ _ _)eqn:Dc;[intros _;exact(known_call known s _ _ vs b ls rt w K Dc M D Args Look z _ Call1)|exact Hit].
+intros v0 ->;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&Args&Look&Call1&Sub& ->).
destruct(Yhu2 _ _ _)eqn:Dc;[intros _;exact(known_call known s _ _ vs b ls rt w K Dc M D Args Look z _ Call1)|].
exact(proj2(IHp Tame _ _ _ w Sub(YI _ _ _ _ Call1 M)ltac:(unfold Ya;rewrite Yke by congruence;exact D))v0 eq_refl).
-   rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;split;[intros ->;destruct(eval s e)in Run;[destruct(_<=? _)in Run|];discriminate Run|cbn[stores_dst snd];discriminate].
Qed.
End QcJS.
Module QcJT.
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
Import QN QT QU QaB Qbe Qf0 Qae Qad QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QU Qad QQ Qae Qab Qax QaB QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import QaB.
Import QiF Qa7 Qap QgI QdH QcJS QcJQ Qaj Qak Qic QJ Qjy Qr7 Qbe Qeu Qa7x QaSX Q3O Qa7u Qb1S Qgh Qsq Q8l Qfj Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi ordinaryDomain.
  Definition Yhu6(f:mlstring):=bool_decide(f=strlit "rlp_write_header").
Definition Yhu7(f:mlstring):=bool_decide(f=strlit "rlp_encode_bytes").
Definition nothing_known(f:mlstring):=false.
Lemma Yhu8 {F}:@Yhu3 F nothing_known.
Proof. intros f Bad;discriminate Bad. Qed.
Lemma Yhu9 {F}g rest body rt known:FLOOKUP Yi g=Some((strlit "dst",One)::rest,(body,rt)) ->~List.In(strlit "dst")(List.map fst rest) -> @Yhu3 F known ->tame_dst body=true ->snd(stores_dst known body)=true ->@Yhu3 F(fun f=>bool_decide(f=g)).
Proof.
intros Fn Away K Tame Hit f E;apply bool_decide_spec in E;subst f.
exists rest,body,rt;split;[exact Fn|split;[exact Away|]].
intros s t w v M D Run;exact(proj2(Yhu5 known K body Tame s t _ w Run M D)v eq_refl Hit).
Qed.
Lemma YaZO {F}:@Yhu3 F Yhu6.
Proof.
refine(Yhu9(strlit "rlp_write_header")[(strlit "base",One);(strlit "n",One)](Yh guestFn_rlp_write_header)One nothing_known _ _ Yhu8 _ _).
2:{ intros[H|[H|H]];[discriminate H|discriminate H|exact H]. }
all:vm_compute;reflexivity.
Qed.
Lemma YhuA {F}:@Yhu3 F Yhu7.
Proof.
refine(Yhu9(strlit "rlp_encode_bytes")[(strlit "src",One);(strlit "n",One)](Yh guestFn_rlp_encode_bytes)One Yhu6 _ _ YaZO _ _).
2:{ intros[H|[H|H]];[discriminate H|discriminate H|exact H]. }
all:vm_compute;reflexivity.
Qed.
Lemma YhuB {F}known body(s t:state 64 F)w v:@Yhu3 F known ->tame_dst body=true ->snd(stores_dst known body)=true ->mapped s ->Ya s(strlit "dst")w ->evaluate(body,s)=(Some(panSem.Return v),t) ->w2n w<heapEnd.
Proof.
intros K Tame Hit M D Run;pose proof(proj2(Yhu5 known K body Tame s t _ w Run M D)v eq_refl Hit)as Dom.
exact(proj2(Ya25 w Dom)).
Qed.
Definition YhuC {F}(s t:state 64 F)(d:word 64)(v:panSem.v 64):=exists w,v=ValWord w/\1<=w2n w/\w2n d+w2n w<=heapEnd+31/\w2n d<heapEnd/\globals t=globals s/\ forall a,w2n a+8<=w2n d ->memory t a=memory s a.
Definition near(d:word 64):=w2n d<=heapEnd+4096.
Lemma YhuD:heapEnd=33806089704.
Proof. vm_compute;reflexivity. Qed.
Lemma YhuE {F}(s t:state 64 F)d ret:near d ->w2n d<heapEnd ->YbEE s t d ret ->YhuC s t d ret.
Proof.
intros Nr In(n& (N1&N9) & -> &G&K);exists(n2w n);rewrite YhuD in*.
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
split;[reflexivity|split;[lia|split;[lia|split;[exact In|split;[exact G|intros a A;apply K;left;exact A]]]]].
Qed.
Theorem YhuF {F}(s t:state 64 F)d w ret:mapped s ->Ya s(strlit "dst")d ->Ya s(strlit "w")w ->near d ->evaluate(Yh guestFn_rlp_encode_word,s)=(Some(panSem.Return ret),t) ->YhuC s t d ret.
Proof.
intros M D W Nr Run;apply(YhuE s t d ret Nr).
- refine(YhuB nothing_known(Yh guestFn_rlp_encode_word)s t d ret Yhu8 _ _ M D Run);vm_compute;reflexivity.
- refine(YbEM s t d w ret(proj1 M)D W _ Run);unfold near in Nr;rewrite YhuD in Nr;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem YhuG {F}(s t:state 64 F)d n ret:mapped s ->Ya s(strlit "dst")d ->Ya s(strlit "payload_len")n ->near d ->evaluate(Yh guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->YhuC s t d ret.
Proof.
intros M D W Nr Run;apply(YhuE s t d ret Nr).
- refine(YhuB Yhu6(Yh guestFn_rlp_encode_list_header)s t d ret YaZO _ _ M D Run);vm_compute;reflexivity.
- refine(Yeet s t d n ret(proj1 M)D W _ Run);unfold near in Nr;rewrite YhuD in Nr;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem YhuH {F}(s t:state 64 F)d n ret:mapped s ->Ya s(strlit "dst")d ->Ya s(strlit "n")n ->near d ->evaluate(Yh guestFn_rlp_encode_bytes,s)=(Some(panSem.Return ret),t) ->YhuC s t d ret.
Proof.
intros M D W Nr Run.
assert(In:w2n d<heapEnd)by(refine(YhuB Yhu6(Yh guestFn_rlp_encode_bytes)s t d ret YaZO _ _ M D Run);vm_compute;reflexivity).
destruct(YbHq s t d n ret M D W ltac:(unfold near in Nr;rewrite YhuD in Nr;change(dimword 64)with 18446744073709551616;lia)Run)as(k&K1&End& -> &G&K);unfold YbHn in End;exists(n2w k);rewrite YhuD in*.
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
split;[reflexivity|split;[lia|split;[lia|split;[exact In|split;[exact G|intros a A;apply K;left;exact A]]]]].
Qed.
  Theorem YhuI {F}(s t:state 64 F)d n ret:mapped s ->Ya s(strlit "dst")d ->Ya s(strlit "n")n ->near d ->evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->w2n d+w2n n<=N.max(w2n d)(heapEnd+31) /\globals t=globals s/\forall a,w2n a+8<=w2n d ->memory t a=memory s a.
Proof.
intros M D W Nr Run;unfold near in Nr.
pose proof(YbHV s t d n ret M D W ltac:(unfold YZT;rewrite YhuD in*;change(dimword 64)with 18446744073709551616;lia)Run)as End;unfold YZT in End.
split;[exact End|split;[exact(YOW s t _(proj1 M)Run)|]].
pose proof(YYC s t d(w2n n)ret D ltac:(rewrite n2w_w2n;exact W)ltac:(rewrite YhuD in*;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite YhuD in*;change(dimword 64)with 18446744073709551616;lia)Run)as K.
intros a A;apply K;left;exact A.
Qed.
Lemma YhuJ {F}(s t:state 64 F)n ret:mapped s ->Ya s(strlit "payload_len")n ->evaluate(Yh guestFn_rlp_list_header_len,s)=(Some(panSem.Return ret),t) ->exists w,ret=ValWord w/\w2n w<=9.
Proof.
intros M W Run;pose proof(YbHZ s t n ret(proj1 M)W Run)as ->;exists(n2w(YkZ n));split;[reflexivity|].
assert(B:YkZ n<=9)by(unfold YkZ;destruct(word_cmp _ _ _);[lia|pose proof(YbHe 8 n);lia]).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);exact B.
Qed.
  Theorem YhuK {F}(s t:state 64 F)d x h ret:mapped s ->Ya s(strlit "dst")d ->FLOOKUP(locals s)(strlit "v")=Some x ->near d ->Yn s h ->w2n h<=w2n Yy ->evaluate(Yh guestFn_rlp_put_u256,s)=(Some(panSem.Return ret),t) ->exists w,ret=ValWord w/\1<=w2n w/\w2n d+w2n w<=heapEnd+31/\w2n d<heapEnd/\globals t=globals s/\ forall a,w2n a+8<=w2n d ->w2n a+8<=w2n h ->memory t a=memory s a.
Proof.
intros M D V Nr H Lim Run.
assert(In:w2n d<heapEnd)by(refine(YhuB Yhu7(Yh guestFn_rlp_put_u256)s t d ret YhuA _ _ M D Run);vm_compute;reflexivity).
assert(Hl:w2n Yy=2952790016)by(vm_compute;reflexivity).
change(Yh guestFn_rlp_put_u256)with(DecCall(strlit "mark")One(strlit "heap_mark")[](DecCall(strlit "tmp")One(strlit "alloc")[Const(n2w 32)] (DecCall(strlit "n")One(strlit "u256_to_be_min")[Var Local(strlit "v");Var Local(strlit "tmp")] (DecCall(strlit "w")One(strlit "rlp_encode_bytes")[Var Local(strlit "dst");Var Local(strlit "tmp");Var Local(strlit "n")] (Seq(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])(panLang.Return(Var Local(strlit "w"))))))):prog 64)in Run.
destruct(YceZ s t _ h ret M H Run)as(b&fin&Mb&Lb&MG&Run1&Mt&Gt);clear Run.
pose proof(f_equal fst MG)as Me;pose proof(f_equal snd MG)as Gl;cbn[fst snd Yx]in Me,Gl.
assert(Db:FLOOKUP(locals b)(strlit "dst")=Some(ValWord d) /\FLOOKUP(locals b)(strlit "v")=Some x/\FLOOKUP(locals b)(strlit "mark")=Some(ValWord h)).
{ rewrite Lb,!FLOOKUP_UPDATE;repeat(let E:=fresh in destruct(decide _)as[E|E];[try discriminate E|try(exfalso;apply E;reflexivity)];clear E);auto. }
destruct Db as(Db&Vb&Kb).
destruct(Ybd _ _ _ _ _ _ _ _ Run1)as(vs1&bd&ls&rt&aux&z&u1&Args&Look&Al&Run2&Ef);clear Run1.
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
assert(Ln:FLOOKUP ls(strlit "n")=Some(ValWord(n2w 32))).
{ unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _;reflexivity|discriminate Look]. }
destruct(Yd8(set_locals ls(dec_clock b))z(n2w 32)aux(proj1 Mb)Ln Al)as(h' &H' &Grow&Hi& -> &Mz&Gz).
change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord h'))in H';rewrite Gl in H';unfold Yn in H;rewrite H in H';injection H' as<-.
change(memory z=memory b)in Mz;change(globals z=globals b|+(strlit "heap_ptr",ValWord(Yac h(n2w 32))))in Gz.
specialize(Grow Lim);change(w2n(n2w 32:word 64))with 32 in Grow.
pose proof(YI _ _ _ _ Al Mb)as Mz'.
set(sa:=set_var(strlit "tmp")(ValWord h)(set_locals(locals b)z))in*.
assert(Msa:mapped sa)by exact Mz'.
assert(Ta:FLOOKUP(locals sa)(strlit "tmp")=Some(ValWord h) /\FLOOKUP(locals sa)(strlit "dst")=Some(ValWord d) /\FLOOKUP(locals sa)(strlit "v")=Some x/\FLOOKUP(locals sa)(strlit "mark")=Some(ValWord h)).
{ unfold sa;looks;exact(conj eq_refl(conj Db(conj Vb Kb))). }
destruct Ta as(Ta&Da&Va&Ka).
assert(Ma:memory sa=memory s)by exact(eq_trans Mz Me).
assert(Ga:globals sa=globals s|+(strlit "heap_ptr",ValWord(Yac h(n2w 32))))by(rewrite<-Gl;exact Gz).
clearbody sa.
destruct(Ybd _ _ _ _ _ _ _ _ Run2)as(vs2&bd2&ls2&rt2&nn&z2&u2&Args2&Look2&Sc&Run3&Ef2);clear Run2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Va,Ta in Args2;injection Args2 as<-.
assert(Fs:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Msa)Fs Look2)as ->.
assert(Lo:FLOOKUP ls2(strlit "out")=Some(ValWord h)).
{ unfold lookup_code in Look2;rewrite(proj1 Msa),Fs in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- _;reflexivity|discriminate Look2]. }
destruct(YbEj(set_locals ls2(dec_clock sa))z2 h nn(proj1 Msa)Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Sc)as(len& -> &Len&Gs&Ks).
change(globals z2=globals sa)in Gs.
pose proof(YI _ _ _ _ Sc Msa)as Mz2.
set(sb:=set_var(strlit "n")(ValWord len)(set_locals(locals sa)z2))in*.
assert(Tb:FLOOKUP(locals sb)(strlit "tmp")=Some(ValWord h) /\FLOOKUP(locals sb)(strlit "dst")=Some(ValWord d) /\FLOOKUP(locals sb)(strlit "n")=Some(ValWord len) /\FLOOKUP(locals sb)(strlit "mark")=Some(ValWord h)).
{ unfold sb;looks;exact(conj Ta(conj Da(conj eq_refl Ka))). }
destruct Tb as(Tb&Dd&Nb&Kb2).
assert(Msb:mapped sb)by exact Mz2.
assert(Keepb:forall a,w2n a+8<=w2n h ->memory sb a=memory s a)by(intros a A;change(memory z2 a=memory s a);rewrite<-Ma;exact(Ks a(or_introl A))).
assert(Gb:globals sb=globals sa)by exact Gs.
clearbody sb.
destruct(Ybd _ _ _ _ _ _ _ _ Run3)as(vs3&bd3&ls3&rt3&rr&z3&u3&Args3&Look3&By&Run4&Ef3);clear Run3.
cbn[extra.OPT_MMAP eval]in Args3;rewrite Dd,Tb,Nb in Args3;injection Args3 as<-.
assert(Fb:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Msb)Fb Look3)as ->.
assert(L3:FLOOKUP ls3(strlit "dst")=Some(ValWord d) /\FLOOKUP ls3(strlit "n")=Some(ValWord len)).
{ unfold lookup_code in Look3;rewrite(proj1 Msb),Fb in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- _;split;reflexivity|discriminate Look3]. }
destruct(YhuH(set_locals ls3(dec_clock sb))z3 d len rr Msb(proj1 L3)(proj2 L3)Nr By)as(w& -> &W1&End&_&G3&K3).
change(globals z3=globals sb)in G3.
pose proof(YI _ _ _ _ By Msb)as Mz3.
set(sc:=set_var(strlit "w")(ValWord w)(set_locals(locals sb)z3))in*.
assert(Kc:FLOOKUP(locals sc)(strlit "mark")=Some(ValWord h) /\FLOOKUP(locals sc)(strlit "w")=Some(ValWord w))by(unfold sc;looks;exact(conj Kb2 eq_refl)).
lazymatch type of Run4 with evaluate(Seq ?a ?b,_)=_=>destruct(YaG a b _ _ _ eq_refl Run4)as(y3&Rel&Last)end;clear Run4.
destruct(call_none _ _ _ _ Rel)as(bd4&ls4&rt4&rv4&z4& (vs4&Args4&Look4&_) &Body4& ->).
cbn[extra.OPT_MMAP eval]in Args4;rewrite(proj1 Kc)in Args4;injection Args4 as<-.
assert(Fr:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mz3)Fr Look4)as ->.
assert(Lm:FLOOKUP ls4(strlit "m")=Some(ValWord h)).
{ unfold lookup_code in Look4;change(code sc)with(code z3)in Look4;rewrite(proj1 Mz3),Fr in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- _;reflexivity|discriminate Look4]. }
destruct(Yhtq(set_locals ls4(dec_clock sc))z4 h _ Lm Body4)as(Mr&Gr).
change(memory z4=memory z3)in Mr;change(globals z4=globals z3|+(strlit "heap_ptr",ValWord h))in Gr.
pose proof(QtM.YeM1 _ _ _ _ Last)as Er;cbn[eval]in Er.
change(FLOOKUP(locals sc)(strlit "w")=Some ret)in Er;rewrite(proj2 Kc)in Er;injection Er as<-.
pose proof(Ykz _ _ _ _ Last)as Fl;pose proof(f_equal(@globals _ _)Fl)as Gw;pose proof(f_equal(@memory _ _)Fl)as Mw.
change(globals u3=globals z4)in Gw;change(memory u3=memory z4)in Mw.
exists w;split;[reflexivity|split;[exact W1|split;[exact End|split;[exact In|split]]]].
- rewrite Gt,Ef,Ef2,Ef3;change(globals u3=globals s);rewrite Gw,Gr,G3,Gb,Ga;exact(Yhtr(globals s)s _ h eq_refl H).
- intros a A Ah;rewrite Mt,Ef,Ef2,Ef3;change(memory u3 a=memory s a);rewrite Mw,Mr,(K3 a A);exact(Keepb a Ah).
Qed.
End QcJT.
Module QcJU.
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
Import QN QT Qa1 Qbe Qf0 QZ Qae Qad QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QZ Qad QQ Qae Qab Qa1 Qax QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QiF QaC Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX QtM.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO Qat QCf QAW QQ.
Import QcJM QcJI QeS QaC QwW QBk QcJL.
Import QtM QZ7.
Import QcJQ QcJR Qic QoD Qd0 Qax.
  Inductive cls:=Hi(k:N)|Dst|Acct|Stor|Reads|Lst(w:N)|Dat(x:mlstring)(w:N)|Cnt(x:mlstring)(w:N)|Step(x:mlstring)|Got|GotAcct|Keys(w:N)|Under(x:mlstring)|Mark|Small.
Definition env:=list(mlstring*cls).
Definition mentions(c:cls):=match c with Dat x _|Cnt x _|Step x|Under x=>Some x|_=>None end.
Definition clean x c:=match mentions c with Some y=>negb(bool_decide(y=x))|None=>true end.
Definition drop x(E:env):env:=List.filter(fun yc=>negb(bool_decide(fst yc=x))&&clean x(snd yc))%bool E.
Definition high c:=match c with Hi k=>Some k|Dst=>Some 64|_=>None end.
Definition YhuL(c d:cls):bool:=match c,d with|Hi a,Hi b=>a<=?b|Dst,Dst|Acct,Acct|Stor,Stor|Reads,Reads|Got,Got|GotAcct,GotAcct|Mark,Mark|Small,Small=>true|Lst a,Lst b|Keys a,Keys b=>a=?b|Dat x a,Dat y b|Cnt x a,Cnt y b=>bool_decide(x=y)&&(a=?b) |Step x,Step y|Under x,Under y=>bool_decide(x=y)|_,_=>false end.
Definition withinb(I E:env):bool:=forallb(fun xd=>existsb(fun yc=>bool_decide(fst yc=fst xd)&&YhuL(snd yc)(snd xd))E)I.
Fixpoint seek x(E:env):option cls:=match E with[]=>None|(y,c)::E=>if bool_decide(y=x)then Some c else seek x E end.
Lemma YhuM x E c:seek x E=Some c ->List.In(x,c)E.
Proof.
induction E as[|[y d]E IH];cbn[seek];[discriminate|].
destruct(bool_decide(y=x))eqn:B;[apply bool_decide_spec in B;subst y;intros[= ->];left;reflexivity|intros H;right;exact(IH H)].
Qed.
Definition unkeyed(E:env):env:=List.filter(fun yc=>match snd yc with Keys _=>false|_=>true end)E.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAR).
Hypothesis Rd:Yqa X s1 hp acc rows R out Q.
Hypothesis Wc:YA3 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Definition account p:=records p/\(exists r,rows p r) /\exists q,Q p q.
Definition YhuN w l:=(exists ad kind,records ad/\Yl s1 ad(Yvu kind)=Word l/\w=YtM kind) \/(R l 24/\w=40).
Definition den(L:fmap decname(panSem.v 64))(h:word 64)(c:cls)(v:panSem.v 64):Prop:=match c with|Hi k=>exists d,v=ValWord d/\w2n hp<=w2n d<=heapEnd+k|Dst=>v=ValWord d0/\w2n hp<=w2n d0<=heapEnd+64|Acct=>exists d,v=ValWord d/\(d=n2w 0 \/account d) |Stor=>exists p r,rows p r/\v=ValWord(Yo r) |Reads=>exists p q,Q p q/\v=ValWord(Yo q) |Lst w=>exists l,v=ValWord l/\(l=n2w 0 \/YhuN w l) |Dat x w=>exists l b,FLOOKUP L x=Some(ValWord l) /\YhuN w l/\v=ValWord b/\Yl s1 l 0=Word b|Cnt x w=>exists l b,FLOOKUP L x=Some(ValWord l) /\YhuN w l/\v=ValWord b/\Yl s1 l 8=Word b|Step x=>exists d w,FLOOKUP L x=Some(ValWord d) /\v=ValWord w/\w2n hp<=w2n d/\w2n d+w2n w<=heapEnd+31|Got=>exists f l,v=panSem.RStruct[ValWord f;ValWord l] /\(l=n2w 0 \/R l 24) |GotAcct=>exists f l,v=panSem.RStruct[ValWord f;ValWord l] /\(l=n2w 0 \/account l) |Keys w=>exists o n,v=panSem.RStruct[ValWord o;ValWord n] /\w2n hp<=w2n o/\w2n o+w2n n*w<=w2n h|Under x=>exists o n k,FLOOKUP L x=Some(panSem.RStruct[ValWord o;ValWord n]) /\v=ValWord k/\w2n k<=w2n n|Mark=>exists m,v=ValWord m/\w2n hp<=w2n m<=w2n Yy|Small=>exists w,v=ValWord w/\w2n w<=9 end.
Definition holds(E:env)L h:=forall x c,List.In(x,c)E ->exists v,FLOOKUP L x=Some v/\den L h c v.
Lemma YhuO L L' h h' c v:(forall y,mentions c=Some y ->FLOOKUP L' y=FLOOKUP L y) ->w2n h<=w2n h' ->den L h c v ->den L' h' c v.
Proof.
intros Same Le;destruct c;cbn[den];try(intros D;exact D).
- intros(l&b&Lx&Rest);exists l,b;rewrite(Same _ eq_refl);exact(conj Lx Rest).
- intros(l&b&Lx&Rest);exists l,b;rewrite(Same _ eq_refl);exact(conj Lx Rest).
- intros(l&b&Lx&Rest);exists l,b;rewrite(Same _ eq_refl);exact(conj Lx Rest).
- intros(o&n&V&A&B);exists o,n;split;[exact V|lia].
- intros(o&n&k&Lx&Rest);exists o,n,k;rewrite(Same _ eq_refl);exact(conj Lx Rest).
Qed.
Lemma YhuP E x L L' h h':(forall y,y<>x ->FLOOKUP L' y=FLOOKUP L y) ->w2n h<=w2n h' ->holds E L h ->holds(drop x E)L' h'.
Proof.
intros Same Le H y c In;unfold drop in In;apply List.filter_In in In as(In&Ok);apply Bool.andb_true_iff in Ok as(Ne&Cl);cbn[fst snd]in Ne,Cl.
apply Bool.negb_true_iff,not_true_iff_false in Ne.
destruct(H y c In)as(v&Lv&D);exists v;split.
- rewrite Same;[exact Lv|intros ->;apply Ne;apply bool_decide_spec;reflexivity].
- refine(YhuO L L' h h' c v _ Le D);intros z Mz;apply Same;intros ->;unfold clean in Cl;rewrite Mz in Cl.
apply Bool.negb_true_iff,not_true_iff_false in Cl;apply Cl;apply bool_decide_spec;reflexivity.
Qed.
Lemma YhuQ E L h h':w2n h<=w2n h' ->holds E L h ->holds E L h'.
Proof. intros Le H y c In;destruct(H y c In)as(v&Lv&D);exists v;split;[exact Lv|exact(YhuO L L h h' c v(fun _ _=>eq_refl)Le D)]. Qed.
Lemma holds_cons E L h x c v:FLOOKUP L x=Some v ->den L h c v ->holds E L h ->holds((x,c)::E)L h.
Proof. intros Lv D H y d[Hd|In];[injection Hd as<- <-;exists v;exact(conj Lv D)|exact(H y d In)]. Qed.
Definition sem(E:env)(s:state 64 F):=enc s/\exists h,Yn s h/\holds E(locals s)h.
Lemma YhuR E s t:code t=code s ->Yj t=Yj s ->locals t=locals s ->sem E s ->sem E t.
Proof.
intros C Fr L(En&h&H&Ho);split;[exact(Yhtu s1 hp R out records zones s t C Fr En)|].
exists h;split;[unfold Yn in*;rewrite(f_equal(@globals _ _)Fr:globals t=globals s);exact H|rewrite L;exact Ho].
Qed.
Definition triple(E:env)(p:prog 64)(E':env)(V:panSem.v 64->Prop):=forall s t r,sem E s ->evaluate(p,s)=(r,t) -> (r=None ->sem E' t) /\forall v,r=Some(panSem.Return v) ->enc t/\V v.
Lemma YhuS E s x v c:sem E s ->clean x c=true ->(forall h,Yn s h ->den(locals s)h c v) ->sem((x,c)::drop x E)(set_var x v s).
Proof.
intros(En&h&H&Ho)Cl D;split;[exact(Yhtu s1 hp R out records zones s(set_var x v s)eq_refl eq_refl En)|exists h;split;[exact H|]].
assert(O:forall y,y<>x ->FLOOKUP(locals(set_var x v s))y=FLOOKUP(locals s)y)by(intros y Ne;rewrite look;destruct(decide _);congruence).
apply(holds_cons _ _ _ _ _ v);[rewrite look;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)]| |exact(YhuP E x _ _ h h O ltac:(lia)Ho)].
refine(YhuO _ _ h h c v _ ltac:(lia)(D h H));intros y My;apply O;intros ->;unfold clean in Cl;rewrite My in Cl.
apply Bool.negb_true_iff,not_true_iff_false in Cl;apply Cl;apply bool_decide_spec;reflexivity.
Qed.
Lemma YhuT E s x v:sem E s ->sem(drop x E)(set_var x v s).
Proof.
intros(En&h&H&Ho);split;[exact(Yhtu s1 hp R out records zones s(set_var x v s)eq_refl eq_refl En)|exists h;split;[exact H|]].
refine(YhuP E x _ _ h h _ ltac:(lia)Ho);intros y Ne;rewrite look;destruct(decide _);congruence.
Qed.
Lemma YhuU E s u x:sem E u ->sem(drop x E)(YcX s u x).
Proof.
intros(En&h&H&Ho);split;[exact(Yhtu s1 hp R out records zones u(YcX s u x)eq_refl eq_refl En)|exists h;split;[exact H|]].
refine(YhuP E x _ _ h h _ ltac:(lia)Ho);intros y Ne;apply Yhte;congruence.
Qed.
Lemma YhuV s u x:enc u ->enc(YcX s u x).
Proof. exact(Yhtu s1 hp R out records zones u(YcX s u x)eq_refl eq_refl). Qed.
  Lemma t_dec E x sh e p c E' V:(forall s v h,sem E s ->eval s e=Some v ->Yn s h ->den(locals s)h c v) ->clean x c=true ->triple((x,c)::drop x E)p E' V ->triple E(Dec x sh e p)(drop x E')V.
Proof.
intros D Cl T s t r S Run;split.
- intros ->;destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&Ev&Sub& ->).
apply YhuU;exact(proj1(T _ u None(YhuS E s x v c S Cl(fun h H=>D s v h S Ev H))Sub)eq_refl).
- intros w ->;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Ev&Sub& ->).
destruct(proj2(T _ u _(YhuS E s x v c S Cl(fun h H=>D s v h S Ev H))Sub)w eq_refl)as(En&Vw);split;[exact(YhuV s u x En)|exact Vw].
Qed.
Lemma t_dec0 E x sh e p E' V:triple(drop x E)p E' V ->triple E(Dec x sh e p)(drop x E')V.
Proof.
intros T s t r S Run;split.
- intros ->;destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&Ev&Sub& ->).
apply YhuU;exact(proj1(T _ u None(YhuT E s x v S)Sub)eq_refl).
- intros w ->;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Ev&Sub& ->).
destruct(proj2(T _ u _(YhuT E s x v S)Sub)w eq_refl)as(En&Vw);split;[exact(YhuV s u x En)|exact Vw].
Qed.
Lemma t_seq E a M b E' V:triple E a M V ->triple M b E' V ->triple E(Seq a b)E' V.
Proof.
intros A B s t r S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(a,s))as[[x|]u]eqn:Ra in Run.
- injection Run as<- <-;split;[discriminate|intros v Rv;exact(proj2(A s u _ S Ra)v Rv)].
- exact(B u t r(proj1(A s u _ S Ra)eq_refl)Run).
Qed.
Lemma t_if E g a b E' V:triple E a E' V ->triple E b E' V ->triple E(If g a b)E' V.
Proof.
intros A B s t r S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]|vs|nm fs]|]in Run;try(injection Run as<- <-;split;[discriminate|intros v0 Bad;discriminate Bad]).
destruct(negb _)in Run;[exact(A s t r S Run)|exact(B s t r S Run)].
Qed.
Lemma t_skip E V:triple E panLang.Skip E V.
Proof. intros s t r S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<- <-;split;[intros _;exact S|discriminate]. Qed.
Lemma YhuW E p E' V:ordinary_with_bytes p=true ->(forall s t,sem E s ->evaluate(p,s)=(None,t) ->sem E' t) ->triple E p E' V.
Proof.
intros Ord H s t r S Run;split;[intros ->;exact(H s t S Run)|intros v ->].
exact(False_ind _(YfU p Ord _ _ _ Run)).
Qed.
Lemma t_set E x e c V:(forall s v h,sem E s ->eval s e=Some v ->Yn s h ->den(locals s)h c v) ->clean x c=true ->triple E(Assign Local x e)((x,c)::drop x E)V.
Proof.
intros D Cl;apply YhuW;[reflexivity|intros s t S Run].
destruct(YF2 _ _ _ _ Run)as(v&Ev& ->);exact(YhuS E s x v c S Cl(fun h H=>D s v h S Ev H)).
Qed.
Lemma t_set0 E x e V:triple E(Assign Local x e)(drop x E)V.
Proof.
apply YhuW;[reflexivity|intros s t S Run].
destruct(YF2 _ _ _ _ Run)as(v&Ev& ->);exact(YhuT E s x v S).
Qed.
Lemma YhuX E g p V:ordinary_with_bytes p=true ->ordinary_with_bytes(While g p)=true ->triple E p E V ->triple E(While g p)E V.
Proof.
intros Op Ow T;apply(YhuW E _ E V Ow);intros s t S Run.
refine(Ybnu(sem E)g p Op _ _ s t S Run).
- intros z Z;exact(YhuR E z(dec_clock z)eq_refl eq_refl eq_refl Z).
- intros z w Z Rz;exact(proj1(T z w None Z Rz)eq_refl).
Qed.
Lemma YhuY E e E' (V:panSem.v 64->Prop):(forall s v,sem E s ->eval s e=Some v ->V v) ->triple E(panLang.Return e)E' V.
Proof.
intros H s t r S Run;split.
- intros ->;exfalso;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)in Run;[destruct(_<=?_)in Run|];discriminate Run.
- intros v ->;split;[|exact(H s v S(QtM.YeM1 _ _ _ _ Run))].
pose proof(Ykz _ _ _ _ Run)as Fr;refine(Yhtu s1 hp R out records zones s t _ Fr(proj1 S)).
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&_&_&_&_&Ck&_);exact Ck.
Qed.
Lemma den_le L h c d v:YhuL c d=true ->den L h c v ->den L h d v.
Proof.
destruct c,d;cbn[YhuL];try discriminate;try(intros _ D;exact D).
- intros Le(x&V&A);apply N.leb_le in Le;exists x;split;[exact V|lia].
- intros E;apply N.eqb_eq in E as ->;exact(fun D=>D).
- intros E;apply Bool.andb_true_iff in E as(E1&E2);apply bool_decide_spec in E1;apply N.eqb_eq in E2;subst;exact(fun D=>D).
- intros E;apply Bool.andb_true_iff in E as(E1&E2);apply bool_decide_spec in E1;apply N.eqb_eq in E2;subst;exact(fun D=>D).
- intros E;apply bool_decide_spec in E;subst;exact(fun D=>D).
- intros E;apply N.eqb_eq in E as ->;exact(fun D=>D).
- intros E;apply bool_decide_spec in E;subst;exact(fun D=>D).
Qed.
Lemma YhuZ I E s:withinb I E=true ->sem E s ->sem I s.
Proof.
intros W(En&h&H&Ho);split;[exact En|exists h;split;[exact H|]].
intros x d In;unfold withinb in W;rewrite List.forallb_forall in W;specialize(W _ In);apply List.existsb_exists in W as((y&c) &Ic&Le);cbn[fst snd]in Le.
apply Bool.andb_true_iff in Le as(Ne&Le);apply bool_decide_spec in Ne;subst y.
destruct(Ho x c Ic)as(v&Lv&D);exists v;split;[exact Lv|exact(den_le _ _ c d v Le D)].
Qed.
Lemma Yhua E I p E' J V:withinb I E=true ->triple I p J V ->withinb E' J=true ->triple E p E' V.
Proof.
intros A T B s t r S Run;destruct(T s t r(YhuZ I E s A S)Run)as(N&Rt);split;[intros Z;exact(YhuZ E' J t B(N Z))|exact Rt].
Qed.
  Definition calls(E:env)f(args:list(exp 64))(E1:env)(oc:option cls):=forall s vs b ls rt v z,sem E s ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->enc z/\exists h,Yn z h/\holds E1(locals s)h/\match oc with Some c=>den(locals s)h c v|None=>True end.
Definition bind x(oc:option cls)(E:env):env:=match oc with Some c=>(x,c)::drop x E|None=>drop x E end.
Definition fresh_name x oc:=match oc with Some c=>clean x c|None=>true end.
Lemma Yhub E(s z:state 64 F)x v oc h:enc z ->Yn z h ->holds E(locals s)h ->match oc with Some c=>den(locals s)h c v|None=>True end ->fresh_name x oc=true ->sem(bind x oc E)(set_var x v(set_locals(locals s)z)).
Proof.
intros En H Ho D Cl.
assert(S:sem E(set_locals(locals s)z)).
{ split;[exact(Yhtu s1 hp R out records zones z(set_locals(locals s)z)eq_refl eq_refl En)|exists h;exact(conj H Ho)]. }
destruct oc as[c|];cbn[bind];[|exact(YhuT E _ x v S)].
apply(YhuS E _ x v c S Cl);intros h' H'.
change(Yn z h')in H';unfold Yn in H,H';rewrite H in H';injection H' as<-;exact D.
Qed.
Lemma t_bind E f args E1 oc x sh p E' V:calls E f args E1 oc ->fresh_name x oc=true ->triple(bind x oc E1)p E' V ->triple E(DecCall x sh f args p)(drop x E')V.
Proof.
intros C Cl T s t r S Run;split.
- intros ->;destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call1&Sub& ->).
destruct(C s vs b ls rt v z S Args Look Call1)as(En&h&H&Ho&D).
apply YhuU;exact(proj1(T _ u None(Yhub E1 s z x v oc h En H Ho D Cl)Sub)eq_refl).
- intros w ->;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call1&Sub& ->).
destruct(C s vs b ls rt v z S Args Look Call1)as(En&h&H&Ho&D).
destruct(proj2(T _ u _(Yhub E1 s z x v oc h En H Ho D Cl)Sub)w eq_refl)as(Eu&Vw);split;[exact(YhuV s u x Eu)|exact Vw].
Qed.
Lemma t_call E f args E1 oc V:calls E f args E1 oc ->triple E(Call(Some(None,None))f args)E1 V.
Proof.
intros C;apply YhuW;[reflexivity|intros s t S Run].
destruct(Yhsz _ _ _ _ Run)as(vs&b&ls&rt&v&z&Args&Look&_&Body&_& ->).
destruct(C s vs b ls rt v z S Args Look Body)as(En&h&H&Ho&_).
split;[exact(Yhtu s1 hp R out records zones z(set_locals(locals s)z)eq_refl eq_refl En)|exists h;exact(conj H Ho)].
Qed.
Lemma Yhuc E f args E1 oc x V:calls E f args E1 oc ->fresh_name x oc=true ->triple E(Call(Some(Some(Local,x),None))f args)(bind x oc E1)V.
Proof.
intros C Cl;apply YhuW;[reflexivity|intros s t S Run].
destruct(YdhJ _ _ _ _ _ Run)as(b&ls&rt&v&z& (vs&Args&Look&_) &Body& ->).
destruct(C s vs b ls rt v z S Args Look Body)as(En&h&H&Ho&D);exact(Yhub E1 s z x v oc h En H Ho D Cl).
Qed.
End Encoding.
End QcJU.
Module QcJV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QdH QT QN QJ QaC QaZ QQ Qak Qab Qbe Qr7 Qae Qad Qjy Qmv QeS Qic Qax Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ QcJQ.
Definition here(x:string):exp 64:=Var Local(strlit x).
Definition field(off:N):exp 64:=panLang.Load One(Op Add[here "t";Const(n2w off)]).
Definition key_copy:prog 64:=Dec(strlit "leaf")One(panLang.Load One(Op Add[here "order";Panop Mul[here "i";Const(n2w 8)]])) (Seq(panLang.Call(Some(None,None))(strlit "memcpy")[Op Add[here "out";Panop Mul[here "i";here "stride"]];Op Add[here "keys";Panop Mul[here "leaf";here "stride"]];here "stride"]) (Assign Local(strlit "i")(Op Add[here "i";Const(n2w 1)]))).
Definition key_loop:prog 64:=While(Cmp Less(here "i")(here "n"))key_copy.
Lemma Yhud:Yh guestFn_htab_keys=Dec(strlit "stride")One(field 8)(Dec(strlit "n")One(field 24) (DecCall(strlit "out")One(strlit "alloc")[Op Add[Panop Mul[here "n";here "stride"];Const(n2w 8)]] (Dec(strlit "keys")One(field 32)(Dec(strlit "order")One(field 48)(Dec(strlit "i")One(Const(n2w 0)) (Seq key_loop(panLang.Return(panLang.RStruct[here "out";here "n"])))))))).
Proof. reflexivity. Qed.
  Definition Yhue {F}(v0:state 64 F)(h:word 64):=core v0(n2w 0)(n2w 0)(n2w 1)h.
Lemma Yhuf {F}(v0 s:state 64 F)h a:Yhue v0 h s ->w2n a+8<=w2n h ->memory s a=memory v0 a.
Proof. intros(_&_&_&K)A;apply K;split;[right|exact A];change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 1:word 64))with 1;lia. Qed.
Lemma Yhug {F}(v0 s t:state 64 F)h e1 e2 e3 d len:w2n h<=2952790016 ->Yhue v0 h s ->eval s e1=Some(ValWord d) ->eval s e3=Some(ValWord len) ->w2n h<=w2n d ->w2n d+w2n len<=2952790016 ->evaluate(panLang.Call(Some(None,None))(strlit "memcpy")[e1;e2;e3],s)=(None,t) ->Yhue v0 h t/\locals t=locals s.
Proof.
intros Top C E1 E3 Lo Hi Run.
refine(YhtS v0(n2w 0)(n2w 0)(n2w 1)h _ _ _ _ s t e1 e2 e3 d len C E1 E3(or_intror(conj Lo Hi))Run);change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 1:word 64))with 1;lia.
Qed.
Section Keys.
Context {F:Type}(v0:state 64 F)(h n stride:word 64).
Hypothesis Top:w2n h+w2n n*w2n stride<=2952790016.
Hypothesis Small:w2n n<=4294967296.
Definition copying(s:state 64 F):=Yhue v0 h s/\Ya s(strlit "out")h/\Ya s(strlit "n")n/\Ya s(strlit "stride")stride/\ exists i,Ya s(strlit "i")i/\w2n i<=w2n n.
Lemma Yhuh(s t:state 64 F)w:copying s ->eval s(Cmp Less(here "i")(here "n"))=Some(ValWord w) ->w<>n2w 0 ->evaluate(key_copy,s)=(None,t) ->copying t.
Proof.
intros(C&O&N1&St&i&I&Ii)G Ne Run.
pose proof(YhtY s(strlit "i")(strlit "n")i n w I N1 G Ne)as Lt;rewrite small_less in Lt by lia;apply N.ltb_lt in Lt.
destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&_&Body& ->).
set(s1:=set_var(strlit "leaf")v s)in*.
assert(L:forall k x,k<>strlit "leaf" ->Ya s k x ->Ya s1 k x).
{ intros k x K X;unfold Ya,s1;rewrite look;destruct(decide _);[congruence|exact X]. }
assert(C1:Yhue v0 h s1)by exact(YhtR v0 _ _ _ h s s1 eq_refl eq_refl C).
destruct(seq_none _ _ _ _ Body)as(m&Copy&Bump).
assert(Mle:(w2n i+1)*w2n stride<=w2n n*w2n stride)by(apply N.mul_le_mono_r;lia).
assert(P:w2n(i*stride)%w=w2n i*w2n stride)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(V:w2n(h+i*stride)%w=w2n h+w2n i*w2n stride).
{ unfold word_add;rewrite w2n_n2w,P;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
pose proof(L(strlit "out")_ ltac:(discriminate)O)as O1;pose proof(L(strlit "n")_ ltac:(discriminate)N1)as N2;pose proof(L(strlit "stride")_ ltac:(discriminate)St)as St1;pose proof(L(strlit "i")_ ltac:(discriminate)I)as I1.
assert(Ds:eval s1(Op Add[here "out";Panop Mul[here "i";here "stride"]])=Some(ValWord(h+i*stride)%w)).
{ unfold here;cbn[eval extra.OPT_MMAP];unfold Ya in*;rewrite St1,O1,I1.
change(Some(ValWord(h+(i*stride+n2w 0))%w)=Some(ValWord(h+i*stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Yhug v0 s1 m h _ _(here "stride")(h+i*stride)%w stride ltac:(lia)C1 Ds St1 ltac:(rewrite V;lia)ltac:(rewrite V;lia)Copy)as(Cm&Lm).
assert(Im:Ya m(strlit "i")i)by(unfold Ya;rewrite Lm;exact I1).
pose proof(YhtW m u(strlit "i")i Im Bump)as ->.
assert(K:forall k x,k<>strlit "leaf" ->k<>strlit "i" ->Ya s1 k x ->Ya(YcX s(set_var(strlit "i")(ValWord(i+n2w 1)%w)m)(strlit "leaf"))k x).
{ intros k x K1 K2 X;unfold Ya;rewrite Yhte by congruence;rewrite look;destruct(decide _);[congruence|rewrite Lm;exact X]. }
split;[exact(YhtR v0 _ _ _ h m _ eq_refl eq_refl Cm)|].
split;[apply K;[discriminate|discriminate|exact O1]|split;[apply K;[discriminate|discriminate|exact N2]|split;[apply K;[discriminate|discriminate|exact St1]|]]].
exists(i+n2w 1)%w;split;[unfold Ya;rewrite Yhte by discriminate;rewrite look;destruct(decide _)as[_|E];[reflexivity|exfalso;apply E;reflexivity]|].
rewrite YhtO by lia;lia.
Qed.
Lemma Yhui(s t:state 64 F):copying s ->evaluate(key_loop,s)=(None,t) ->copying t.
Proof.
intros C Run;refine(proj1(YhtP copying(Cmp Less(here "i")(here "n"))key_copy ltac:(vm_compute;reflexivity)_ _ Yhuh s t C Run)).
- intros z(Cz&Rest);exact(conj(YhtR v0 _ _ _ h z(dec_clock z)eq_refl eq_refl Cz)Rest).
- reflexivity.
Qed.
End Keys.
  Theorem Yhuj {F}(s t:state 64 F)tab h n stride ret:mapped s ->Yn s h ->w2n h<=w2n Yy ->Ya s(strlit "t")tab ->Yl s tab 8=Word stride ->Yl s tab 24=Word n ->w2n n<=4294967296 ->w2n n*w2n stride+8<dimword 64 ->evaluate(Yh guestFn_htab_keys,s)=(Some(panSem.Return ret),t) ->exists top,ret=panSem.RStruct[ValWord h;ValWord n] /\w2n h+w2n n*w2n stride+8<=w2n top<=w2n Yy/\ globals t=globals s|+(strlit "heap_ptr",ValWord top) /\top=Yac h(n2w(w2n n*w2n stride+8)) /\ memaddrs t=memaddrs s/\forall a,w2n a+8<=w2n h ->memory t a=memory s a.
Proof.
intros M H Lim T CS CN Small Bytes Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Hl:w2n Yy=2952790016)by(vm_compute;reflexivity).
assert(Rd:forall(z:state 64 F)off w v,memory z=memory s ->Ya z(strlit "t")tab ->Yl s tab off=Word w ->eval z(field off)=Some v ->v=ValWord w).
{ intros z off w v Mz Tz C E;unfold field,here in E;cbn[eval extra.OPT_MMAP]in E;unfold Ya in Tz;rewrite Tz in E;cbn in E.
rewrite !(proj1 WORD_ADD_0)in E;destruct(classical_dec _)in E;[|discriminate E].
unfold Yl in C;rewrite Mz,C in E;injection E as<-;reflexivity. }
rewrite Yhud in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&E1&R1& ->);clear Run.
pose proof(Rd s 8 stride v1 eq_refl T CS E1)as ->.
set(s1:=set_var(strlit "stride")(ValWord stride)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(v2&u2&E2&R2& ->);clear R1.
assert(T1:Ya s1(strlit "t")tab)by(unfold Ya,s1;looks;exact T).
pose proof(Rd s1 24 n v2 eq_refl T1 CN E2)as ->.
set(s2:=set_var(strlit "n")(ValWord n)s1)in*.
assert(N2:Ya s2(strlit "n")n)by(unfold Ya,s2;looks;reflexivity).
assert(S2:Ya s2(strlit "stride")stride)by(unfold Ya,s2,s1;looks;reflexivity).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs1&bd&ls&rt&aux&z&u3&Args&Look&Al&R3&Ef);clear R2.
set(sz:=(n*stride+n2w 8)%w)in*.
assert(Ev:eval s2(Op Add[Panop Mul[here "n";here "stride"];Const(n2w 8)])=Some(ValWord sz)).
{ unfold here;cbn[eval extra.OPT_MMAP];unfold Ya in*;rewrite N2,S2.
change(Some(ValWord(n*stride+(n2w 8+n2w 0))%w)=Some(ValWord sz));rewrite(proj1 WORD_ADD_0);reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M:code s2=Yi)Fn Look)as ->.
assert(Ln:FLOOKUP ls(strlit "n")=Some(ValWord sz)).
{ unfold lookup_code in Look;change(code s2)with(code s)in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _;reflexivity|discriminate Look]. }
destruct(Yd8(set_locals ls(dec_clock s2))z sz aux(proj1 M)Ln Al)as(h' &H' &Grow&Hi& -> &Mz&Gz).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h'))in H';unfold Yn in H;rewrite H in H';injection H' as<-.
change(memory z=memory s)in Mz;change(globals z=globals s|+(strlit "heap_ptr",ValWord(Yac h sz)))in Gz.
assert(Sz:w2n sz=w2n n*w2n stride+8).
{ unfold sz,word_add,word_mul;rewrite !w2n_n2w;change(8 mod dimword 64)with 8;rewrite(N.mod_small(w2n n*w2n stride))by lia;apply N.mod_small;exact Bytes. }
specialize(Grow Lim);rewrite Sz in Grow.
pose proof(YI _ _ _ _ Al(M:mapped(set_locals ls(dec_clock s2))))as Mz'.
set(v0:=set_var(strlit "out")(ValWord h)(set_locals(locals s2)z))in*.
destruct(returned_decl _ _ _ _ _ _ _ R3)as(x4&u4&_&R4& ->);clear R3.
destruct(returned_decl _ _ _ _ _ _ _ R4)as(x5&u5&_&R5& ->);clear R4.
destruct(returned_decl _ _ _ _ _ _ _ R5)as(x6&u6&E6&R6& ->);clear R5.
cbn[eval]in E6;injection E6 as<-.
lazymatch type of R6 with evaluate(_,?st)=_=>set(e:=st)in*end.
assert(I0:copying v0 h n stride e).
{ split;[|unfold e,v0,s2,s1,Ya].
- refine(YhtR v0 _ _ _ h v0 e eq_refl eq_refl _);split;[exact Mz'|split;[reflexivity|split;reflexivity]].
- split;[looks;reflexivity|split;[looks;reflexivity|split;[looks;reflexivity|exists(n2w 0);split;[looks;reflexivity|change(w2n(n2w 0:word 64))with 0;lia]]]]. }
destruct(Yhtp key_loop _ _ _ _ ltac:(vm_compute;reflexivity)R6)as(y&Loop&Last);clear R6.
destruct(Yhui v0 h n stride ltac:(lia)Small e y I0 Loop)as(Cy&Oy&Ny&_).
pose proof(QtM.YeM1 _ _ _ _ Last)as Er;pose proof(Ykz _ _ _ _ Last)as Fl.
unfold here,Ya in*;cbn[eval extra.OPT_MMAP]in Er;rewrite Oy,Ny in Er;injection Er as<-.
pose proof(f_equal(@globals _ _)Fl)as Gw;pose proof(f_equal(@memory _ _)Fl)as Mw.
change(globals u6=globals y)in Gw;change(memory u6=memory y)in Mw.
exists(Yac h sz).
split;[reflexivity|split;[lia|split;[|split;[|split;[exact Dom|]]]]].
- rewrite Ef;change(globals u6=globals s|+(strlit "heap_ptr",ValWord(Yac h sz)));rewrite Gw,(proj1(proj2 Cy));exact Gz.
- f_equal;apply word_eq_w2n;rewrite Sz,w2n_n2w,N.mod_small by exact Bytes;reflexivity.
- intros a A;rewrite Ef;change(memory u6 a=memory s a);rewrite Mw,(Yhuf v0 y h a Cy A);change(memory z a=memory s a);rewrite Mz;reflexivity.
Qed.
End QcJV.
Module QcJW.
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
Import QN QT QU Qbe Qf0 QaZ QZ Qdd Qae Qad QaQ QZ7.
Import alignment.
Import Qat QgR Qa9.
Import Qks.
Import QN QT QU QZ Qad QQ Qae Qab QgM Qjy QJ QaQ QFU QZ7.
Import SourceSemantics.
Import extra.
Import Qks QFU Qjy.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QsX QDu QYL Qhl QaBh QaT.
Import Qaj Qef Qnj Qha QgV Qkb Qox QiP.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import Qak QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO Qat QCf QeB QAW QQ.
Import QcJM QcJI QwW.
Import QFU Qks QZ7.
Import QcJP QcJQ QcJR.
Import QcJU Qab QsX Qkr Qa7Y QgR Qad Qae.
Lemma Yhuk {F}:@YaXc F(Yh guestFn_htab_has).
Proof.
eapply(@YCM F _(fun s=>s)(fun f=>bool_decide(f=strlit "htab_find_leaf")||bool_decide(f=strlit "memeq"))%bool);[|vm_compute;reflexivity].
intros f Good;apply Bool.orb_true_iff in Good as[G|G];apply bool_decide_spec in G;subst f.
- eapply(Yaf9 _[(strlit "t",One);(strlit "key",One)]guestFn_htab_find_leaf One);[vm_compute;reflexivity|exact Yzz].
- eapply(Yaf9 _[(strlit "a",One);(strlit "b",One);(strlit "n",One)]guestFn_memeq One);[vm_compute;reflexivity|exact YVr].
Qed.
Lemma YhtD(a b:word 64):w2n(a+b)%w=(w2n a+w2n b)mod dimword 64.
Proof. change((a+b)%w)with(n2w(w2n a+w2n b):word 64);apply w2n_n2w. Qed.
Lemma Yhul(a b:word 64):(a+(b+n2w 0))%w=(a+b)%w.
Proof. apply word_eq_w2n;rewrite !YhtD;change(w2n(n2w 0:word 64))with 0;rewrite N.add_0_r,N.Div0.add_mod_idemp_r;reflexivity. Qed.
Lemma Yhum {F}(s:state 64 F)e k a:eval s e=Some(ValWord a) ->eval s(Op asm.Add[e;panLang.Const k])=Some(ValWord(a+k)%w).
Proof. intros E;cbn[eval extra.OPT_MMAP];rewrite E;cbn;rewrite Yhul;reflexivity. Qed.
Lemma Yhun {F}(s:state 64 F)e f a b:eval s e=Some(ValWord a) ->eval s f=Some(ValWord b) ->eval s(Op asm.Add[e;f])=Some(ValWord(a+b)%w).
Proof. intros E G;cbn[eval extra.OPT_MMAP];rewrite E,G;cbn;rewrite Yhul;reflexivity. Qed.
Lemma Yhuo {F}(s:state 64 F)e a v:eval s e=Some(ValWord a) ->eval s(panLang.Load One e)=Some v ->v=Val(memory s a).
Proof.
intros E Run;cbn[eval]in Run;rewrite E in Run;cbn in Run;destruct(classical_dec _)as[In|]in Run;[injection Run as<-;reflexivity|discriminate Run].
Qed.
Lemma Yhup {F}(s:state 64 F)x off a v:Ya s x a ->eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const(n2w off)]))=Some v ->v=Val(Yl s a off).
Proof. intros X Run;exact(Yhuo s _ _ v(Yhum s(Var Local x)_ a X)Run). Qed.
Lemma Yhuq(d w:word 64):w2n d+w2n w<18446744073709551616 ->w2n(d+w)%w=w2n d+w2n w.
Proof. intros B;rewrite YhtD;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by exact B;reflexivity. Qed.
Lemma Yhur n:n<18446744073709551616 ->w2n(n2w n:word 64)=n.
Proof. intros B;rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;apply N.mod_small;exact B. Qed.
  Ltac enter M Look f ps body rt0:=let Fn:=fresh "Fn" in let Eb:=fresh "Eb" in assert(Fn:FLOOKUP Yi(strlit f)=Some(ps,(body,rt0)))by(vm_compute;reflexivity);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eb;subst;unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _;clear Fn|discriminate Look].
Lemma Yhus {F}(s:state 64 F)(a k:panSem.v 64)b ls rt:mapped s ->lookup_code(code s)(strlit "htab_get")[a;k]=Some(b,(ls,rt)) ->exists w,k=ValWord w.
Proof.
intros M Look.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Sh in Look;[clear Look|discriminate Look].
destruct k as[[k]|ks|nm ks];[exists k;reflexivity| |].
all:apply andb_true_iff in Sh as(_&Sh);apply bool_decide_spec in Sh;inversion Sh;subst;repeat match goal with H:LIST_REL _(_::_)(_::_)|-_=>inversion H;clear H;subst end;cbn in*;discriminate.
Qed.
Definition wordy(e:exp 64):=forall F(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w.
Lemma Yhut e:wordy(panLang.Load One e).
Proof. intros F s v H;exact(YgT s e v H). Qed.
Lemma Yhuu w:wordy(panLang.Const w).
Proof. intros F s v H;cbn[eval]in H;injection H as<-;exists w;reflexivity. Qed.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAR).
Hypothesis Rd:Yqa X s1 hp acc rows R out Q.
Hypothesis Wc:YA3 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(YhuN s1 R records).
Lemma Yhuv(s t:state 64 F)h:enc s ->code t=code s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Yn t h ->w2n hp<=w2n h<=w2n Yy -> (forall a,spared s1 hp R out records zones a ->memory t a=memory s a) ->enc t.
Proof.
intros(M&B&G&_&K)C D Bt Gt H Hh Kt.
split;[split;[rewrite C;exact(proj1 M)|rewrite D;exact(proj2 M)]|split;[rewrite Bt;exact B|split;[intros k Nk;rewrite(Gt k Nk);exact(G k Nk)|split;[exists h;exact(conj H Hh)|intros a A;rewrite(Kt a A);exact(K a A)]]]].
Qed.
Lemma Yhuw(s:state 64 F)h h':Yn s h ->Yn s h' ->h'=h.
Proof. unfold Yn;intros A B;rewrite A in B;injection B as<-;reflexivity. Qed.
Lemma Yhux(s:state 64 F)h:enc s ->Yn s h ->w2n hp<=w2n h<=w2n Yy.
Proof. intros(_&_&_& (h' &H' &Hh) &_)H;rewrite(Yhuw s h' h H' H);exact Hh. Qed.
Lemma Yhuy E s x c:Sem E s ->List.In(x,c)E ->exists v h,FLOOKUP(locals s)x=Some v/\Yn s h/\Den(locals s)h c v.
Proof. intros(_&h&H&Ho)In;destruct(Ho x c In)as(v&Lv&D);exists v,h;exact(conj Lv(conj H D)). Qed.
Lemma high_value E s x c k:Sem E s ->List.In(x,c)E ->high c=Some k ->exists d,Ya s x d/\w2n hp<=w2n d<=heapEnd+k.
Proof.
intros S In Hk;destruct(Yhuy E s x c S In)as(v&h&Lv&_&D).
destruct c;cbn[high]in Hk;try discriminate Hk;injection Hk as<-;cbn[den]in D.
- destruct D as(d& -> &B);exists d;exact(conj Lv B).
- destruct D as(-> &B);exists d0;exact(conj Lv B).
Qed.
  Lemma record_words p s off:enc s ->records p ->off+8<=40 ->Yl s p off=Yl s1 p off.
Proof.
intros E Rp Off;assert(P:YeW s1 hp acc parts records zones p 40)by(right;left;split;[exact Rp|reflexivity]).
refine(Yhtx s1 hp R out records zones s p 40 off E(YhtK X Y s1 hp acc rows R out Q parts records zones Rd Wc p 40 P)_ Off).
exact(proj2(proj2(Yon s1 hp acc parts records zones(proj1 Wc)p 40 P))).
Qed.
Lemma row_word p r:rows p r ->Yl s1 p 0=Word(Yo r).
Proof.
intros H;destruct(proj1(proj1(proj1(proj1 Rd)))p r H)as(Mp&_);unfold Yl.
replace(p+n2w 0)%w with p by(apply word_eq_w2n;rewrite YhtD;change(w2n(n2w 0:word 64))with 0;rewrite N.add_0_r;symmetry;apply N.mod_small,w2n_lt);exact Mp.
Qed.
Lemma Yhuz l w:Islist w l ->away s1 R out records zones l 24/\w2n l+24<=w2n hp.
Proof.
intros[(ad&kind&Ra&Cell&_)|(Rl&_)].
- assert(P:YeW s1 hp acc parts records zones l 24)by(right;right;exists ad,kind;exact(conj Ra(conj Cell eq_refl))).
split;[exact(YhtK X Y s1 hp acc rows R out Q parts records zones Rd Wc l 24 P)|exact(proj2(proj2(Yon s1 hp acc parts records zones(proj1 Wc)l 24 P)))].
- split;[exact(YhtJ X Y s1 hp acc rows R out Q parts records zones Rd Wc l Rl)|exact(proj2(proj2(proj1(proj2(proj1 Rd))l 24 Rl)))].
Qed.
Lemma Yhv0 s l w off:enc s ->Islist w l ->off+8<=24 ->Yl s l off=Yl s1 l off.
Proof. intros E L Off;destruct(Yhuz l w L)as(A&B);exact(Yhtx s1 hp R out records zones s l 24 off E A B Off). Qed.
Lemma Yhv1 l w:Islist w l ->exists b c cap,Yl s1 l 0=Word b/\Yl s1 l 8=Word(n2w c) /\c<=cap/\0<w<=40/\ sortable s1 R out records zones b(cap*w) /\w2n b+cap*w<=w2n hp.
Proof.
intros[(ad&kind&Ra&Cell& ->)|(Rl& ->)].
- pose proof(proj2(proj2(proj2(proj2(proj2(proj1 Wc))))))as Al.
destruct(catalog_lists _ _ _ _ _ Al ad Ra kind)as(l' &b&n&cap&Cell' &V&Le&Pos&Pw&_&Lb&_&Cl&Cb).
rewrite Cell in Cell';injection Cell' as<-;exists b,n,cap;pose proof V as(V0&V1&_).
split;[exact V0|split;[exact V1|split;[exact Le|split;[destruct kind;cbn;lia|split]]]].
+left;exists ad,kind,l,cap;split;[|reflexivity];split;[exact Ra|split;[exact Cell|exists n;exact(conj V(conj Le(conj Pos(conj Lb(conj Cl Cb)))))]].
+destruct Cb as(p&m&Z&L1&L2);pose proof(catalog_limit _ _ _ _ _ Al ad kind p m Ra Z);lia.
- destruct(proj1(proj2(proj2(proj2(proj2(proj1 Rd)))))l Rl)as(b&n&cap&Sb);pose proof Sb as((V0&V1&_) &Le&_).
exists b,n,cap;split;[exact V0|split;[exact V1|split;[exact Le|split;[lia|split]]]].
+right;exists l,cap;split;[split;[exact Rl|exists n;exact Sb]|reflexivity].
+exact(proj2(proj2(proj1(proj2(proj1 Rd))b(cap*40)(proj1(proj2(proj2(proj1 Rd)))l b n cap Rl Sb)))).
Qed.
Lemma Yhv2 tab size stride a:Y0I s1 hp tab size stride a ->exists n,Yl s1 tab 8=Word(n2w stride) /\Yl s1 tab 24=Word n/\size<=stride/\w2n n*stride+88<=w2n hp/\w2n tab+88<=w2n hp/\w2n n<=w2n hp/\stride<=w2n hp.
Proof.
intros(_&_&_&_&End&pos&next&live&slots& (((A1&A2&A3) &L1&L2&L3&L4&_&S8&_&_&S24&_) &_)).
exists pos;split;[exact(proj2 S8)|split;[exact(proj2 S24)|split;[exact L4|]]];nia.
Qed.
Lemma Yhv3 q o:YeHt s1 hp q o ->exists st n,Yl s1(Yo q)8=Word st/\Yl s1(Yo q)24=Word n/\32<=w2n st/\w2n n*w2n st+88<=w2n hp/\w2n(Yo q)+88<=w2n hp/\w2n n<=2952790016.
Proof.
intros(B32& ((_&_&_&Cn) &_) &_);destruct(Yhv2 _ _ _ _ Cn)as(n&C8&C24&Sz&End&T&Nn&St);rewrite B32 in Sz.
assert(Lim:w2n hp<=2952790016)by exact(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj1 Rd))))))))).
exists(n2w(table_stride q)),n;rewrite Yhur by lia.
split;[exact C8|split;[exact C24|split;[exact Sz|split;[exact End|split;[exact T|lia]]]]].
Qed.
  Lemma Yhv4(s z:state 64 F)ls b r:enc s ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->Qaj.Yx z=Qaj.Yx s ->enc z/\forall h,Yn s h ->Yn z h.
Proof.
intros E Run MG;pose proof(f_equal fst MG)as Me;pose proof(f_equal snd MG)as Gl;change(memory z=memory s)in Me;change(globals z=globals s)in Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_&_&_&Ck&_).
pose proof E as(_&_&_& (h&H&Hh) &_).
assert(Hz:forall h,Yn s h ->Yn z h)by(intros h0 H0;unfold Yn;rewrite Gl;exact H0).
split;[|exact Hz].
refine(Yhuv s z h E Ck Dm Bm _(Hz h H)Hh _);[intros k _;rewrite Gl;reflexivity|intros a _;rewrite Me;reflexivity].
Qed.
Lemma Yhv5 E f args:(forall(s z:state 64 F)vs b ls rt v,mapped s ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Qaj.Yx z=Qaj.Yx s) ->Calls E f args E None.
Proof.
intros Q0 s vs b ls rt v z(En&h&H&Ho)_ Look Run.
destruct(Yhv4 s z ls b _ En Run(Q0 s z vs b ls rt v(proj1 En)Look Run))as(Ez&Hz).
split;[exact Ez|exists h;exact(conj(Hz h H)(conj Ho I))].
Qed.
Lemma Yhv6 E args:Calls E(strlit "u256_from_be")args E None.
Proof.
apply Yhv5;intros s z vs b ls rt v M Look Run;rewrite(proj1 M)in Look.
exact(YbCU vs b ls rt Look(set_locals ls(dec_clock s))z _(proj1 M)Run).
Qed.
Lemma Yhv7(s t:state 64 F):Yj t=Yj s ->Qaj.Yx t=Qaj.Yx s.
Proof. intros Fr;exact(f_equal(fun q:state 64 F=>(memory q,globals q))Fr). Qed.
Lemma Yhv8 E args:Calls E(strlit "htab_item")args E None.
Proof.
apply Yhv5;intros s z vs b ls rt v M Look Run.
enter M Look "htab_item" [(strlit "t",One);(strlit "ordinal",One)](Yh guestFn_htab_item)(Comb[One;One;One]).
exact(Yhv7 _ _(YFJ(Yh guestFn_htab_item)eq_refl(set_locals _(dec_clock s))z _(proj1 M)Run)).
Qed.
Lemma Yhv9 E args:Calls E(strlit "htab_has")args E None.
Proof.
apply Yhv5;intros s z vs b ls rt v M Look Run.
enter M Look "htab_has" [(strlit "t",One);(strlit "key",One)](Yh guestFn_htab_has)One.
exact(Yhv7 _ _(Yhuk(set_locals _(dec_clock s))z _(proj1 M)Run)).
Qed.
  Lemma YhvA(s t:state 64 F)v:evaluate(Yh guestFn_htab_get,s)=(Some(panSem.Return v),t) ->exists f l,v=panSem.RStruct[ValWord f;ValWord l].
Proof. intros Run;destruct(YHP s t _ Run)as[->|(st&val&_&Lv& ->)];[do 2 eexists;reflexivity|destruct(YgT st _ val Lv)as(w& ->);do 2 eexists;reflexivity]. Qed.
Lemma YhvB E x e:List.In(x,Stor)E ->Calls E(strlit "htab_get")[Var Local x;e]E(Some Got).
Proof.
intros In s vs b ls rt v z S Args Look Run;destruct(Yhuy E s x _ S In)as(tv&h&Lx&H& (p&r&Hr& ->)).
pose proof S as(En&h' &H' &Ho);pose proof(Yhuw s h h' H H')as Eh;subst h'.
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx in Args;destruct(eval s e)as[k|]in Args;[|discriminate Args];injection Args as<-.
pose proof(proj1 En)as M;destruct(Yhus s _ _ _ _ _ M Look)as(kw& ->).
enter M Look "htab_get" [(strlit "t",One);(strlit "key",One)](Yh guestFn_htab_get)(Comb[One;One]).
destruct(YhvA _ _ _ Run)as(f&l& ->).
match type of Run with evaluate(_,?u)=_=>destruct(Ydzq X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 u z p r kw f l(Yhtu s1 hp R out records zones s u eq_refl eq_refl En)Hr eq_refl eq_refl Run)as(Fr&Ans)end.
destruct(Yhv4 s z _ _ _ En Run(Yhv7 _ _ Fr))as(Ez&Hz).
split;[exact Ez|exists h;split;[exact(Hz h H')|split;[exact Ho|]]].
exists f,l;split;[reflexivity|destruct Ans as[(_& ->)|(_&Rl)];[left;reflexivity|right;exact Rl]].
Qed.
Lemma YhvC s:enc s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc).
Proof. intros(_&_&G&_);rewrite(G(strlit "bal_accounts")ltac:(discriminate));exact(proj1(proj1(proj2 Rd))). Qed.
Lemma YhvD E e:Calls E(strlit "htab_get")[Var Global(strlit "bal_accounts");e]E(Some GotAcct).
Proof.
intros s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho).
cbn[extra.OPT_MMAP eval]in Args;rewrite(YhvC s En)in Args;destruct(eval s e)as[k|]in Args;[|discriminate Args];injection Args as<-.
pose proof(proj1 En)as M;destruct(Yhus s _ _ _ _ _ M Look)as(kw& ->).
enter M Look "htab_get" [(strlit "t",One);(strlit "key",One)](Yh guestFn_htab_get)(Comb[One;One]).
destruct(YhvA _ _ _ Run)as(f&l& ->).
match type of Run with evaluate(_,?u)=_=>destruct(Yhu1 X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 u z kw f l(Yhtu s1 hp R out records zones s u eq_refl eq_refl En)eq_refl eq_refl Run)as(Fr&Ans)end.
destruct(Yhv4 s z _ _ _ En Run(Yhv7 _ _ Fr))as(Ez&Hz).
split;[exact Ez|exists h;split;[exact(Hz h H)|split;[exact Ho|]]].
exists f,l;split;[reflexivity|destruct Ans as[(_& ->)|(_&A&B&C)];[left;reflexivity|right;exact(conj C(conj A B))]].
Qed.
End Encoding.
End QcJW.
Module QcJX.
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
Import QN QT QaB Qbe Qf0 QZ Qae Qad QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QdQ.
Import QN QT QZ Qad QQ Qae Qab Qax QaB QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy QaB.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX QtM.
Import QaM QaH QfF Qqb QtK QsF QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO Qat QCf QAW QQ.
Import QcJM QcJI QwW QcJL.
Import QtM QsF QZ7.
Import QcJP QcJQ QcJR QcJT Qic Qax.
Import QcJU QcJV Qab Qad Qae.
Import QcJW Q4b Qjy Qic.
Definition YhvE {F}(s z:state 64 F)(d h:word 64)(v:panSem.v 64):=exists w,v=ValWord w/\w2n d+w2n w<=heapEnd+31/\w2n d<heapEnd/\globals z=globals s/\ forall a,w2n a+8<=w2n d ->w2n a+8<=w2n h ->memory z a=memory s a.
Lemma YhvF:w2n(Yy:word 64)=2952790016.
Proof. vm_compute;reflexivity. Qed.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAR).
Hypothesis Rd:Yqa X s1 hp acc rows R out Q.
Hypothesis Wc:YA3 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(YhuN s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
  Lemma YhvG(s z:state 64 F)ls b r h d v:enc s ->Yn s h ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->w2n hp<=w2n d ->YhvE s z d h v ->enc z/\Yn z h.
Proof.
intros E H Run Dh(w&_&_&_&Gl&Kp);destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_&_&_&Ck&_).
pose proof(Yhux s1 hp R out records zones s h E H)as Hh.
assert(Hz:Yn z h)by(unfold Yn;rewrite Gl;exact H).
split;[|exact Hz].
refine(Yhuv s1 hp R out records zones s z h E Ck Dm Bm _ Hz Hh _);[intros k _;rewrite Gl;reflexivity|].
intros a(A&_);apply Kp;lia.
Qed.
Lemma put_call E p c k f rest:List.In(p,c)E ->high c=Some k ->k<=4096 -> (forall(s z:state 64 F)vs b ls rt v d h es,mapped s ->Yn s h ->w2n h<=w2n Yy ->near d ->vs=ValWord d::es ->extra.OPT_MMAP(eval s)rest=Some es ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->YhvE s z d h v) ->Calls E f(Var Local p::rest)E(Some(Step p)).
Proof.
intros In Hk K P s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho).
destruct(high_value s1 hp rows R out Q records zones d0 E s p c k S In Hk)as(d&Lp&Bd).
cbn[extra.OPT_MMAP]in Args;cbn[eval]in Args;rewrite Lp in Args;destruct(extra.OPT_MMAP(eval s)rest)as[es|]eqn:Es in Args;[|discriminate Args];injection Args as<-.
pose proof(P s z _ b ls rt v d h es(proj1 En)H(proj2(Yhux s1 hp R out records zones s h En H))ltac:(unfold near;lia)eq_refl Es Look Run)as Po.
destruct(YhvG s z ls b _ h d v En H Run(proj1 Bd)Po)as(Ez&Hz);destruct Po as(w& -> &W1&_).
split;[exact Ez|exists h;split;[exact Hz|split;[exact Ho|]]].
exists d,w;split;[exact Lp|split;[reflexivity|split;[exact(proj1 Bd)|exact W1]]].
Qed.
Lemma YhvH(s z:state 64 F)ls d h v:YhuC(set_locals ls(dec_clock s))z d v ->YhvE s z d h v.
Proof. intros(w&V&_&A&B&G&K);exists w;split;[exact V|split;[exact A|split;[exact B|split;[exact G|intros a Ha _;exact(K a Ha)]]]]. Qed.
Lemma YhvI E p c k e:List.In(p,c)E ->high c=Some k ->k<=4096 ->wordy e ->Calls E(strlit "rlp_encode_word")[Var Local p;e]E(Some(Step p)).
Proof.
intros In Hk K We;refine(put_call E p c k _ _ In Hk K _);intros s z vs b ls rt v d h es M H Hl Nr ->Es Look Run.
cbn[extra.OPT_MMAP]in Es;destruct(eval s e)as[x|]eqn:Ex in Es;[|discriminate Es];injection Es as<-;destruct(We F s x Ex)as(w& ->).
enter M Look "rlp_encode_word" [(strlit "dst",One);(strlit "w",One)](Yh guestFn_rlp_encode_word)One.
match type of Run with evaluate(_,?u)=_=>exact(YhvH s z _ d h v(YhuF u z d w v M eq_refl eq_refl Nr Run))end.
Qed.
Lemma YhvJ E p c k e n:List.In(p,c)E ->high c=Some k ->k<=4096 ->wordy n ->Calls E(strlit "rlp_encode_bytes")[Var Local p;e;n]E(Some(Step p)).
Proof.
intros In Hk K We;refine(put_call E p c k _ _ In Hk K _);intros s z vs b ls rt v d h es M H Hl Nr ->Es Look Run.
cbn[extra.OPT_MMAP]in Es;destruct(eval s e)as[y|]in Es;[|discriminate Es];destruct(eval s n)as[x|]eqn:Ex in Es;[|discriminate Es];injection Es as<-;destruct(We F s x Ex)as(w& ->).
enter M Look "rlp_encode_bytes" [(strlit "dst",One);(strlit "src",One);(strlit "n",One)](Yh guestFn_rlp_encode_bytes)One.
match type of Run with evaluate(_,?u)=_=>exact(YhvH s z _ d h v(YhuH u z d w v M eq_refl eq_refl Nr Run))end.
Qed.
Lemma YhvK E p c k e:List.In(p,c)E ->high c=Some k ->k<=4096 ->Calls E(strlit "rlp_put_u256")[Var Local p;e]E(Some(Step p)).
Proof.
intros In Hk K;refine(put_call E p c k _ _ In Hk K _);intros s z vs b ls rt v d h es M H Hl Nr ->Es Look Run.
cbn[extra.OPT_MMAP]in Es;destruct(eval s e)as[x|]in Es;[|discriminate Es];injection Es as<-.
enter M Look "rlp_put_u256" [(strlit "dst",One);(strlit "v",Comb[One;One;One;One])](Yh guestFn_rlp_put_u256)One.
match type of Run with evaluate(_,?u)=_=>destruct(YhuK u z d x h v M eq_refl eq_refl Nr H Hl Run)as(w& -> &_&A&B&G&Kp)end.
exists w;split;[reflexivity|split;[exact A|split;[exact B|split;[exact G|exact Kp]]]].
Qed.
  Lemma YhvL(s z:state 64 F)ls b r h h':enc s ->Yn s h ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->globals z=globals s|+(strlit "heap_ptr",ValWord h') ->w2n hp<=w2n h'<=w2n Yy ->(forall a,w2n a+8<=w2n hp ->memory z a=memory s a) ->enc z/\Yn z h'.
Proof.
intros E H Run Gl Hh Kp;destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_&_&_&Ck&_).
assert(Hz:Yn z h')by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)]).
split;[|exact Hz].
refine(Yhuv s1 hp R out records zones s z h' E Ck Dm Bm _ Hz Hh _);[|intros a(A&_);exact(Kp a A)].
intros k Nk;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _)as[X0|_];[exfalso;exact(Nk(eq_sym X0))|reflexivity].
Qed.
Lemma mark_run(s t:state 64 F)h v:Yn s h ->evaluate(Yh guestFn_heap_mark,s)=(Some(panSem.Return v),t) ->v=ValWord h/\Yj t=Yj s.
Proof.
intros H Run;split;[|exact(Ykz _ _ _ _ Run)].
pose proof(QtM.YeM1 _ _ _ _ Run)as Ev;cbn[eval]in Ev;unfold Yn in H;rewrite H in Ev;injection Ev as<-;reflexivity.
Qed.
Lemma YhvM E:Calls E(strlit "heap_mark")[]E(Some Mark).
Proof.
intros s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho);cbn in Args;injection Args as<-;pose proof(proj1 En)as M.
enter M Look "heap_mark" (@nil(mlstring*shape))(Yh guestFn_heap_mark)One.
match type of Run with evaluate(_,?u)=_=>destruct(mark_run u z h v H Run)as(-> &Fr)end.
destruct(Yhv4 s1 hp R out records zones s z _ _ _ En Run(Yhv7 _ _ Fr))as(Ez&Hz).
split;[exact Ez|exists h;split;[exact(Hz h H)|split;[exact Ho|]]].
exists h;split;[reflexivity|exact(Yhux s1 hp R out records zones s h En H)].
Qed.
Lemma YhvN E L h h':holds s1 hp rows R Q records d0 E L h ->holds s1 hp rows R Q records d0(unkeyed E)L h'.
Proof.
intros Ho x c In;unfold unkeyed in In;apply List.filter_In in In as(In&Nk);destruct(Ho x c In)as(v&Lv&D);exists v;split;[exact Lv|].
destruct c;cbn[snd]in Nk;try discriminate Nk;exact D.
Qed.
Lemma YhvO E x:List.In(x,Mark)E ->Calls E(strlit "heap_release")[Var Local x](unkeyed E)None.
Proof.
intros In s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho);destruct(Ho x _ In)as(xv&Lx& (m& -> &Bm));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx in Args;injection Args as<-.
enter M Look "heap_release" [(strlit "m",One)](Yh guestFn_heap_release)One.
match type of Run with evaluate(_,?u)=_=>destruct(Yhtq u z m v eq_refl Run)as(Me&Gl)end.
destruct(YhvL s z _ _ _ h m En H Run Gl Bm(fun a _=>f_equal(fun g=>g a)Me))as(Ez&Hz).
split;[exact Ez|exists m;split;[exact Hz|split;[exact(YhvN E _ h m Ho)|exact I]]].
Qed.
Lemma YhvP E e:wordy e ->Calls E(strlit "alloc")[e]E(Some(Hi 0)).
Proof.
intros We s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho);pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP]in Args;destruct(eval s e)as[x|]eqn:Ex in Args;[|discriminate Args];injection Args as<-;destruct(We F s x Ex)as(n& ->).
enter M Look "alloc" [(strlit "n",One)](Yh guestFn_alloc)One.
match type of Run with evaluate(_,?u)=_=>destruct(Yd8 u z n v(proj1 M)eq_refl Run)as(p&Hp&Grow&Top& -> &Me&Gl)end.
change(Yn s p)in Hp;pose proof(Yhuw s h p H Hp)as Eh;subst p.
pose proof(Yhux s1 hp R out records zones s h En H)as Hh;specialize(Grow(proj2 Hh)).
destruct(YhvL s z _ _ _ h _ En H Run Gl ltac:(lia)(fun a _=>f_equal(fun g=>g a)Me))as(Ez&Hz).
split;[exact Ez|exists(Yac h n);split;[exact Hz|split;[exact(YhuQ s1 hp rows R Q records d0 E _ h(Yac h n)ltac:(lia)Ho)|]]].
exists h;split;[reflexivity|rewrite YhuD;rewrite YhvF in Hh;lia].
Qed.
  Lemma YhvQ(s z:state 64 F)tab n st h v w:enc s ->Yn s h ->Yl s tab 8=Word st ->Yl s tab 24=Word n ->w<=w2n st ->w2n n*w2n st+88<=w2n hp ->w2n n<=2952790016 ->forall ls,FLOOKUP ls(strlit "t")=Some(ValWord tab) ->evaluate(Yh guestFn_htab_keys,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->exists top,v=panSem.RStruct[ValWord h;ValWord n] /\enc z/\Yn z top/\w2n h+w2n n*w<=w2n top/\w2n h<=w2n top.
Proof.
intros E H C8 C24 Wd End Nn ls Lt Run;pose proof(Yhux s1 hp R out records zones s h E H)as Hh;pose proof YhvF as Lv.
destruct(Yhuj(set_locals ls(dec_clock s))z tab h n st v(proj1 E)H(proj2 Hh)Lt C8 C24 ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(top& -> &Top&Gl&_&_&Kp).
destruct(YhvL s z _ _ _ h top E H Run Gl ltac:(lia)ltac:(intros a A;apply Kp;lia))as(Ez&Hz).
exists top;split;[reflexivity|split;[exact Ez|split;[exact Hz|split;nia]]].
Qed.
Lemma YhvR(s z:state 64 F)p n esz h v ls:enc s ->Yn s h ->FLOOKUP ls(strlit "p")=Some(ValWord p) ->FLOOKUP ls(strlit "n")=Some(ValWord n) ->FLOOKUP ls(strlit "esz")=Some(ValWord esz) ->0<w2n esz<=64 ->((exists m,sortable s1 R out records zones p m/\w2n n*w2n esz<=m/\w2n p+m<=w2n hp) \/(w2n hp<=w2n p/\w2n p+w2n n*w2n esz<=w2n h)) ->evaluate(Yh guestFn_sort_elems,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->enc z/\Yn z h.
Proof.
intros E H Lp Ln Le Be Where Run;pose proof(Yhux s1 hp R out records zones s h E H)as Hh;pose proof YhvF as Lv.
assert(End:w2n p+w2n n*w2n esz<=w2n h)by(destruct Where as[(m&_&A&B)|(_&B)];lia).
destruct(Yhts(set_locals ls(dec_clock s))z p n esz h v(proj1 E)H Lp Ln Le Be ltac:(nia)End(proj2 Hh)Run)as(Gl&Dm&Kp).
change(globals z=globals s)in Gl;change(memaddrs z=memaddrs s)in Dm.
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bm&_&_&_&Ck&_).
assert(Hz:Yn z h)by(unfold Yn;rewrite Gl;exact H).
split;[|exact Hz].
refine(Yhuv s1 hp R out records zones s z h E Ck Dm Bm _ Hz Hh _);[intros k _;rewrite Gl;reflexivity|].
intros a(A&Arr);apply Kp;split;[|lia].
destruct Where as[(m&Sm&A1&B1)|(B1&_)];[specialize(Arr p m Sm);lia|left;lia].
Qed.
Lemma YhvS s p q:enc s ->Q p q ->exists st n,Yl s(Yo q)8=Word st/\Yl s(Yo q)24=Word n/\32<=w2n st/\w2n n*w2n st+88<=w2n hp/\w2n n<=2952790016.
Proof.
intros E Hq;destruct(Yhv3 X s1 hp acc rows R out Q Rd q _(read_ready _ _ _ _ _(proj2(proj2 Rd))p q Hq))as(st&n&C8&C24&A&B&C&D).
assert(Aw:away s1 R out records zones(Yo q)88)by(refine(YhtM X Y s1 hp acc rows R out Q parts records zones Rd Wc p q _ _ Hq _);left;split;reflexivity).
exists st,n;rewrite!(Yhtx s1 hp R out records zones s(Yo q)88 _ E Aw C)by lia;exact(conj C8(conj C24(conj A(conj B D)))).
Qed.
Lemma YhvT s p r:enc s ->rows p r ->exists st n,Yl s(Yo r)8=Word st/\Yl s(Yo r)24=Word n/\32<=w2n st/\w2n n*w2n st+88<=w2n hp/\w2n n<=2952790016.
Proof.
intros E Hq;destruct(proj1(proj1(proj1(proj1 Rd)))p r Hq)as(_&_&Rs&_);destruct(Yhv3 X s1 hp acc rows R out Q Rd r _ Rs)as(st&n&C8&C24&A&B&C&D).
assert(Aw:away s1 R out records zones(Yo r)88)by(refine(YhtN X Y s1 hp acc rows R out Q parts records zones Rd Wc p r _ _ Hq _);left;split;reflexivity).
exists st,n;rewrite!(Yhtx s1 hp R out records zones s(Yo r)88 _ E Aw C)by lia;exact(conj C8(conj C24(conj A(conj B D)))).
Qed.
Lemma YhvU E x:List.In(x,Reads)E ->Calls E(strlit "htab_keys")[Var Local x]E(Some(Keys 32)).
Proof.
intros In s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho);destruct(Ho x _ In)as(xv&Lx& (p&q&Hq& ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx in Args;injection Args as<-.
enter M Look "htab_keys" [(strlit "t",One)](Yh guestFn_htab_keys)(Comb[One;One]).
destruct(YhvS s p q En Hq)as(st&n&C8&C24&A&B&C).
match type of Run with evaluate(_,set_locals ?l _)=_=>destruct(YhvQ s z _ n st h v 32 En H C8 C24 A B C l eq_refl Run)as(top& -> &Ez&Hz&T1&T2)end.
split;[exact Ez|exists top;split;[exact Hz|split;[exact(YhuQ s1 hp rows R Q records d0 E _ h _ T2 Ho)|]]].
exists h,n;split;[reflexivity|split;[exact(proj1(Yhux s1 hp R out records zones s h En H))|exact T1]].
Qed.
Lemma YhvV s:enc s ->exists n,Yl s acc 8=Word(n2w 24) /\Yl s acc 24=Word n/\w2n n*24+88<=w2n hp/\w2n n<=2952790016.
Proof.
intros E;pose proof(proj1(proj2 Rd))as(_&Base&AS);destruct(YGp _ _ _ _ _ AS)as(ks&ns&ord&half&At).
assert(Lim:w2n hp<=2952790016)by exact(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj1 Rd))))))))).
assert(Ly:exists n cap,YdN s1 acc ks ns ord n 20 24 cap/\w2n ord+(cap+1)*8<=w2n hp).
{ destruct At as[(L&_&_&_&_&_&_&End&_)|(pos&next&_& (L&_) &_&_&_&_&_&_&End&_)].
- exists(n2w 0),(2*half);exact(conj L End).
- destruct L as(L&_);exists pos,(2*half);exact(conj L End). }
destruct Ly as(n&cap& ((A1&A2&A3) &L1&L2&L3&L4&_&S8&_&_&S24&_) &End).
assert(Aw:away s1 R out records zones acc 88).
{ refine(YhtK X Y s1 hp acc rows R out Q parts records zones Rd Wc acc 88(or_introl _)).
refine(YhtE s1 hp acc parts _ _ _ ks ns ord half acc 88(proj1(proj2(proj2(proj2(proj2(proj1 Wc))))))At _);left;split;reflexivity. }
exists n;rewrite!(Yhtx s1 hp R out records zones s acc 88 _ E Aw ltac:(lia))by lia.
split;[exact(proj2 S8)|split;[exact(proj2 S24)|lia]].
Qed.
Lemma YhvW E:Calls E(strlit "htab_keys")[Var Global(strlit "bal_accounts")]E(Some(Keys 24)).
Proof.
intros s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho);pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite(YhvC X s1 hp acc rows R out Q records zones Rd s En)in Args;injection Args as<-.
enter M Look "htab_keys" [(strlit "t",One)](Yh guestFn_htab_keys)(Comb[One;One]).
destruct(YhvV s En)as(n&C8&C24&B&C).
match type of Run with evaluate(_,set_locals ?l _)=_=>destruct(YhvQ s z acc n(n2w 24)h v 24 En H C8 C24 ltac:(reflexivity)B C l eq_refl Run)as(top& -> &Ez&Hz&T1&T2)end.
split;[exact Ez|exists top;split;[exact Hz|split;[exact(YhuQ s1 hp rows R Q records d0 E _ h _ T2 Ho)|]]].
exists h,n;split;[reflexivity|split;[exact(proj1(Yhux s1 hp R out records zones s h En H))|exact T1]].
Qed.
Lemma YhvX(s:state 64 F)(p n esz:word 64)(kind tmp:panSem.v 64)b ls rt:mapped s ->lookup_code(code s)(strlit "sort_elems")[ValWord p;ValWord n;ValWord esz;kind;tmp]=Some(b,(ls,rt)) ->b=Yh guestFn_sort_elems/\FLOOKUP ls(strlit "p")=Some(ValWord p) /\FLOOKUP ls(strlit "n")=Some(ValWord n) /\FLOOKUP ls(strlit "esz")=Some(ValWord esz).
Proof.
intros M Look.
enter M Look "sort_elems" [(strlit "p",One);(strlit "n",One);(strlit "esz",One);(strlit "kind",One);(strlit "tmp",One)](Yh guestFn_sort_elems)One.
repeat split.
Qed.
Lemma YhvY(s:state 64 F)(a b e c d:exp 64)vs(p n w:word 64):eval s a=Some(ValWord p) ->eval s b=Some(ValWord n) ->eval s e=Some(ValWord w) ->extra.OPT_MMAP(eval s)[a;b;e;c;d]=Some vs ->exists k t,vs=[ValWord p;ValWord n;ValWord w;k;t].
Proof.
intros A B C Args;cbn[extra.OPT_MMAP]in Args;rewrite A,B,C in Args;destruct(eval s c)as[k|]in Args;[|discriminate Args];destruct(eval s d)as[t|]in Args;[|discriminate Args];injection Args as<-;exists k,t;reflexivity.
Qed.
  Lemma YhvZ E l b n w c t:List.In(b,Dat l w)E ->List.In(n,Cnt l w)E ->Calls E(strlit "sort_elems")[Var Local b;Var Local n;panLang.Const(n2w w);c;t]E None.
Proof.
intros Ib In s vs p ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho).
destruct(Ho b _ Ib)as(bv&Lb& (lw&bw&Ll&Is& -> &C0));destruct(Ho n _ In)as(nv&Ln& (lw' &nw&Ll' &_& -> &C8)).
rewrite Ll in Ll';injection Ll' as<-.
destruct(Yhv1 X Y s1 hp acc rows R out Q parts records zones Rd Wc lw w Is)as(b' &c' &cap&D0&D8&Le&Wb&Srt&End).
rewrite C0 in D0;injection D0 as<-;rewrite C8 in D8;injection D8 as ->.
destruct(YhvY s(Var Local b)(Var Local n)(panLang.Const(n2w w))c t vs bw(n2w c')(n2w w)Lb Ln eq_refl Args)as(k&t' & ->).
destruct(YhvX s _ _ _ _ _ _ _ _(proj1 En)Look)as(-> &Lp' &Ln' &Le').
pose proof(Yhux s1 hp R out records zones s h En H)as Hh;rewrite YhvF in Hh.
assert(Wv:w2n(n2w w:word 64)=w)by(apply Yhur;lia).
assert(Cv:w2n(n2w c':word 64)=c')by(apply Yhur;nia).
assert(Fit:w2n(n2w c':word 64)*w2n(n2w w:word 64)<=cap*w)by(rewrite Wv,Cv;nia).
destruct(YhvR s z bw(n2w c')(n2w w)h v ls En H Lp' Ln' Le' ltac:(lia)(or_introl(ex_intro _(cap*w)(conj Srt(conj Fit End))))Run)as(Ez&Hz).
split;[exact Ez|exists h;exact(conj Hz(conj Ho I))].
Qed.
Lemma Yhva(s:state 64 F)x(o n:word 64):FLOOKUP(locals s)x=Some(panSem.RStruct[ValWord o;ValWord n]) ->eval s(RField 0(Var Local x))=Some(ValWord o) /\eval s(RField 1(Var Local x))=Some(ValWord n).
Proof. intros L;cbn[eval];rewrite L;split;reflexivity. Qed.
  Lemma Yhvb E x w c t:0<w<=64 ->List.In(x,Keys w)E ->Calls E(strlit "sort_elems")[RField 0(Var Local x);RField 1(Var Local x);panLang.Const(n2w w);c;t]E None.
Proof.
intros Bw Ix s vs p ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho).
destruct(Ho x _ Ix)as(xv&Lx& (o&n& -> &Lo&End));destruct(Yhva s x o n Lx)as(E0&E1).
destruct(YhvY s(RField 0(Var Local x))(RField 1(Var Local x))(panLang.Const(n2w w))c t vs o n(n2w w)E0 E1 eq_refl Args)as(k&t' & ->).
destruct(YhvX s _ _ _ _ _ _ _ _(proj1 En)Look)as(-> &Lp' &Ln' &Le').
assert(Wv:w2n(n2w w:word 64)=w)by(apply Yhur;lia).
rewrite<-Wv in End;destruct(YhvR s z o n(n2w w)h v ls En H Lp' Ln' Le' ltac:(lia)(or_intror(conj Lo End))Run)as(Ez&Hz).
split;[exact Ez|exists h;exact(conj Hz(conj Ho I))].
Qed.
Lemma Yhvc E x y c t:List.In(x,Keys 32)E ->List.In(y,Under x)E ->Calls E(strlit "sort_elems")[RField 0(Var Local x);Var Local y;panLang.Const(n2w 32);c;t]E None.
Proof.
intros Ix Iy s vs p ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho).
destruct(Ho x _ Ix)as(xv&Lx& (o&n& -> &Lo&End));destruct(Ho y _ Iy)as(yv&Ly& (o' &n' &k&Lx' & -> &Kn)).
rewrite Lx in Lx';injection Lx' as<- <-;destruct(Yhva s x o n Lx)as(E0&_).
destruct(YhvY s(RField 0(Var Local x))(Var Local y)(panLang.Const(n2w 32))c t vs o k(n2w 32)E0 Ly eq_refl Args)as(k' &t' & ->).
destruct(YhvX s _ _ _ _ _ _ _ _(proj1 En)Look)as(-> &Lp' &Ln' &Le').
assert(End':w2n o+w2n k*w2n(n2w 32:word 64)<=w2n h)by(change(w2n(n2w 32:word 64))with 32;lia).
destruct(YhvR s z o k(n2w 32)h v ls En H Lp' Ln' Le' ltac:(change(w2n(n2w 32:word 64))with 32;lia)(or_intror(conj Lo End'))Run)as(Ez&Hz).
split;[exact Ez|exists h;exact(conj Hz(conj Ho I))].
Qed.
Lemma Yhvd E x y:List.In(x,Stor)E ->Calls E(strlit "sorted_keys32")[Var Local x;Var Local y]E(Some(Keys 32)).
Proof.
intros In s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho);destruct(Ho x _ In)as(xv&Lx& (p&r&Hr& ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx in Args;destruct(FLOOKUP(locals s)y)as[tv|]in Args;[|discriminate Args];injection Args as<-.
enter M Look "sorted_keys32" [(strlit "t",One);(strlit "tmp",One)](Yh guestFn_sorted_keys32)(Comb[One;One]).
change(Yh guestFn_sorted_keys32)with(DecCall(strlit "k")(Comb[One;One])(strlit "htab_keys")[Var Local(strlit "t")] (Seq(panLang.Call(Some(None,None))(strlit "sort_elems")[RField 0(Var Local(strlit "k"));RField 1(Var Local(strlit "k"));panLang.Const(n2w 32);panLang.Const(n2w 2);Var Local(strlit "tmp")]) (panLang.Return(Var Local(strlit "k")))):prog 64)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs1&b1&l1&rt1&kv&z1&u1&Args1&Look1&Ks&Run1&Ef);clear Run.
set(s0:=set_locals _(dec_clock s))in*.
assert(E0:enc s0)by exact(Yhtu s1 hp R out records zones s s0 eq_refl eq_refl En).
pose proof(proj1 E0)as M0;change(Some[ValWord(Yo r)]=Some vs1)in Args1;injection Args1 as<-.
enter M0 Look1 "htab_keys" [(strlit "t",One)](Yh guestFn_htab_keys)(Comb[One;One]).
destruct(YhvT s0 p r E0 Hr)as(st&n&C8&C24&A&B&C).
match type of Ks with evaluate(_,set_locals ?l _)=_=>destruct(YhvQ s0 z1 _ n st h kv 32 E0 H C8 C24 A B C l eq_refl Ks)as(top& -> &E1&H1&T1&T2)end.
set(s2:=set_var _ _ _)in Run1.
assert(E2:enc s2)by exact(Yhtu s1 hp R out records zones z1 s2 eq_refl eq_refl E1).
assert(Lk:FLOOKUP(locals s2)(strlit "k")=Some(panSem.RStruct[ValWord h;ValWord n]))by(unfold s2;looks;reflexivity).
lazymatch type of Run1 with evaluate(Seq ?a ?b,_)=_=>destruct(YaG a b _ _ _ eq_refl Run1)as(s3&Srt&Last)end;clear Run1.
destruct(Yhsz _ _ _ _ Srt)as(vs2&b2&l2&rt2&sv&z2&Args2&Look2&_&Srun&_& ->).
destruct(Yhva s2 _ h n Lk)as(F0&F1).
destruct(YhvY s2(RField 0(Var Local(strlit "k")))(RField 1(Var Local(strlit "k")))(panLang.Const(n2w 32))_ _ vs2 h n(n2w 32)F0 F1 eq_refl Args2)as(k' &t' & ->).
destruct(YhvX s2 _ _ _ _ _ _ _ _(proj1 E2)Look2)as(-> &Lp' &Ln' &Le').
pose proof(Yhux s1 hp R out records zones s h En H)as Hh.
destruct(YhvR s2 z2 h n(n2w 32)top sv l2 E2 H1 Lp' Ln' Le' ltac:(change(w2n(n2w 32:word 64))with 32;lia)(or_intror(conj(proj1 Hh)T1))Srun)as(E3&H3).
pose proof(Ykz _ _ _ _ Last)as Fr;pose proof(evaluate_invariants _ _ _ _ Last)as(_&_&_&_&_&_&Ck&_).
pose proof(QtM.YeM1 _ _ _ _ Last)as Ev;change(FLOOKUP(locals s2)(strlit "k")=Some v)in Ev;rewrite Lk in Ev;injection Ev as<-.
assert(Eu:enc u1)by exact(Yhtu s1 hp R out records zones z2 u1 Ck Fr E3).
pose proof(f_equal(@globals _ _)Fr)as Gu;change(globals u1=globals z2)in Gu.
split;[exact(YhuV s1 hp R out records zones s0 u1 _ Eu)|exists top;split;[|split;[exact(YhuQ s1 hp rows R Q records d0 E _ h _ T2 Ho)|]]].
- change(Yn u1 top);unfold Yn;rewrite Gu;exact H3.
- exists h,n;split;[reflexivity|split;[exact(proj1 Hh)|exact T1]].
Qed.
End Encoding.
End QcJX.
Module QcJY.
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
Import QN QT QU Qbe Qf0 Qae QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QU QQ Qae Qab Qax QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QiF QaC Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO Qat QCf QAW QQ.
Import QcJM QcJI QeS QaC QwW QcJL.
Import QZ7.
Import QcJQ QcJR QcJT Qd0 Qax.
Import QcJU Qab Qae.
Import QcJW Q4b Qjy.
Import QcJX Qoe.
Lemma word_assoc(a b c:word 64):(a+(b+c))%w=((a+b)+c)%w.
Proof. apply word_eq_w2n;rewrite !YhtD,N.Div0.add_mod_idemp_r,N.Div0.add_mod_idemp_l,N.add_assoc;reflexivity. Qed.
Lemma Yhve {F}(s:state 64 F)(k:panSem.v 64)b ls rt:mapped s ->lookup_code(code s)(strlit "rlp_list_header_len")[k]=Some(b,(ls,rt)) ->exists w,k=ValWord w.
Proof.
intros M Look.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Sh in Look;[clear Look|discriminate Look].
destruct k as[[k]|ks|nm ks];[exists k;reflexivity| |].
all:apply andb_true_iff in Sh as(_&Sh);apply bool_decide_spec in Sh;inversion Sh;subst;repeat match goal with H:LIST_REL _(_::_)(_::_)|-_=>inversion H;clear H;subst end;cbn in*;discriminate.
Qed.
Definition stable hl(e:exp 64):=forall F(s s':state 64 F),(forall y,y<>hl ->FLOOKUP(locals s')y=FLOOKUP(locals s)y) ->eval s' e=eval s e.
Lemma Yhvf hl x:x<>hl ->stable hl(Var Local x).
Proof. intros Ne F s s' L;cbn[eval];exact(L x Ne). Qed.
Lemma Yhvg hl a b k:a<>hl ->b<>hl ->stable hl(Op asm.Sub[Var Local a;Op asm.Add[Var Local b;panLang.Const k]]).
Proof. intros A B F s s' L;cbn[eval extra.OPT_MMAP];rewrite(L a A),(L b B);reflexivity. Qed.
Lemma Yhvh o es:wordy(Op o es).
Proof. intros F s v H;exact(op_word s o es v H). Qed.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAR).
Hypothesis Rd:Yqa X s1 hp acc rows R out Q.
Hypothesis Wc:YA3 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(YhuN s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Lemma Yhvi(s z:state 64 F)ls b r h:enc s ->Yn s h ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->globals z=globals s -> (forall a,w2n a+8<=w2n hp ->memory z a=memory s a) ->enc z/\Yn z h.
Proof.
intros E H Run Gl Kp;destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_&_&_&Ck&_).
pose proof(Yhux s1 hp R out records zones s h E H)as Hh.
assert(Hz:Yn z h)by(unfold Yn;rewrite Gl;exact H).
split;[|exact Hz].
refine(Yhuv s1 hp R out records zones s z h E Ck Dm Bm _ Hz Hh _);[intros k _;rewrite Gl;reflexivity|intros a(A&_);exact(Kp a A)].
Qed.
Lemma Yhvj E(s z:state 64 F)h h':Yn s h ->Yn z h' ->w2n h<=w2n h' ->enc z ->Sem E s ->Sem E(set_locals(locals s)z).
Proof.
intros H H' Le Ez(_&h0&H0&Ho);pose proof(Yhuw s h h0 H H0)as Eh;subst h0.
split;[exact(Yhtu s1 hp R out records zones z(set_locals(locals s)z)eq_refl eq_refl Ez)|exists h';split;[exact H'|exact(YhuQ s1 hp rows R Q records d0 E _ h h' Le Ho)]].
Qed.
  Definition moved hl q N rest:prog 64:=Seq(Call(Some(None,None))(strlit "memcpy")[Op asm.Add[Var Local q;Var Local hl];Op asm.Add[Var Local q;panLang.Const(n2w 9)];N]) (Seq(Call(Some(None,None))(strlit "rlp_encode_list_header")[Var Local q;N])rest).
Definition Yhvk E hl q N rest E' (V:panSem.v 64->Prop):=forall(s t:state 64 F)r d w n,Sem(drop hl E)s ->Ya s q d ->Ya s hl w ->eval s N=Some(ValWord n) ->w2n hp<=w2n d ->w2n d+w2n w+w2n n<=heapEnd+31 ->evaluate(rest,s)=(r,t) ->(r=None ->Sem E' t) /\forall v,r=Some(panSem.Return v) ->enc t/\V v.
Lemma seq_split a b(s t:state 64 F)r:evaluate(Seq a b,s)=(r,t) ->ordinary_with_bytes a=true ->r=None \/(exists v,r=Some(panSem.Return v)) ->exists u,evaluate(a,s)=(None,u) /\evaluate(b,u)=(r,t).
Proof.
intros Run Ord Ok;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(a,s))as[[x|]u]eqn:Ra in Run;[|exists u;split;[exact Ra|exact Run]].
injection Run as<- <-;exfalso;destruct Ok as[Bad|(v&Bad)];[discriminate Bad|injection Bad as ->;exact(YfU a Ord _ _ _ Ra)].
Qed.
Lemma Yhvl E hl q c k N rest E' V(s t:state 64 F)r w n:List.In(q,c)(drop hl E) ->high c=Some k ->k<=4000 ->q<>hl ->Yhvk E hl q N rest E' V ->Sem(drop hl E)s ->Ya s hl w ->w2n w<=9 ->eval s N=Some(ValWord n) ->(forall s':state 64 F,locals s'=locals s ->eval s' N=eval s N) ->r=None \/(exists v,r=Some(panSem.Return v)) ->evaluate(moved hl q N rest,s)=(r,t) ->(r=None ->Sem E' t) /\forall v,r=Some(panSem.Return v) ->enc t/\V v.
Proof.
intros Iq Hk K Ne Rest S Lw W9 En9 Stb Ok Run;pose proof YhuD as He.
destruct(high_value s1 hp rows R out Q records zones d0 _ s q c k S Iq Hk)as(d&Lq&Bd).
destruct(seq_split _ _ s t r Run eq_refl Ok)as(s2&Cp&Run1);destruct(seq_split _ _ s2 t r Run1 eq_refl Ok)as(s3&Hd&Run2);clear Run Run1.
destruct(Yhsz _ _ _ _ Cp)as(vs&b&ls&rt&v1&z1&Args&Look&_&Body&_& ->).
pose proof(Yhun s(Var Local q)(Var Local hl)d w Lq Lw)as A1;pose proof(Yhum s(Var Local q)(n2w 9)d Lq)as A2.
cbn[extra.OPT_MMAP]in Args;rewrite A1,A2,En9 in Args;injection Args as<-;pose proof S as(Es&h&H&Ho);pose proof(proj1 Es)as M.
enter M Look "memcpy" [(strlit "dst",One);(strlit "src",One);(strlit "n",One)](Yh guestFn_memcpy)One.
assert(Up:w2n(d+w)%w=w2n d+w2n w)by(apply Yhuq;lia).
match type of Body with evaluate(_,?u)=_=>destruct(YhuI u z1(d+w)%w n v1 M eq_refl eq_refl ltac:(unfold near;lia)Body)as(End&Gl&Kp)end.
destruct(Yhvi s z1 _ _ _ h Es H Body Gl ltac:(intros a A;apply Kp;lia))as(E1&H1).
pose proof(Yhvj _ s z1 h h H H1 ltac:(lia)E1 S)as S2;clear Body.
destruct(Yhsz _ _ _ _ Hd)as(vs2&b2&ls2&rt2&v2&z2&Args&Look2&_&Body&_& ->).
pose proof(proj1 S2)as Es2;pose proof(proj1 Es2)as M2.
cbn[extra.OPT_MMAP]in Args;rewrite(Stb(set_locals(locals s)z1)eq_refl),En9 in Args;change(eval(set_locals(locals s)z1)(Var Local q))with(FLOOKUP(locals s)q)in Args;rewrite Lq in Args;injection Args as<-.
enter M2 Look2 "rlp_encode_list_header" [(strlit "dst",One);(strlit "payload_len",One)](Yh guestFn_rlp_encode_list_header)One.
match type of Body with evaluate(_,?u)=_=>destruct(YhuG u z2 d n v2 M2 eq_refl eq_refl ltac:(unfold near;lia)Body)as(w2&_&_&_&In&Gl2&Kp2)end.
destruct(Yhvi(set_locals(locals s)z1)z2 _ _ _ h Es2 H1 Body Gl2 ltac:(intros a A;apply Kp2;lia))as(E2&H2).
pose proof(Yhvj _(set_locals(locals s)z1)z2 h h H1 H2 ltac:(lia)E2 S2)as S3.
refine(Rest _ t r d w n S3 Lq Lw _(proj1 Bd)_ Run2);[match goal with|-eval ?x N=_=>rewrite(Stb x eq_refl)end;exact En9|lia].
Qed.
Lemma Yhvm E args:Calls E(strlit "rlp_list_header_len")args E None.
Proof.
apply Yhv5;intros s z vs b ls rt v M Look Run;rewrite(proj1 M)in Look.
exact(YbEU YbEV YbEW(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)Run).
Qed.
Lemma Yhvn E hl q c k N rest E' V:List.In(q,c)(drop hl E) ->high c=Some k ->k<=4000 ->q<>hl ->stable hl N ->Yhvk E hl q N rest E' V ->Triple E(DecCall hl One(strlit "rlp_list_header_len")[N](moved hl q N rest))(drop hl E')V.
Proof.
intros Iq Hk K Ne St Rest s t r S Run.
assert(Go:forall vs b ls rt v z u r0,r0=None \/(exists v0,r0=Some(panSem.Return v0)) ->extra.OPT_MMAP(eval s)[N]=Some vs ->lookup_code(code s)(strlit "rlp_list_header_len")vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->evaluate(moved hl q N rest,set_var hl v(set_locals(locals s)z))=(r0,u) -> (r0=None ->Sem E' u) /\forall v0,r0=Some(panSem.Return v0) ->enc u/\V v0).
{ intros vs b ls rt v z u r0 Ok Args Look Body Sub.
destruct(Yhvm E[N]s vs b ls rt v z S Args Look Body)as(Ez&h&H&Ho&_).
pose proof(Yhub s1 hp rows R out Q records zones d0 E s z hl v None h Ez H Ho I eq_refl)as S1;cbn[bind]in S1.
cbn[extra.OPT_MMAP]in Args;destruct(eval s N)as[x|]eqn:Ex in Args;[|discriminate Args];injection Args as<-.
pose proof(proj1(proj1 S))as M;destruct(Yhve s x b ls rt M Look)as(n& ->).
enter M Look "rlp_list_header_len" [(strlit "payload_len",One)](Yh guestFn_rlp_list_header_len)One.
match type of Body with evaluate(_,?u0)=_=>destruct(YhuJ u0 z n v M eq_refl Body)as(w& -> &W9)end.
refine(Yhvl E hl q c k N rest E' V _ u r0 w n Iq Hk K Ne Rest S1 _ W9 _ _ Ok Sub).
- unfold Ya;rewrite look;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)].
- rewrite<-Ex;apply St;intros y Ny;rewrite look;destruct(decide _)as[X0|_];[exfalso;exact(Ny(eq_sym X0))|reflexivity].
- intros s' L;apply St;intros y _;rewrite L;reflexivity. }
split.
- intros ->;destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call1&Sub& ->).
apply YhuU;exact(proj1(Go vs b ls rt v z u None(or_introl eq_refl)Args Look Call1 Sub)eq_refl).
- intros w ->;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call1&Sub& ->).
destruct(proj2(Go vs b ls rt v z u _(or_intror(ex_intro _ w eq_refl))Args Look Call1 Sub)w eq_refl)as(Eu&Vw).
split;[exact(YhuV s1 hp R out records zones s u hl Eu)|exact Vw].
Qed.
  Lemma Yhvo(s:state 64 F)q hl N d w n:Ya s q d ->Ya s hl w ->eval s N=Some(ValWord n) ->w2n d+w2n w+w2n n<=heapEnd+31 ->exists e,eval s(Op asm.Add[Var Local q;Var Local hl;N])=Some(ValWord e) /\w2n e=w2n d+w2n w+w2n n.
Proof.
intros Q0 L En B;rewrite YhuD in B;exists((d+w)+n)%w;split.
- cbn[eval extra.OPT_MMAP];rewrite Q0,L,En;cbn;rewrite Yhul,word_assoc;reflexivity.
- rewrite !Yhuq;rewrite ?Yhuq;lia.
Qed.
Lemma Yhvp E hl q N rest E' V:Triple((q,Hi 31)::drop q(drop hl E))rest E' V ->Yhvk E hl q N(Seq(Assign Local q(Op asm.Add[Var Local q;Var Local hl;N]))rest)E' V.
Proof.
intros T s t r d w n S Lq Lw En Dh B Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Assign Local q _,s))as[[x|]u]eqn:Ra in Run.
{ injection Run as<- <-;split;[discriminate|intros v0 Bad;injection Bad as ->;exfalso;exact(YfU(Assign Local q _)eq_refl _ _ _ Ra)]. }
destruct(YF2 _ _ _ _ Ra)as(v&Ev& ->);destruct(Yhvo s q hl N d w n Lq Lw En B)as(e&Ev' &We);rewrite Ev' in Ev;injection Ev as<-.
refine(T _ t r(YhuS s1 hp rows R out Q records zones d0 _ s q _(Hi 31)S eq_refl _)Run);intros h _;exists e;split;[reflexivity|lia].
Qed.
End Encoding.
End QcJY.
Module QcJZ.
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
Import QN QT QU QaO Qa1 Qbe Qf0 QaZ QZ Qae QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QU QZ QQ Qae Qab QaO Qa1 QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QiF QaC Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import QdT.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO Qat QCf QAW QQ.
Import QcJM QcJI QeS QaC QwW.
Import QcJO QZ7.
Import QcJQ QcJR QcJT Qd0.
Import QcJU Qab Qae.
Import QcJW Q4b Qjy.
Import QcJX.
Import QcJY Qy9 QGe QaO QdT Q95 QeS QcJQ.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAR).
Hypothesis Rd:Yqa X s1 hp acc rows R out Q.
Hypothesis Wc:YA3 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(YhuN s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Local Abbreviation Good E e c:=(forall(s:state 64 F)v h,Sem E s ->eval s e=Some v ->Yn s h ->Den(locals s)h c v).
Lemma d_plus E p c k j:List.In(p,c)E ->high c=Some k ->k<=?4096=true ->j<=?4096=true ->Good E(Op asm.Add[Var Local p;panLang.Const(n2w j)])(Hi(k+j)).
Proof.
intros In Hk K J s v h S Ev _;apply N.leb_le in K,J;destruct(high_value s1 hp rows R out Q records zones d0 E s p c k S In Hk)as(d&Lp&Bd);pose proof YhuD as He.
rewrite(Yhum s(Var Local p)(n2w j)d Lp)in Ev;injection Ev as<-;exists(d+n2w j)%w;split;[reflexivity|].
assert(Jv:w2n(n2w j:word 64)=j)by(apply Yhur;lia);rewrite Yhuq;lia.
Qed.
Lemma d_step E p c k w:List.In(p,c)E ->high c=Some k ->List.In(w,Step p)E ->Good E(Op asm.Add[Var Local p;Var Local w])(Hi 31).
Proof.
intros In Hk Iw s v h S Ev _;destruct(Yhuy s1 hp rows R out Q records zones d0 E s w _ S Iw)as(wv&h' &Lw&_& (d&x&Lp& -> &A&B));pose proof YhuD as He.
rewrite(Yhun s(Var Local p)(Var Local w)d x Lp Lw)in Ev;injection Ev as<-;exists(d+x)%w;split;[reflexivity|rewrite Yhuq;lia].
Qed.
Lemma Yhvq E ad off(s:state 64 F)v:List.In(ad,Acct)E ->off+8<=40 ->Sem E s ->eval s(panLang.Load One(Op asm.Add[Var Local ad;panLang.Const(n2w off)]))=Some v ->exists d,Account d/\v=Val(Yl s1 d off).
Proof.
intros In Off S Ev;destruct(Yhuy s1 hp rows R out Q records zones d0 E s ad _ S In)as(av&h&La&_& (d& -> & [->|A]));pose proof(proj1 S)as En.
- exfalso;exact(YhtC s ad off v(proj1 En)La ltac:(lia)Ev).
- exists d;split;[exact A|];rewrite<-(record_words X Y s1 hp acc rows R out Q parts records zones Rd Wc d s off En(proj1 A)Off);exact(Yhup s ad off d v La Ev).
Qed.
Lemma d_stor E ad:List.In(ad,Acct)E ->Good E(panLang.Load One(Op asm.Add[Var Local ad;panLang.Const(n2w 0)]))Stor.
Proof.
intros In s v h S Ev _;destruct(Yhvq E ad 0 s v In ltac:(lia)S Ev)as(d& (_& (r&Hr) &_) & ->);exists d,r;split;[exact Hr|rewrite(row_word X s1 hp acc rows R out Q Rd d r Hr);reflexivity].
Qed.
Lemma Yhvr E ad:List.In(ad,Acct)E ->Good E(panLang.Load One(Op asm.Add[Var Local ad;panLang.Const(n2w 8)]))Reads.
Proof.
intros In s v h S Ev _;destruct(Yhvq E ad 8 s v In ltac:(lia)S Ev)as(d& (_&_&q&Hq) & ->);exists d,q;split;[exact Hq|].
unfold Yl;rewrite(proj1(read_named _ _ _ _ _(proj2(proj2 Rd))d q Hq));reflexivity.
Qed.
Lemma d_list E ad kind:List.In(ad,Acct)E ->Good E(panLang.Load One(Op asm.Add[Var Local ad;panLang.Const(n2w(Yvu kind))]))(Lst(YtM kind)).
Proof.
intros In s v h S Ev _;destruct(Yhvq E ad(Yvu kind)s v In ltac:(destruct kind;cbn;lia)S Ev)as(d& (Rc&_) & ->).
pose proof(proj2(proj2(proj2(proj2(proj2(proj1 Wc))))))as Al.
destruct(catalog_lists _ _ _ _ _ Al d Rc kind)as(l&b&n&cap&Cell&_).
exists l;split;[rewrite Cell;reflexivity|right;left;exists d,kind;exact(conj Rc(conj Cell eq_refl))].
Qed.
Lemma d_got E m:List.In(m,Got)E ->Good E(RField 1(Var Local m))(Lst 40).
Proof.
intros In s v h S Ev _;destruct(Yhuy s1 hp rows R out Q records zones d0 E s m _ S In)as(mv&h' &Lm&_& (f&l& -> &A)).
cbn[eval]in Ev;rewrite Lm in Ev;injection Ev as<-;exists l;split;[reflexivity|destruct A as[A|A];[left;exact A|right;right;exact(conj A eq_refl)]].
Qed.
Lemma Yhvs E l w off(s:state 64 F)v:List.In(l,Lst w)E ->off+8<=24 ->Sem E s ->eval s(panLang.Load One(Op asm.Add[Var Local l;panLang.Const(n2w off)]))=Some v ->exists d,FLOOKUP(locals s)l=Some(ValWord d) /\Islist w d/\v=Val(Yl s1 d off).
Proof.
intros In Off S Ev;destruct(Yhuy s1 hp rows R out Q records zones d0 E s l _ S In)as(av&h&La&_& (d& -> & [->|A]));pose proof(proj1 S)as En.
- exfalso;exact(YhtC s l off v(proj1 En)La ltac:(lia)Ev).
- exists d;split;[exact La|split;[exact A|]];rewrite<-(Yhv0 X Y s1 hp acc rows R out Q parts records zones Rd Wc s d w off En A Off);exact(Yhup s l off d v La Ev).
Qed.
Lemma d_dat E l w:List.In(l,Lst w)E ->Good E(panLang.Load One(Op asm.Add[Var Local l;panLang.Const(n2w 0)]))(Dat l w).
Proof.
intros In s v h S Ev _;destruct(Yhvs E l w 0 s v In ltac:(lia)S Ev)as(d&Ld&Is& ->);destruct(Yhv1 X Y s1 hp acc rows R out Q parts records zones Rd Wc d w Is)as(b&c&cap&C0&_).
exists d,b;rewrite C0;exact(conj Ld(conj Is(conj eq_refl eq_refl))).
Qed.
Lemma d_cnt E l w:List.In(l,Lst w)E ->Good E(panLang.Load One(Op asm.Add[Var Local l;panLang.Const(n2w 8)]))(Cnt l w).
Proof.
intros In s v h S Ev _;destruct(Yhvs E l w 8 s v In ltac:(lia)S Ev)as(d&Ld&Is& ->);destruct(Yhv1 X Y s1 hp acc rows R out Q parts records zones Rd Wc d w Is)as(b&c&cap&_&C8&_).
exists d,(n2w c);rewrite C8;exact(conj Ld(conj Is(conj eq_refl eq_refl))).
Qed.
Lemma t_loop E I g p J rest E' V:withinb I E=true ->ordinary_with_bytes p=true ->ordinary_with_bytes(While g p)=true ->Triple I p J V ->withinb I J=true ->Triple I rest E' V ->Triple E(Seq(While g p)rest)E' V.
Proof.
intros A Op Ow Tp B Tr s t r S Run.
assert(Lp:Triple I(While g p)I V).
{ apply(YhuX s1 hp rows R out Q records zones d0 I g p V Op Ow);intros a z r0 Sa Ra;destruct(Tp a z r0 Sa Ra)as(N&Rt).
split;[intros Z;exact(YhuZ s1 hp rows R out Q records zones d0 I J z B(N Z))|exact Rt]. }
exact(t_seq s1 hp rows R out Q records zones d0 I _ I rest E' V Lp Tr s t r(YhuZ s1 hp rows R out Q records zones d0 I E s A S)Run).
Qed.
  Definition Yhvt:exp 64:=Cmp Less(Var Local(strlit "i"))(RField 1(Var Local(strlit "rk"))).
Definition key_at x:exp 64:=Op asm.Add[RField 0(Var Local(strlit "rk"));Panop Mul[Var Local(strlit x);panLang.Const(n2w 32)]].
Definition Yhvu:prog 64:=Seq(Store(key_at "kept")(panLang.Load(Comb[One;One;One;One])(key_at "i"))) (Assign Local(strlit "kept")(Op asm.Add[Var Local(strlit "kept");panLang.Const(n2w 1)])).
Definition Yhvv:prog 64:=DecCall(strlit "hasw")One(strlit "htab_has")[Var Local(strlit "sc");key_at "i"] (Seq(If(Cmp Equal(Var Local(strlit "hasw"))(panLang.Const(n2w 0)))Yhvu panLang.Skip) (Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)]))).
Definition counting I(s:state 64 F):=Sem I s/\exists o n k i,FLOOKUP(locals s)(strlit "rk")=Some(panSem.RStruct[ValWord o;ValWord n]) /\Ya s(strlit "kept")k/\Ya s(strlit "i")i/\ w2n k<=w2n i/\w2n i<=w2n n.
Lemma keys_here I(s:state 64 F)o n:List.In(strlit "rk",Keys 32)I ->Sem I s ->FLOOKUP(locals s)(strlit "rk")=Some(panSem.RStruct[ValWord o;ValWord n]) ->exists h,Yn s h/\w2n hp<=w2n h<=2952790016/\w2n hp<=w2n o/\w2n o+w2n n*32<=w2n h.
Proof.
intros In(E&h&H&Ho)L;destruct(Ho _ _ In)as(v&Lv& (o' &n' & -> &A&B));rewrite L in Lv;injection Lv as<- <-.
pose proof(Yhux s1 hp R out records zones s h E H)as Hh;rewrite YhvF in Hh;exists h;exact(conj H(conj Hh(conj A B))).
Qed.
Lemma Yhvw(s:state 64 F)x o n k:FLOOKUP(locals s)(strlit "rk")=Some(panSem.RStruct[ValWord o;ValWord n]) ->Ya s(strlit x)k ->w2n o+w2n k*32<18446744073709551616 ->exists a,eval s(key_at x)=Some(ValWord a) /\w2n a=w2n o+w2n k*32.
Proof.
intros L K B;exists(o+k*n2w 32)%w.
assert(M:w2n(k*n2w 32)%w=w2n k*32)by(rewrite YfC5;change(w2n(n2w 32:word 64))with 32;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
split;[|rewrite Yhuq;lia].
apply Yhun;[cbn[eval];rewrite L;reflexivity|cbn[eval extra.OPT_MMAP];rewrite K;reflexivity].
Qed.
Lemma kept_moves I(s t:state 64 F)o n k i:List.In(strlit "rk",Keys 32)I ->drop(strlit "kept")I=I ->Sem I s ->FLOOKUP(locals s)(strlit "rk")=Some(panSem.RStruct[ValWord o;ValWord n]) ->Ya s(strlit "kept")k ->Ya s(strlit "i")i ->w2n k<=w2n i ->w2n i<w2n n ->evaluate(Yhvu,s)=(None,t) ->Sem I t/\FLOOKUP(locals t)(strlit "rk")=Some(panSem.RStruct[ValWord o;ValWord n]) /\Ya t(strlit "i")i/\ exists k',Ya t(strlit "kept")k' /\w2n k'<=w2n i+1.
Proof.
intros Ik Dk S Lr Lk Li Ki Lt Run;destruct(keys_here I s o n Ik S Lr)as(h&H&Hh&Lo&End);pose proof(proj1 S)as Es.
destruct(seq_none _ _ _ _ Run)as(a&St&As).
destruct(Yhvw s "kept" o n k Lr Lk ltac:(lia))as(d&Ed&Vd).
destruct(YMV _ _ s a None d 32 Ed ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Ev;pose proof(YcSb s(key_at "i")v Ev);lia)St)as(Gl&Kp).
pose proof(Ybr s a _ _ St)as(La&_).
destruct(evaluate_invariants _ _ _ _ St)as(Dm&_&Bm&_&_&_&Ck&_).
assert(Ha:Yn a h)by(unfold Yn;rewrite Gl;exact H).
assert(Ea:enc a).
{ refine(Yhuv s1 hp R out records zones s a h Es Ck Dm Bm _ Ha _ _);[intros q _;rewrite Gl;reflexivity|rewrite YhvF;lia|].
intros x(A&_);apply Kp;left;lia. }
assert(Sa:Sem I a).
{ split;[exact Ea|exists h;split;[exact Ha|]];destruct S as(_&h0&H0&Ho);pose proof(Yhuw s h h0 H H0)as Eh;subst h0;rewrite La;exact Ho. }
destruct(YF2 _ _ _ _ As)as(v&Ev& ->).
pose proof(YhuT s1 hp rows R out Q records zones d0 I a(strlit "kept")v Sa)as St1;rewrite Dk in St1;split;[exact St1|].
assert(Lka:eval a(Var Local(strlit "kept"))=Some(ValWord k))by(cbn[eval];rewrite La;exact Lk).
rewrite(Yhum a _(n2w 1)k Lka)in Ev;injection Ev as<-.
unfold Ya;looks;rewrite La.
split;[exact Lr|split;[exact Li|exists(k+n2w 1)%w;split;[reflexivity|]]].
rewrite Yhuq;change(w2n(n2w 1:word 64))with 1;lia.
Qed.
Lemma Yhvx I(s t:state 64 F)w:List.In(strlit "rk",Keys 32)I ->drop(strlit "kept")I=I ->drop(strlit "i")I=I ->drop(strlit "hasw")I=I ->counting I s ->eval s Yhvt=Some(ValWord w) ->w<>n2w 0 ->evaluate(Yhvv,s)=(None,t) ->counting I t.
Proof.
intros Ik Dk Di Dh(S&o&n&k&i&Lr&Lk&Li&Ki&In0)G Ne Run.
destruct(keys_here I s o n Ik S Lr)as(h&H&Hh&Lo&End).
assert(Lt:w2n i<w2n n).
{ destruct(less_true s _ _ w G Ne)as(va&vb&Ea&Eb&Lt);cbn[eval]in Ea,Eb;unfold Ya in Li;rewrite Li in Ea;rewrite Lr in Eb;injection Ea as<-;cbn in Eb;injection Eb as<-.
rewrite small_less in Lt by lia;apply N.ltb_lt in Lt;exact Lt. }
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call1&Sub& ->).
destruct(Yhv9 s1 hp rows R out Q records zones d0 I _ s vs b ls rt v z S Args Look Call1)as(Ez&h1&H1&Ho1&_).
pose proof(Yhub s1 hp rows R out Q records zones d0 I s z(strlit "hasw")v None h1 Ez H1 Ho1 Logic.I eq_refl)as S1;cbn[bind]in S1;rewrite Dh in S1.
set(sa:=set_var _ _ _)in*.
assert(La:FLOOKUP(locals sa)(strlit "rk")=Some(panSem.RStruct[ValWord o;ValWord n]) /\Ya sa(strlit "kept")k/\Ya sa(strlit "i")i)by(unfold sa,Ya;looks;exact(conj Lr(conj Lk Li))).
destruct La as(Lr1&Lk1&Li1);clearbody sa;clear Call1.
destruct(seq_none _ _ _ _ Sub)as(m&Cond&Inc).
assert(Mid:Sem I m/\FLOOKUP(locals m)(strlit "rk")=Some(panSem.RStruct[ValWord o;ValWord n]) /\Ya m(strlit "i")i/\exists k',Ya m(strlit "kept")k' /\w2n k'<=w2n i+1).
{ destruct(YdOK _ _ _ _ Cond)as(gv&_& [(_&Mv)|(_& ->)]).
- exact(kept_moves I sa m o n k i Ik Dk S1 Lr1 Lk1 Li1 Ki Lt Mv).
- split;[exact S1|split;[exact Lr1|split;[exact Li1|exists k;split;[exact Lk1|lia]]]]. }
destruct Mid as(Sm&Lrm&Lim&k' &Lkm&Kb).
destruct(YF2 _ _ _ _ Inc)as(iv&Ev& ->).
assert(Lia:eval m(Var Local(strlit "i"))=Some(ValWord i))by exact Lim.
rewrite(Yhum m _(n2w 1)i Lia)in Ev;injection Ev as<-.
pose proof(YhuT s1 hp rows R out Q records zones d0 I m(strlit "i")(ValWord(i+n2w 1)%w)Sm)as S2;rewrite Di in S2.
split;[pose proof(YhuU s1 hp rows R out Q records zones d0 I s _(strlit "hasw")S2)as S3;rewrite Dh in S3;exact S3|].
exists o,n,k',(i+n2w 1)%w;unfold Ya;rewrite !Yhte by discriminate;looks.
split;[exact Lrm|split;[exact Lkm|split;[reflexivity|rewrite Yhuq;change(w2n(n2w 1:word 64))with 1;lia]]].
Qed.
Lemma t_kept E I rest E' V:withinb I E=true ->List.In(strlit "rk",Keys 32)I ->drop(strlit "kept")I=I ->drop(strlit "i")I=I ->drop(strlit "hasw")I=I ->Triple((strlit "kept",Under(strlit "rk"))::I)rest E' V ->Triple E(Dec(strlit "kept")One(panLang.Const(n2w 0))(Seq(Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While Yhvt Yhvv)rest)))(drop(strlit "kept")E')V.
Proof.
intros Wi Ik Dk Di Dh Tr s t r S0 Run;pose proof(YhuZ s1 hp rows R out Q records zones d0 I E s Wi S0)as S.
assert(Go:forall u r0,r0=None \/(exists v0,r0=Some(panSem.Return v0)) ->evaluate(Seq(Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While Yhvt Yhvv)rest),set_var(strlit "kept")(ValWord(n2w 0))s)=(r0,u) -> (r0=None ->Sem E' u) /\forall v0,r0=Some(panSem.Return v0) ->enc u/\V v0).
{ intros u r0 Ok Sub.
destruct(seq_split _ _ _ u r0 Sub eq_refl Ok)as(a&Ia&Sub1);destruct(seq_split _ _ _ u r0 Sub1 eq_refl Ok)as(e&Lp&Sub2).
destruct(YF2 _ _ _ _ Ia)as(v&Ev& ->);cbn[eval]in Ev;injection Ev as<-.
pose proof(YhuT s1 hp rows R out Q records zones d0 I s(strlit "kept")(ValWord(n2w 0))S)as S1;rewrite Dk in S1.
pose proof(YhuT s1 hp rows R out Q records zones d0 I _(strlit "i")(ValWord(n2w 0))S1)as S2;rewrite Di in S2.
destruct(Yhuy s1 hp rows R out Q records zones d0 I s _ _ S Ik)as(kv&h&Lr&_& (o&n& -> &_)).
assert(C0:counting I(set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "kept")(ValWord(n2w 0))s))).
{ split;[exact S2|exists o,n,(n2w 0),(n2w 0);unfold Ya;looks;split;[exact Lr|split;[reflexivity|split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]]]]. }
destruct(YhtP(counting I)Yhvt Yhvv eq_refl ltac:(intros x(Sx&Rx);split;[exact(YhuR s1 hp rows R out Q records zones d0 I x(dec_clock x)eq_refl eq_refl eq_refl Sx)|exact Rx])ltac:(intros x;reflexivity)ltac:(intros x y w Cx Gx Nx Rx;exact(Yhvx I x y w Ik Dk Di Dh Cx Gx Nx Rx))_ e C0 Lp)as((Se&o' &n' &k&i&Lr' &Lk&Li&A&B) &_).
refine(Tr e u r0 _ Sub2);destruct Se as(Ee&h' &H' &Ho);split;[exact Ee|exists h';split;[exact H'|]].
refine(holds_cons s1 hp rows R Q records d0 I _ h' _ _(ValWord k)Lk _ Ho);exists o',n',k;split;[exact Lr'|split;[reflexivity|lia]]. }
split.
- intros ->;destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&Ev&Sub& ->);cbn[eval]in Ev;injection Ev as<-.
apply YhuU;exact(proj1(Go u None(or_introl eq_refl)Sub)eq_refl).
- intros w ->;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Ev&Sub& ->);cbn[eval]in Ev;injection Ev as<-.
destruct(proj2(Go u _(or_intror(ex_intro _ w eq_refl))Sub)w eq_refl)as(Eu&Vw).
split;[exact(YhuV s1 hp R out records zones s u(strlit "kept")Eu)|exact Vw].
Qed.
End Encoding.
End QcJZ.
Module QcJa.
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
Import QN QT QU Qbe Qf0 QaZ QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QU QQ Qab QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX QtM.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO Qat QCf QAW QQ.
Import QcJM QcJI QwW.
Import QtM QZ7.
Import QcJQ QcJR QcJT.
Import QcJU Qab.
Import QcJW Q4b Qjy.
Import QcJX.
Import QcJY QcJZ.
Ltac member:=apply YhuM;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAR).
Hypothesis Rd:Yqa X s1 hp acc rows R out Q.
Hypothesis Wc:YA3 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(YhuN s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Definition fits(v:panSem.v 64):=exists w,v=ValWord w/\w2n d0+w2n w<=heapEnd+31.
Lemma t_fits E hl n E':List.In(strlit "dst",Dst)(drop hl E) ->Yhvk s1 hp rows R out Q records zones d0 E hl(strlit "dst")(Var Local n)(panLang.Return(Op asm.Add[Var Local hl;Var Local n]))E' fits.
Proof.
intros In s t r d w m S Ld Lw Ln Dh B Run;pose proof YhuD as He.
destruct(Yhuy s1 hp rows R out Q records zones d0 _ s _ _ S In)as(dv&h&Ld' &_& (-> &_));unfold Ya in Ld;rewrite Ld in Ld';injection Ld' as ->.
destruct(YhuY s1 hp rows R out Q records zones d0(drop hl E)_ E'(fun _=>True)(fun _ _ _ _=>I)s t r S Run)as(N&Rt).
split;[exact N|intros v Rv;split;[exact(proj1(Rt v Rv))|]];subst r.
pose proof(QtM.YeM1 _ _ _ _ Run)as Ev;rewrite(Yhun s(Var Local hl)(Var Local n)w m Lw Ln)in Ev;injection Ev as<-.
exists(w+m)%w;split;[reflexivity|rewrite Yhuq;lia].
Qed.
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yhuc s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac YgM:=eapply(YhvI s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yhut].
Local Ltac u256_at:=eapply(YhvK s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(Yhvn s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yhvg;discriminate|eapply(Yhvp s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac YHS:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac list_field k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply YhvZ;known).
Local Ltac add_step:=add_width.
  Definition base:env:=[(strlit "dst",Dst);(strlit "ad",Acct);(strlit "p",Hi 31);(strlit "mark",Mark)].
Definition with_q:env:=(strlit "q",Hi 40)::base.
Lemma Yhvy:exists E',Triple[(strlit "dst",Dst);(strlit "ad",Acct)](Yh guestFn_bal_encode_account)E' fits.
Proof.
bodies guestFn_bal_encode_account;eexists.
dec plus_nine.
bind_with ltac:(eapply(YhvJ s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yhuu]).
add_width.
bind_with ltac:(apply(YhvM s1 hp rows R out Q records zones d0)).
dec ltac:(eapply d_stor;known).
bind_with ltac:(eapply Yhvd;known).
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::with_q).
{   dec0.
bind_with ltac:(eapply YhvB;known).
dec ltac:(eapply d_got;known).
cnt.
dat.
sort_list.
dec plus_nine.
bind_with ltac:(apply Yhv6).
put_with u256_at.
add_width.
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::(strlit "r",Hi 31)::(strlit "cs",Hi 40)::with_q).
{ dec0. dec plus_nine. put_with YgM. add_width. put_with u256_at. add_width. close. YHS. }
{ inside. }
close. close. YHS. }
{ inside. }
close.
dec ltac:(eapply Yhvr;known).
bind_with ltac:(eapply YhvU;known).
eapply(t_kept s1 hp rows R out Q records zones d0 _((strlit "rk",Keys 32)::base));[inside|member|inside|inside|inside|tidy].
seq ltac:(eapply t_call;eapply Yhvc;known).
set_nine. set0.
loop with_q.
{ bind_with ltac:(apply Yhv6). put_with u256_at. add_width. YHS. }
{ inside. }
close.
list_field BalanceList. cnt. dat. sort_list. set_nine. set0.
loop with_q.
{ dec0. dec plus_nine. put_with YgM. add_width. put_with u256_at. add_width. close. YHS. }
{ inside. }
close.
list_field NonceList. cnt. dat. sort_list. set_nine. set0.
loop with_q.
{ dec0. dec plus_nine. put_with YgM. add_width. put_with YgM. add_width. close. YHS. }
{ inside. }
close.
list_field CodeList. cnt. dat. sort_list. set_nine. set0.
loop with_q.
{ dec0. dec plus_nine. put_with YgM. add_width.
put_with ltac:(eapply(YhvJ s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yhut]).
add_width. close. YHS. }
{ inside. }
close.
seq ltac:(eapply t_call;eapply YhvO;known).
dec0.
eapply(Yhvn s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yhvf;discriminate|].
apply(t_fits _ _ _[]);member.
Qed.
End Encoding.
End QcJa.
Module QcJb.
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
Import QN QT Qbe Qf0 QaZ Qae QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QQ Qae Qab QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import Qak QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO Qat QCf QAW QQ.
Import QcJM QcJI QwW.
Import QZ7.
Import QcJQ QcJR QcJT.
Import QcJU Qab Qae.
Import QcJW Q4b Qjy.
Import QcJX.
Import QcJY QcJZ.
Import QcJa Qcw QT.
Definition access_tail:prog 64:=ltac:(let b:=eval hnf in(Yh guestFn_build_block_access_list_rlp)in lazymatch b with Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(Seq _ ?t)))))))=>exact t end).
Lemma encode_args {F}(s:state 64 F)(a b c d:panSem.v 64)p ls rt:mapped s ->lookup_code(code s)(strlit "bal_encode_account")[a;b;c;d]=Some(p,(ls,rt)) ->p=Yh guestFn_bal_encode_account/\FLOOKUP ls(strlit "dst")=Some a/\FLOOKUP ls(strlit "ad")=Some c.
Proof.
intros M Look.
enter M Look "bal_encode_account" [(strlit "dst",One);(strlit "addr",One);(strlit "ad",One);(strlit "tmp",One)](Yh guestFn_bal_encode_account)One.
repeat split.
Qed.
Lemma Yhvz {F}(s:state 64 F)(a k:panSem.v 64)p ls rt:mapped s ->lookup_code(code s)(strlit "rlp_encode_list_header")[a;k]=Some(p,(ls,rt)) ->p=Yh guestFn_rlp_encode_list_header/\FLOOKUP ls(strlit "dst")=Some a/\exists w,FLOOKUP ls(strlit "payload_len")=Some(ValWord w).
Proof.
intros M Look.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->;split;[reflexivity|].
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- _|discriminate Look].
split;[reflexivity|destruct k as[[k]|ks|nm ks];[exists k;reflexivity| |]].
all:exfalso;apply andb_true_iff in Sh as(_&Sh);apply bool_decide_spec in Sh;inversion Sh;subst;repeat match goal with H:LIST_REL _(_::_)(_::_)|-_=>inversion H;clear H;subst end;cbn in*;discriminate.
Qed.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAR).
Hypothesis Rd:Yqa X s1 hp acc rows R out Q.
Hypothesis Wc:YA3 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(YhuN s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Lemma Yhw0 E args e:args=[e] ->Calls E(strlit "rlp_list_header_len")args E(Some Small).
Proof.
intros ->s vs b ls rt v z S Args Look Body.
destruct(Yhvm s1 hp rows R out Q records zones d0 E[e]s vs b ls rt v z S Args Look Body)as(Ez&h&H&Ho&_).
split;[exact Ez|exists h;split;[exact H|split;[exact Ho|]]].
cbn[extra.OPT_MMAP]in Args;destruct(eval s e)as[x|]in Args;[|discriminate Args];injection Args as<-.
pose proof(proj1(proj1 S))as M;destruct(Yhve s x b ls rt M Look)as(n& ->).
enter M Look "rlp_list_header_len" [(strlit "payload_len",One)](Yh guestFn_rlp_list_header_len)One.
match type of Body with evaluate(_,?u0)=_=>destruct(YhuJ u0 z n v M eq_refl Body)as(w& -> &W9)end.
exists w;exact(conj eq_refl W9).
Qed.
Lemma Yhw1 E p c k e:List.In(p,c)E ->high c=Some k ->k<=4096 ->Calls E(strlit "rlp_encode_list_header")[Var Local p;e]E(Some(Step p)).
Proof.
intros In Hk K;refine(put_call s1 hp rows R out Q records zones d0 E p c k _ _ In Hk K _);intros s z vs b ls rt v d h es M H Hl Nr ->Es Look Run.
cbn[extra.OPT_MMAP]in Es;destruct(eval s e)as[x|]in Es;[|discriminate Es];injection Es as<-.
destruct(Yhvz s _ _ _ _ _ M Look)as(-> &Ld&w&Lw).
exact(YhvH s z _ d h v(YhuG(set_locals ls(dec_clock s))z d w v M Ld Lw Nr Run)).
Qed.
  Lemma Yhw2 E p k a m t:List.In(p,Hi k)E ->k<=64 ->List.In(m,GotAcct)E ->Calls E(strlit "bal_encode_account")[Var Local p;a;RField 1(Var Local m);t]E(Some(Step p)).
Proof.
intros Ip K Im s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho).
destruct(Ho p _ Ip)as(pv&Lp& (d& -> &Bd));destruct(Ho m _ Im)as(mv&Lm& (f&l& -> &Al)).
assert(E0:eval s(Var Local p)=Some(ValWord d))by exact Lp.
assert(E2:eval s(RField 1(Var Local m))=Some(ValWord l))by(cbn[eval];rewrite Lm;reflexivity).
cbn[extra.OPT_MMAP]in Args;rewrite E0,E2 in Args;destruct(eval s a)as[av|]in Args;[|discriminate Args];destruct(eval s t)as[tv|]in Args;[|discriminate Args];injection Args as<-.
destruct(encode_args s _ _ _ _ _ _ _(proj1 En)Look)as(-> &Ld&La).
pose proof(Yhux s1 hp R out records zones s h En H)as Hh.
destruct(Yhvy X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d)as(E' &T).
assert(S0:sem s1 hp rows R out Q records zones d[(strlit "dst",Dst);(strlit "ad",Acct)](set_locals ls(dec_clock s))).
{ split;[exact(Yhtu s1 hp R out records zones s(set_locals ls(dec_clock s))eq_refl eq_refl En)|exists h;split;[exact H|]].
intros x c[Hd|[Hd|[]]];injection Hd as<- <-;eexists;(split;[eassumption|]);[split;[reflexivity|lia]|exists l;exact(conj eq_refl Al)]. }
destruct(proj2(T _ z _ S0 Run)v eq_refl)as(Ez& (w& -> &Bw)).
destruct(Yie(Yh guestFn_bal_encode_account)(set_locals ls(dec_clock s))z(w2n h)_(proj1(proj1 En))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ h(conj H(conj(N.le_refl _)(proj2 Hh))))Run)as(h' &H' &B').
split;[exact Ez|exists h';split;[exact H'|split;[exact(YhuQ s1 hp rows R Q records d0 E _ h h' ltac:(lia)Ho)|]]].
exists d,w;exact(conj Lp(conj eq_refl(conj(proj1 Bd)Bw))).
Qed.
Lemma Yhw3 E b h:List.In(b,Hi 0)E ->List.In(h,Small)E ->forall(s:state 64 F)v h0,Sem E s ->eval s(Op asm.Sub[Op asm.Add[Var Local b;panLang.Const(n2w 9)];Var Local h])=Some v ->Yn s h0 ->Den(locals s)h0(Hi 9)v.
Proof.
intros Ib Ih s v h0 S Ev _;pose proof YhuD as He.
destruct(Yhuy s1 hp rows R out Q records zones d0 E s b _ S Ib)as(bv&h1&Lb&_& (d& -> &Bd));destruct(Yhuy s1 hp rows R out Q records zones d0 E s h _ S Ih)as(hv&h2&Lh&_& (w& -> &Bw)).
cbn[eval extra.OPT_MMAP]in Ev;rewrite Lb,Lh in Ev;cbn in Ev;injection Ev as<-;eexists;split;[reflexivity|].
rewrite Yhul.
assert(Up:w2n(d+n2w 9)%w=w2n d+9)by(rewrite Yhuq;change(w2n(n2w 9:word 64))with 9;lia).
rewrite(QJf.YeTr(d+n2w 9)%w w ltac:(lia));lia.
Qed.
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yhuc s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac YgM:=eapply(YhvI s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yhut].
Local Ltac u256_at:=eapply(YhvK s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(Yhvn s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yhvg;discriminate|eapply(Yhvp s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac YHS:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac list_field k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply YhvZ;known).
Local Ltac add_step:=add_width.
Definition True_value(v:panSem.v 64):=True.
Definition keysenv:env:=[(strlit "addrs",Keys 24)].
Lemma Yhw4:exists E',Triple[]access_tail E' True_value.
Proof.
unfold access_tail;eexists.
bind_with ltac:(eapply YhvP;first[apply Yhuu|known]).
bind_with ltac:(eapply YhvW;known).
seq ltac:(eapply t_call;eapply Yhvb;[split;[reflexivity|vm_compute;discriminate]|member]).
dec0. set0.
loop([(strlit "addrs",Keys 24)]).
{ bind_with ltac:(eapply YhvD;known).
dec0. set0. set0. dec0. dec0. dec0.
loop([(strlit "addrs",Keys 24)]).
{ bind_with ltac:(apply Yhv8).
seq ltac:(apply(t_if s1 hp rows R out Q records zones d0 _ _ _ _ keysenv); [refine(Yhua s1 hp rows R out Q records zones d0 _ keysenv _ keysenv(drop(strlit "total")keysenv)True_value _ _ _);[inside|eapply t_set0|inside] |refine(Yhua s1 hp rows R out Q records zones d0 _ keysenv _ keysenv keysenv True_value _ _ _);[inside|eapply t_skip|inside]]).
YHS. }
{ inside. }
set0. set0. dec0. dec0. dec0. set0.
loop([(strlit "addrs",Keys 24)]).
{ set0. YHS. }
{ inside. }
YHS. }
{ inside. }
bind_with ltac:(eapply YhvP;first[apply Yhvh|known]).
dec plus_nine. set0.
loop([(strlit "p",Hi 31);(strlit "buf",Hi 0);(strlit "addrs",Keys 24)]).
{ bind_with ltac:(eapply YhvD;known).
bind_with ltac:(eapply Yhw2;[member|vm_compute;discriminate|member]).
add_width. YHS. }
{ inside. }
dec0.
bind_with ltac:(eapply Yhw0;reflexivity).
dec ltac:(eapply Yhw3;member).
seq ltac:(eapply t_call;eapply Yhw1;[member|reflexivity|vm_compute;discriminate]).
apply(YhuY s1 hp rows R out Q records zones d0 _ _[]);intros;exact I.
Qed.
End Tail.
End QcJb.
Module QcJc.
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
Import QN QT QU Qbe Qf0 QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import QG.
Import QN QT QU QQ Qab QgM Qjy QJ QaQ Qau QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QiF QaC Qa7 Qap QgI QdH Q7T Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP QmI Qpj QoC Qek.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QaDz QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO QG Qat QCf QAW QQ.
Import QcJM QcJI QcJJ QeS QaC QwW QoC Qek Qd0 Qas7 QcJL QcJN.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
  Definition cataloging {F}(X Y:word 64->N->Prop)(u:state 64 F)(hp0 acc:word 64)R out(s:state 64 F):=mapped s/\memaddrs s=memaddrs u/\ (exists hp rows Q parts records zones,w2n hp0<=w2n hp/\Yqa X s hp acc rows R out Q/\ YA3 X Y s hp acc rows R Q parts records zones) /\ forall b n a,X b n ->YD b n a ->memory s a=memory u a.
Lemma YOC {F}(X Y:word 64->N->Prop)(u s t:state 64 F)hp0 acc R out:code t=code s ->Yj t=Yj s ->cataloging X Y u hp0 acc R out s ->cataloging X Y u hp0 acc R out t.
Proof.
intros C E(M&D& (hp&rows&Q&parts&records&zones&Le&Rd&W) &Keep).
assert(Dt:memaddrs t=memaddrs s)by exact(f_equal(fun q:state 64 F=>memaddrs q)E).
split;[split;[rewrite C;exact(proj1 M)|rewrite Dt;exact(proj2 M)]|split;[rewrite Dt;exact D|split]].
- exists hp,rows,Q,parts,records,zones;split;[exact Le|split;[exact(YLV X s t hp acc rows R out Q E Rd)|exact(Yht1 X Y s t hp acc rows R Q parts records zones E W)]].
- intros b n a Xb Ca;rewrite(f_equal(fun q:state 64 F=>memory q a)E:memory t a=memory s a);exact(Keep b n a Xb Ca).
Qed.
  Lemma Yhw5 {F}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)g body:ordinary_with_bytes body=true ->(forall s,P s ->P(dec_clock s)) -> (forall s t,reached root start body s ->P s ->evaluate(body,s)=(None,t) ->P t) ->forall s t,reached root start(While g body)s ->P s ->evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Ord Tick Step s;remember(clock s)as fuel eqn:Hf;revert s Hf.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->t At Live Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]|vs|nm fs]|]eqn:G;try discriminate Run.
destruct(bool_decide(w=n2w 0))eqn:Z0 in Run;cbn[negb]in Run;[injection Run as<-;exact Live|].
assert(Z:w<>n2w 0)by(intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in Z0;discriminate Z0).
destruct(clock s=?0)eqn:C in Run;[discriminate Run|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,dec_clock s))as[r u]eqn:B.
pose proof(YfU body Ord _ _ _ B)as Fl.
assert(Atb:reached root start body(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption]).
assert(Le:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ B)as Q0;change(clock u<=clock s-1)in Q0;lia).
destruct r as[r|].
- destruct r;try contradiction Fl;try discriminate Run.
- refine(IH(clock u)Le u eq_refl t _(Step _ _ Atb(Tick s Live)B)Run).
eapply reached_child;[exact At|eapply while_next_run;[exact G|exact Z|exact C|exact B|left;reflexivity]].
Qed.
Lemma run_shape {F}key sh f args q(s t:state 64 F)vs b ls rt v z:evaluate(DecCall key sh f args q,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->clock s<>0/\shape_of v=sh/\shape_of v=rt.
Proof.
intros E A L B;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E;destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate,B in E;destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as(X&Y);apply bool_decide_spec in X,Y;auto.
Qed.
Theorem Yhw6 {F}(X Y:word 64->N->Prop)(root:prog 64)(start u:state 64 F)hp0 hpr acc R out r src name f args:name<>src ->name<>strlit "i" ->src<>strlit "i" ->YaB u hpr r ->(forall b n,YV r b n ->X b n) ->ordinary_with_bytes(match record_loop src name f args with While _ p=>p|p=>p end)=true -> (forall s t key val,reached root start(Call(Some(None,None))f args)s ->cataloging X Y u hp0 acc R out s ->FLOOKUP(locals s)name=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;val]) ->Ycg(Yaw r)(YV r)key ->evaluate(Call(Some(None,None))f args,s)=(None,t) ->cataloging X Y u hp0 acc R out t) ->forall s t,reached root start(record_loop src name f args)s ->cataloging X Y u hp0 acc R out s ->Ya s src(Yo r) ->evaluate(record_loop src name f args,s)=(None,t) ->cataloging X Y u hp0 acc R out t/\Ya t src(Yo r).
Proof.
intros N1 N2 N3 Ready Sub Ord Step s t Root Inv T Run.
refine(Yhw5 root start(fun z=>cataloging X Y u hp0 acc R out z/\Ya z src(Yo r))_ _ Ord _ _ s t Root(conj Inv T)Run).
{ intros z(Iz&Tz);split;[exact(YOC X Y u z(dec_clock z)hp0 acc R out eq_refl eq_refl Iz)|exact Tz]. }
clear s t Root Inv T Run;intros s t Root(Inv&T)Run.
pose proof Inv as(M&Dom&_&Same).
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&w&Args&Look&Item&Tail& ->).
destruct(run_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Item)as(Ck0&Sh1&Sh2).
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local src;Var Local(strlit "i")]b ls rt).
{ exists vs;split;[exact Args|split;[exact Look|]];exact Ck0. }
pose proof(reached_child _ _ _ _ _ _ Root(continuation_run name(Comb[One;One;One])_ _ _ s b ls rt v z Entry Item Sh1 Sh2))as Rt.
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args.
destruct(FLOOKUP(locals s)(strlit "i"))as[iv|];[|discriminate Args].
injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(item_body,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look.
destruct(_&&_)%bool eqn:Fits in Look;[|discriminate Look].
assert(Wi:exists i,iv=ValWord i).
{ apply Bool.andb_true_iff in Fits as(_&Fits);apply bool_decide_spec in Fits;destruct iv as[[i]|vs'|nm fs];[exists i;reflexivity|exfalso;clear -Fits..].
all:inversion Fits as[|? ? ? ? _ Rest];subst;inversion Rest as[|? ? ? ? Hd _];subst;cbn in Hd;discriminate Hd. }
destruct Wi as(i& ->).
injection Look as<- <- _.
lazymatch type of Item with evaluate(_,?x)=_=>set(en:=x)in*end.
pose proof(Yht8 en z v(proj1 M)Item)as Fz.
assert(View:Yble en(Yo r)(Ycg(Yaw r)(YV r))).
{ apply(Ye4X u hpr r Ready en Dom);intros b0 n0 a0 Seg Ca;exact(Same b0 n0 a0(Sub b0 n0 Seg)Ca). }
pose proof(Yblf en z(Yo r)i _ v eq_refl eq_refl View Item)as Cases.
set(s1:=set_var name v(set_locals(locals s)z))in*.
assert(Cz:code z=code en)by(destruct(evaluate_invariants _ _ _ _ Item)as(_&_&_&_&_&_&Ck&_);exact Ck).
assert(I1:cataloging X Y u hp0 acc R out s1)by(refine(YOC X Y u s s1 hp0 acc R out Cz _ Inv);transitivity(Yj z);[reflexivity|exact Fz]).
assert(V1:FLOOKUP(locals s1)name=Some v)by(unfold s1;apply YnZ).
assert(T1:Ya s1 src(Yo r))by(unfold Ya,s1;rewrite Yke by congruence;exact T).
change(reached root start(Seq(If(Cmp NotEqual(RField 0(Var Local name))(Const(n2w 0)))(Call(Some(None,None))f args)panLang.Skip) (Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)])))s1)in Rt.
clearbody s1.
destruct(seq_none _ _ _ _ Tail)as(m&Guard&Next).
assert(Im:cataloging X Y u hp0 acc R out m/\Ya m src(Yo r)).
{ rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct Cases as[->|(key&val& -> &Own)].
- assert(G:eval s1(Cmp NotEqual(RField 0(Var Local name))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite V1;reflexivity).
rewrite G in Guard;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact(conj I1 T1).
- assert(G:eval s1(Cmp NotEqual(RField 0(Var Local name))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite V1;reflexivity).
rewrite G in Guard;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
split;[refine(Step s1 m key val _ I1 V1 Own Guard);eapply reached_child;[eapply reached_child;[exact Rt|apply seq_left_run]|exact(branch_run _ _ _ s1(n2w 1)G)]|].
destruct(call_none _ _ _ _ Guard)as(b2&ls2&rt2&v2&z2&_&_& ->);exact T1. }
destruct Im as(Im&Tm).
destruct(YF2 _ _ _ _ Next)as(iv&_& ->).
split;[exact(YOC X Y u m(YcX s(set_var(strlit "i")iv m)name)hp0 acc R out eq_refl eq_refl Im)|].
apply YcJ;[exact N1|unfold Ya;rewrite Yke by congruence;exact Tm].
Qed.
Local Lemma Yhw7 {F}(X Y:word 64->N->Prop)(u s z t:state 64 F)hp0 acc R out(hp hp':word 64)rows' Q' parts' records' zones':w2n hp0<=w2n hp ->mapped s ->memaddrs s=memaddrs u -> (forall b n a,X b n ->YD b n a ->memory s a=memory u a) ->w2n hp<=w2n hp' ->Yqa X z hp' acc rows' R out Q' ->YA3 X Y z hp' acc rows' R Q' parts' records' zones' -> (forall b n a,X b n ->YD b n a ->memory z a=memory s a) ->mapped z ->memaddrs z=memaddrs s ->cataloging X Y u hp0 acc R out(set_locals(locals t)z).
Proof.
intros Le M D Same Le' Rd W Keep Mz Dz;split;[exact Mz|split;[exact(eq_trans Dz D)|split]].
- exists hp',rows',Q',parts',records',zones';split;[lia|split;[exact(YLV X z(set_locals(locals t)z)hp' acc rows' R out Q' eq_refl Rd)|exact(Yht1 X Y z(set_locals(locals t)z)hp' acc rows' R Q' parts' records' zones' eq_refl W)]].
- intros b n a Xb Ca;exact(eq_trans(Keep b n a Xb Ca)(Same b n a Xb Ca)).
Qed.
Lemma Yhw8 {F}(X Y:word 64->N->Prop)(start u s t:state 64 F)hp0 acc R out size owns key val:52<=size ->(forall b n,owns b n ->X b n/\Y b n) ->mapped start ->base_addr start=n2w sourceBase ->cataloging X Y u hp0 acc R out s ->FLOOKUP(locals s)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;val]) ->Ycg size owns key ->reached QG.entry_call start(Call(Some(None,None))(strlit "add_storage_read")[RField 1(Var Local(strlit "s"));Op asm.Add[RField 1(Var Local(strlit "s"));Const(n2w 20)]])s ->evaluate(Call(Some(None,None))(strlit "add_storage_read")[RField 1(Var Local(strlit "s"));Op asm.Add[RField 1(Var Local(strlit "s"));Const(n2w 20)]],s)=(None,t) ->cataloging X Y u hp0 acc R out t.
Proof.
intros Size Sub Ms Bs(M&D& (hp&rows&Q&parts&records&zones&Le&Rd&Wc) &Same)L Own Root Run.
destruct(Yht9(fun b n=>X b n/\Y b n)size owns key 0 20 Own ltac:(lia)Sub)as(FitK&QK).
destruct(Yht9 X size owns key 20 32 Own ltac:(lia)(fun b n H=>proj1(Sub b n H)))as(_&QS).
assert(K0:byte_offset key 0=key)by(apply word_eq_w2n;rewrite YA7;[lia|pose proof(w2n_lt key);lia]).
rewrite K0 in FitK,QK.
destruct(Yhsz _ _ _ _ Run)as(vs&b&ls&sh&v&z&Args&Look&Ck0&Body&_& ->).
pose proof(reached_child _ _ _ _ _ _ Root(called_run _ _ _ _ _ _ sh(ex_intro _ vs(conj Args(conj Look Ck0)))))as Rb.
cbn[extra.OPT_MMAP eval]in Args;rewrite L in Args;cbn in Args.
injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "add_storage_read")=Some([(strlit "addr",One);(strlit "slot",One)],(Yh guestFn_add_storage_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as Eb El _;subst b ls|discriminate Look].
rewrite ?(proj1 WORD_ADD_0)in Body;rewrite ?(proj1 WORD_ADD_0)in Rb.
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ren:Yqa X en hp acc rows R out Q)by exact(YLV X s en hp acc rows R out Q eq_refl Rd).
assert(Wen:YA3 X Y en hp acc rows R Q parts records zones)by exact(Yht1 X Y s en hp acc rows R Q parts records zones eq_refl Wc).
destruct(Yht6 X Y start en z hp acc rows R out Q parts records zones key(byte_offset key 20)v Ms Bs Rb Ren Wen eq_refl eq_refl QK FitK QS Body)as(hp' &rows' &Q' &parts' &records' &zones' &Le' &R' &W' &Keep).
exact(Yhw7 X Y u s z s hp0 acc R out hp hp' rows' Q' parts' records' zones' Le M D Same Le' R' W' Keep(YI _ _ _ _ Body M) (proj1(evaluate_invariants _ _ _ _ Body))).
Qed.
Lemma Yhw9 {F}(X Y:word 64->N->Prop)(start u s t:state 64 F)hp0 acc R out size owns key val:20<=size ->(forall b n,owns b n ->X b n/\Y b n) ->mapped start ->base_addr start=n2w sourceBase ->cataloging X Y u hp0 acc R out s ->FLOOKUP(locals s)(strlit "s2")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;val]) ->Ycg size owns key ->reached QG.entry_call start(Call(Some(None,None))(strlit "add_touched_account")[RField 1(Var Local(strlit "s2"))])s ->evaluate(Call(Some(None,None))(strlit "add_touched_account")[RField 1(Var Local(strlit "s2"))],s)=(None,t) ->cataloging X Y u hp0 acc R out t.
Proof.
intros Size Sub Ms Bs(M&D& (hp&rows&Q&parts&records&zones&Le&Rd&Wc) &Same)L Own Root Run.
destruct(Yht9(fun b n=>X b n/\Y b n)size owns key 0 20 Own ltac:(lia)Sub)as(FitK&QK).
assert(K0:byte_offset key 0=key)by(apply word_eq_w2n;rewrite YA7;[lia|pose proof(w2n_lt key);lia]).
rewrite K0 in FitK,QK.
destruct(Yhsz _ _ _ _ Run)as(vs&b&ls&sh&v&z&Args&Look&Ck0&Body&_& ->).
pose proof(reached_child _ _ _ _ _ _ Root(called_run _ _ _ _ _ _ sh(ex_intro _ vs(conj Args(conj Look Ck0)))))as Rb.
cbn[extra.OPT_MMAP eval]in Args;rewrite L in Args;cbn in Args.
injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "add_touched_account")=Some([(strlit "addr",One)],(Yh guestFn_add_touched_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as Eb El _;subst b ls|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ren:Yqa X en hp acc rows R out Q)by exact(YLV X s en hp acc rows R out Q eq_refl Rd).
assert(Wen:YA3 X Y en hp acc rows R Q parts records zones)by exact(Yht1 X Y s en hp acc rows R Q parts records zones eq_refl Wc).
destruct(Yht7 X Y start en z hp acc rows R out Q parts records zones key v Ms Bs Rb Ren Wen eq_refl QK FitK Body)as(hp' &rows' &Q' &parts' &records' &zones' &Le' &R' &W' &Keep).
exact(Yhw7 X Y u s z s hp0 acc R out hp hp' rows' Q' parts' records' zones' Le M D Same Le' R' W' Keep(YI _ _ _ _ Body M) (proj1(evaluate_invariants _ _ _ _ Body))).
Qed.
  Theorem YhwA {F}(X Y:word 64->N->Prop)(start u:state 64 F)hp0 hpr acc R out r:YaB u hpr r ->Yaw r=52 ->(forall b n,YV r b n ->X b n/\Y b n) ->mapped start ->base_addr start=n2w sourceBase ->forall s t,reached QG.entry_call start read_loop s ->cataloging X Y u hp0 acc R out s ->Ya s(strlit "sr")(Yo r) ->evaluate(read_loop,s)=(None,t) ->cataloging X Y u hp0 acc R out t.
Proof.
intros Ready Size Sub Ms Bs s t Root Inv T Run.
refine(proj1(Yhw6 X Y QG.entry_call start u hp0 hpr acc R out r(strlit "sr")(strlit "s")(strlit "add_storage_read") [RField 1(Var Local(strlit "s"));Op asm.Add[RField 1(Var Local(strlit "s"));Const(n2w 20)]]ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ready(fun b n H=>proj1(Sub b n H))eq_refl _ s t Root Inv T Run)).
intros x y key val Rx Ix L Own Call1;rewrite Size in Own;exact(Yhw8 X Y start u x y hp0 acc R out 52 _ key val ltac:(lia)Sub Ms Bs Ix L Own Rx Call1).
Qed.
Theorem YhwB {F}(X Y:word 64->N->Prop)(start u:state 64 F)hp0 hpr acc R out r:YaB u hpr r ->Yaw r=20 ->(forall b n,YV r b n ->X b n/\Y b n) ->mapped start ->base_addr start=n2w sourceBase ->forall s t,reached QG.entry_call start touched_loop s ->cataloging X Y u hp0 acc R out s ->Ya s(strlit "ar")(Yo r) ->evaluate(touched_loop,s)=(None,t) ->cataloging X Y u hp0 acc R out t.
Proof.
intros Ready Size Sub Ms Bs s t Root Inv T Run.
refine(proj1(Yhw6 X Y QG.entry_call start u hp0 hpr acc R out r(strlit "ar")(strlit "s2")(strlit "add_touched_account") [RField 1(Var Local(strlit "s2"))]ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ready(fun b n H=>proj1(Sub b n H))eq_refl _ s t Root Inv T Run)).
intros x y key val Rx Ix L Own Call1;rewrite Size in Own;exact(Yhw9 X Y start u x y hp0 acc R out 20 _ key val ltac:(lia)Sub Ms Bs Ix L Own Rx Call1).
Qed.
End QcJc.
Module QcJd.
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
Import QN QT Qbe Qf0 Qae QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT Qae Qab QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QaJ QYL Qhl Qbi QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO Qat QCf QAW.
Import QcJM QcJI QwW.
Import QZ7.
Import Qbm Qbi.
  Definition YhwC {F}(s:state 64 F)(bs:word 64):=exists hp acc rows R out Q parts records zones X Y,Yn s hp/\ Yqa X s hp acc rows R out Q/\YA3 X Y s hp acc rows R Q parts records zones/\ X(n2w 88)(w2n bs+80-88) /\ forall item row,List.In row(block_rows++[YaL]) ->YaU s bs row item ->Ybl s hp item ->forall b n,YV item b n ->X b n/\Y b n.
End QcJd.
Module QrN.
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
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qbn Qfj Qj4 Qds Qg3.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
    Definition YNL:N:=2701131776.
Definition Yct:N:=33806089704.
Definition wrap:N:=18446744073709551616.
Lemma Yi8(a:word 64):w2n a<wrap.
Proof. exact(w2n_lt a). Qed.
Lemma sum_value(a b:word 64):w2n a+w2n b<wrap ->w2n(a+b)%w=w2n a+w2n b.
Proof. intro H;unfold word_add;rewrite w2n_n2w;apply N.mod_small;exact H. Qed.
Lemma YhwD(a b:word 64):w2n(a+b)%w=w2n a+w2n b \/w2n(a+b)%w+wrap=w2n a+w2n b.
Proof.
destruct(N.lt_ge_cases(w2n a+w2n b)wrap)as[L|G];[left;exact(sum_value a b L)|right].
pose proof(Yi8 a);pose proof(Yi8 b);unfold word_add;rewrite w2n_n2w;change(dimword 64)with wrap.
replace(w2n a+w2n b)with(w2n a+w2n b-wrap+1*wrap)at 1 by lia;rewrite N.Div0.mod_add,N.mod_small by lia;lia.
Qed.
Lemma Y1J k:k<wrap ->w2n(n2w k:word 64)=k.
Proof. intro H;rewrite w2n_n2w;apply N.mod_small;exact H. Qed.
Lemma YhwE c:ordinaryDomain c ->YNL<=w2n c/\w2n c+8<=Yct.
Proof. exact(YDy c). Qed.
Lemma YhwF c:YoB c ->YNL<=w2n c/\w2n c+1<=Yct.
Proof. intro H;pose proof(Ya25 c H)as[A B];split;[exact A|change(w2n c<Yct)in B;lia]. Qed.
Lemma YpD(a b:word 64):(a<+b)%w=(w2n a<?w2n b).
Proof. exact(word_lo_w2n a b). Qed.
  Definition YhwG(p:prog 64):bool:=match p with While _ _=>true|_=>false end.
Lemma YhwH T n p e0 w a kx kb kn kr:YhwG p=false ->vc T(goes T n)p e0 w a kx kb kn kr ->goes T(Datatypes.S n)p e0 w a kx kb kn kr.
Proof. destruct p;cbn[YhwG];intros L H;try discriminate L;exact H. Qed.
Lemma Ye2(I:env ->world ->N ->Prop)T n e q e0 w a kx kb kn kr:I e0 w a -> (forall l w a,I l w a ->turn T(goes T n)e q I l w a kx kn kr) ->goes T(Datatypes.S n) (While e q)e0 w a kx kb kn kr.
Proof. intros H Sp;left;exists I;exact(conj H Sp). Qed.
Lemma YhwI j(J:env ->world ->Prop)T n e q e0 w a kx kb kn kr:loop_price e q e0 w j ->(forall k,k<=a+j ->kx k) ->J e0 w -> (forall l w b,J l w ->turn T(goes T n)e q(fun l w _=>J l w)l w b(fun _=>True) (fun l w _=>forall k,k<=a+j ->kn l w k) (fun v w _=>forall k,k<=a+j ->kr v w k)) ->goes T(Datatypes.S n) (While e q)e0 w a kx kb kn kr.
Proof. intros P X H Sp;right;exists j,J;exact(conj P(conj X(conj H Sp))). Qed.
Global Opaque goes.
Ltac reduce:=lazy[vc turn panSem.ValWord ev evs word_of words_of op_word fresh Ydc str_eqb Ascii.eqb Bool.eqb andb assoc upd drop_name entry_env Yh panLang.body ZIP map List.map fst snd List.app rev List.rev YhsZ YdxZ priced returns Ye4 pcost ecost ecosts Pos.add Pos.succ Pos.add_carry].
Ltac open_step:=match goal with|- goes _ _ ?p _ _ _ _ _ _ _=>lazymatch p with While _ _=>fail|_=>apply YhwH;[reflexivity|reduce]end end.
Ltac values:=repeat match goal with|H:shape_of ?v=One|- _=>is_var v;destruct v as[[?]|?|? ?];try discriminate H;clear H|H:[One]=[shape_of ?v] |- _=>is_var v;destruct v as[[?]|?|? ?];try discriminate H;clear H end.
Ltac shifts:=match goal with|- match wordLang.word_sh ?o ?a ?k with _=>_ end=>let R:=fresh "Sh" in destruct(wordLang.word_sh o a k)eqn:R end.
  Ltac unknown:=match goal with|- match ?x with _=>_ end=>let rec go t:=lazymatch t with match ?y with _=>_ end=>go y|_=>is_var t;destruct t as[[?]|?|? ?];cbv iota beta end in go x end.
  Ltac walk:=repeat first[exact I|progress intros|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Lemma sub_value(a b:word 64):w2n b<=w2n a ->w2n(a-b)%w=w2n a-w2n b.
Proof.
intro H;pose proof(Yi8(a-b)%w);destruct(YhwD(a-b)%w b)as[E|E];rewrite WORD_SUB_ADD in E;lia.
Qed.
  Definition inside(d:word 64)k:=k=0 \/YNL<=w2n d/\w2n d+k<=Yct.
Definition copied(vs:list(panSem.v 64)) (_:panSem.v 64):Prop:=match vs with[panSem.Val(Word d);panSem.Val(Word s);panSem.Val(Word n)]=>inside d(w2n n)|_=>True end.
Ltac word_facts:=unfold inside,YNL,Yct,wrap in*.
Lemma copy_step d c j k:inside d(w2n c) ->j<32 ->j+1=k ->YoB(d+c)%w ->YoB(d+(c+n2w j))%w ->inside d(w2n c+k) /\w2n(c+n2w k)%w=w2n c+k.
Proof.
intros In J<- A B;apply YhwF in A;apply YhwF in B.
pose proof(Yi8 d);pose proof(Yi8 c).
pose proof(Y1J j ltac:(unfold wrap;lia))as Lj;pose proof(Y1J(j+1)ltac:(unfold wrap;lia))as Lk.
pose proof(YhwD d c);pose proof(YhwD c(n2w j));pose proof(YhwD c(n2w(j+1)));pose proof(YhwD d(c+n2w j)).
word_facts;rewrite ?Lj,?Lk in*;lia.
Qed.
Lemma YhwJ d c j k:inside d(w2n c) ->j<32 ->j+8=k ->ordinaryDomain(d+c)%w ->ordinaryDomain(d+(c+n2w j))%w ->inside d(w2n c+k) /\w2n(c+n2w k)%w=w2n c+k.
Proof.
intros In J<- A B;apply YhwE in A;apply YhwE in B.
pose proof(Yi8 d);pose proof(Yi8 c).
pose proof(Y1J j ltac:(unfold wrap;lia))as Lj;pose proof(Y1J(j+8)ltac:(unfold wrap;lia))as Lk.
pose proof(YhwD d c);pose proof(YhwD c(n2w j));pose proof(YhwD c(n2w(j+8)));pose proof(YhwD d(c+n2w j)).
word_facts;rewrite ?Lj,?Lk in*;lia.
Qed.
Definition copy_state(d s n:word 64) (l:env) (_:world) (_:N):Prop:=exists c,l=[(strlit "i",ValWord c);(strlit "dst",ValWord d);(strlit "src",ValWord s);(strlit "n",ValWord n)] /\ inside d(w2n c) /\w2n c<=w2n n.
Lemma Ytt(b:bool):(if b then n2w 1 else n2w 0:word 64)<>n2w 0 ->b=true.
Proof. destruct b;congruence. Qed.
Lemma YyW(b:bool):(if b then n2w 1 else n2w 0:word 64)=n2w 0 ->b=false.
Proof. destruct b;[intro H;apply(f_equal w2n)in H;discriminate H|reflexivity]. Qed.
Lemma YhwK(n c:word 64)k:w2n(c+n2w k)%w=w2n c+k ->((if word_cmp asm.NotLower n(c+n2w k)%w then n2w 1 else n2w 0:word 64)<>n2w 0) ->w2n c+k<=w2n n.
Proof. intros E H;apply Ytt in H;cbn[word_cmp]in H;rewrite YpD in H;destruct(N.ltb_spec(w2n n) (w2n(c+n2w k)%w));[discriminate H|lia]. Qed.
Ltac copy_loop d s n Hx:=apply(Ye2(copy_state d s n)); [first[eexists;split;[reflexivity|];split;[first[assumption|left;reflexivity]|first[assumption|apply N.le_0_l]]] |intros ? ? ? (?c& -> & ?In& ?Le);reduce;split;[apply Hx|split;intro]].
Ltac YhwL Hx:=match goal with In:inside ?d(w2n ?c),G:(if word_cmp asm.NotLower ?n(?c+n2w 32)%w then _ else _)<>_|- _=>walk;try apply Hx;match goal with A:ordinaryDomain(d+c)%w,B:ordinaryDomain(d+(c+n2w 24))%w|- _=>destruct(YhwJ d c 24 32 In eq_refl eq_refl A B)as[In' E'];eexists;split;[reflexivity|split;[|rewrite E';exact(YhwK n c 32 E' G)]];rewrite E';exact In' end|In:inside ?d(w2n ?c),G:(if word_cmp asm.NotLower ?n(?c+n2w 8)%w then _ else _)<>_|- _=>walk;try apply Hx;first[match goal with A:YoB(d+c)%w,B:YoB(d+(c+n2w 7))%w|- _=>destruct(copy_step d c 7 8 In eq_refl eq_refl A B)as[In' E'];eexists;split;[reflexivity|split;[|rewrite E';exact(YhwK n c 8 E' G)]];rewrite E';exact In' end|match goal with A:ordinaryDomain(d+c)%w|- _=>destruct(YhwJ d c 0 8 In eq_refl eq_refl A)as[In' E'];[rewrite(proj1 WORD_ADD_0);exact A|eexists;split;[reflexivity|split;[|rewrite E';exact(YhwK n c 8 E' G)]];rewrite E';exact In']end]end.
Ltac copy_tail d s n Hx Hr:=copy_loop d s n Hx;[YhwL Hx|];copy_loop d s n Hx; [walk;try apply Hx;match goal with A:YoB(d+?c)%w,G:_<>_,In:inside d(w2n ?c) |- _=>destruct(copy_step d c 0 1 In eq_refl eq_refl A)as[In' E'];[rewrite(proj1 WORD_ADD_0);exact A|];eexists;split;[reflexivity|];rewrite E';split;[exact In'|];apply Ytt in G;cbn[word_cmp]in G;rewrite YpD in G;apply N.ltb_lt in G;lia end|walk;try apply Hx;apply Hr;unfold copied;match goal with G:_=n2w 0,In:inside d(w2n ?c) |- _=>apply YyW in G;cbn[word_cmp]in G;rewrite YpD in G;apply N.ltb_ge in G;replace(w2n n)with(w2n c)by lia;exact In end].
Theorem YhwM F:@spec_ok F(strlit "memcpy") (returns copied).
Proof.
apply(body_ok F[]30 _ _ _ _ _(specs_nil) (proj2 scan_code_lookup)eq_refl).
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[s]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_memcpy;open_step;walk;try apply Hx.
- copy_loop d s n Hx;[YhwL Hx|].
copy_loop d s n Hx;[YhwL Hx|].
copy_tail d s n Hx Hr.
- copy_tail d s n Hx Hr.
Qed.
  Definition YgD:N:=31104957928.
Lemma Y3t d k:inside d k ->k<=YgD.
Proof. unfold inside,YNL,Yct,YgD;lia. Qed.
Definition YhwN:N:=700.
Definition YhwO:N:=35.
Definition Y0l(size:N):N:=YhwN+YhwO*N.min size YgD.
Definition YhwP(h:N) (d s n:word 64) (l:env) (_:world) (a:N):Prop:=exists c,l=[(strlit "i",ValWord c);(strlit "a",ValWord d);(strlit "b",ValWord s);(strlit "n",ValWord n)] /\ (inside d(w2n c) /\w2n c<=w2n n) /\a<=h+YhwO*w2n c.
Lemma equal_paid d(n c:word 64)h a:inside d(w2n c) ->w2n c<=w2n n ->a<=h+YhwO*w2n c ->h<=YhwN ->a<=Y0l(w2n n).
Proof. intros I L A H;pose proof(Y3t d _ I);unfold Y0l,YhwO in*;lia. Qed.
Ltac to_bound:=try match goal with|- _ _ _(after _ _)=>match goal with Hr:forall v w' k,_ ->_|- _=>apply Hr end|Hx:forall k,_ ->?K k|- ?K _=>apply Hx end.
Ltac equal_bound:=to_bound;unfold after in*;match goal with I:inside ?d(w2n ?c),L:w2n ?c<=w2n ?n,A:_<=_+YhwO*w2n ?c|- _<=Y0l(w2n ?n)=>pose proof(Y3t d _ I);unfold Y0l,YhwN,YhwO,YgD in*;lia end.
Ltac equal_loop h d s n:=apply(Ye2(YhwP h d s n)); [first[eexists;split;[reflexivity|split;[split;[first[assumption|left;reflexivity]|first[assumption|apply N.le_0_l]]|unfold after in*;unfold YhwO in*;first[lia|change(w2n(n2w 0:word 64))with 0;lia]]]] |intros ? ? ? (?c& -> & (?In& ?Le) & ?Co);reduce;split;[equal_bound|split;intro]].
Ltac equal_next:=match goal with G:(if word_cmp asm.NotLower ?n(?c+n2w ?z)%w then _ else _)<>_,E:w2n(?c+n2w ?z)%w=_,I:inside ?d(w2n ?c+?z),Co:_<=_+_*_|- _=>eexists;split;[reflexivity|split;[split;[rewrite E;exact I|rewrite E;exact(YhwK n c z E G)]|rewrite E;unfold after,YhwO in*;lia]]end.
Ltac equal_round:=walk;try solve[equal_bound];try solve[match goal with Hr:forall v w' k,_ ->_|- _=>apply Hr;equal_bound end];match goal with I:inside ?d(w2n ?c) |- _=>first[match goal with A:ordinaryDomain(d+c)%w,B:ordinaryDomain(d+(c+n2w 24))%w|- _=>destruct(YhwJ d c 24 32 I eq_refl eq_refl A B)as[?In' ?E']end|match goal with A:YoB(d+c)%w,B:YoB(d+(c+n2w 7))%w|- _=>destruct(copy_step d c 7 8 I eq_refl eq_refl A B)as[?In' ?E']end|match goal with A:ordinaryDomain(d+c)%w|- _=>destruct(YhwJ d c 0 8 I eq_refl eq_refl A)as[?In' ?E'];[rewrite(proj1 WORD_ADD_0);exact A|]end]end;equal_next.
Ltac equal_last d s n:=equal_loop 130 d s n; [walk;try solve[equal_bound];try solve[match goal with Hr:forall v w' k,_ ->_|- _=>apply Hr;equal_bound end];match goal with A:YoB(d+?c)%w,G:_<>_,In:inside d(w2n ?c),Co:_<=_+_*_|- _=>destruct(copy_step d c 0 1 In eq_refl eq_refl A)as[In' E'];[rewrite(proj1 WORD_ADD_0);exact A|];apply Ytt in G;cbn[word_cmp]in G;rewrite YpD in G;apply N.ltb_lt in G;eexists;split;[reflexivity|rewrite E';split;[split;[exact In'|lia]|unfold after,YhwO in*;lia]]end|walk;try solve[equal_bound];match goal with Hr:forall v w' k,_ ->_|- _=>apply Hr;equal_bound end].
Theorem YhwQ a b n w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=Y0l(w2n n) ->kx k) ->(forall v w' k,k<=Y0l(w2n n) ->kr v w' k) ->goes[]30(Yh guestFn_memeq) [(strlit "a",ValWord a);(strlit "b",ValWord b);(strlit "n",ValWord n)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold guestFn_memeq.
open_step. walk.
all:try solve[apply Hx;unfold after,Y0l,YhwN;lia]. all:try solve[apply Hr;unfold after,Y0l,YhwN;lia].
- equal_loop 100 a b n;[equal_round|].
equal_loop 110 a b n;[equal_round|].
equal_loop 120 a b n;[equal_round|].
equal_last a b n.
- equal_loop 120 a b n;[equal_round|].
equal_last a b n.
Qed.
Lemma YhwR:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YhwS:N:=Y0l YgD.
Lemma YhwT n:Y0l n<=YhwS.
Proof. unfold YhwS,Y0l,YhwO;lia. Qed.
Theorem YhwU F:@spec_ok F(strlit "memeq") (priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Y0l(w2n n)|_=>0 end) (fun _ _=>True)).
Proof.
apply(body_ok F[]30 _ _ _ _ _(specs_nil)YhwR eq_refl).
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
exact(YhwQ a b n w kx kr Hx(fun v w' k L=>Hr v w' k L I)).
Qed.
Theorem YhwV {F} (s:state 64 F)a b n:mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "n")n ->QbT.Ybq s(Yh guestFn_memeq) (Y0l(w2n n)).
Proof.
intros M A B N0;refine(goes_work F[]30 _ s[(strlit "a",ValWord a);(strlit "b",ValWord b);(strlit "n",ValWord n)]_ specs_nil M _(fun w _=>YhwQ a b n w _ _(fun _ H=>H) (fun _ _ _ H=>H))).
intros x v u;cbn[assoc];unfold Ya in*.
destruct(Yc8 x(strlit "a"))as[->|_];[congruence|destruct(Yc8 x(strlit "b"))as[->|_];[congruence|destruct(Yc8 x(strlit "n"))as[->|_];[congruence|discriminate]]].
Qed.
  Ltac dead_loop:=match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye2(fun l' _ a'=>l'=l/\a'=a));[split;reflexivity|intros ? ? ? [-> ->];reduce;split;[|exact I]]end.
Ltac close_paid:=unfold after,YhwS,Y0l,YhwN,YhwO,YgD;lia.
Theorem Ya5A {F}:@Yb1 F YA(Yh guestFn_memeq)YhwS.
Proof.
refine(Ypa F[]30 _[strlit "a";strlit "b";strlit "n"]_ specs_nil _).
intros vs w L;destruct vs as[|a[|b[|n[|? ?]]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[destruct n as[[n]|?|? ?]; [refine(YhwQ a b n w _ _ _ _);[intros k H|intros _ _ k H];exact(N.le_trans _ _ _ H(YhwT(w2n n)))| |]| |]| |].
all:unfold guestFn_memeq;repeat first[progress walk|dead_loop];try close_paid.
Qed.
  Theorem YhwW {F} (s:state 64 F)n:mapped s ->Ya s(strlit "n")n ->w2n n+32<wrap ->QbT.Ybq s(Yh guestFn_memcpy) (scan_steps 38 96(w2n n)).
Proof.
intros M N0 L;refine(YaX7 guestFn_memcpy 38 96 s(w2n n) (proj1 actual_scans) (f_equal snd checked_scan_calibrations)M L _).
rewrite n2w_w2n;exact N0.
Qed.
Theorem YhwX {F} (s:state 64 F)n:mapped s ->Ya s(strlit "n")n ->w2n n+32<wrap ->QbT.Ybq s(Yh guestFn_memzero) (scan_steps 36 65(w2n n)).
Proof.
intros M N0 L;refine(YaX7 guestFn_memzero 36 65 s(w2n n) (proj2 actual_scans) (f_equal fst checked_scan_calibrations)M L _).
rewrite n2w_w2n;exact N0.
Qed.
End QrN.
Module Qqx.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import QeQ.
Import Ast.
Import string.
Import panProps.
Import QT QN QQ.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Import Qao QaP QdH.
Import Qa8 Qay Qa3G QKp QvH Q7p Qa07 Qew Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
    Definition unread(p:mlstring) (e:exp 64):bool:=negb(MEM p(var_exp e)).
Fixpoint quiet(p:mlstring) (q:prog 64):bool:=match q with|panLang.Skip|panLang.Break|panLang.Continue=>true|Assign Local _ e=>unread p e|Dec x _ e q=>andb(negb(bool_decide(x=p))) (andb(unread p e) (quiet p q)) |Seq a b=>andb(quiet p a) (quiet p b) |If e a b=>andb(unread p e) (andb(quiet p a) (quiet p b)) |While e a=>andb(unread p e) (quiet p a) |_=>false end.
Definition twin {F} p(s s':state 64 F):=exists a b,FLOOKUP(panSem.locals s)p=Some(ValWord a) /\s'=set_var p(ValWord b)s.
Lemma YhwY {F} p e(s:state 64 F)b:unread p e=true ->eval(set_var p b s)e=eval s e.
Proof. intro U;apply update_locals_not_vars_eval_eq_eq;[exact(ValWord(n2w 0))|unfold unread in U;destruct(MEM p(var_exp e));[discriminate U|intro H;discriminate H]]. Qed.
Lemma word_shape(v:panSem.v 64):shape_of v=One ->exists c,v=ValWord c.
Proof. destruct v as[[c]|vs|nm fs];intro H;try discriminate H;exists c;reflexivity. Qed.
Lemma YhwZ {F} p a b(s:state 64 F):set_var p a(set_var p b s)=set_var p a s.
Proof. change(panSem.set_locals(panSem.locals s|+ (p,b) |+ (p,a))s=panSem.set_locals(panSem.locals s|+ (p,a))s);f_equal;apply FUPDATE_EQ. Qed.
Lemma Yhwa {F} p x a b(s:state 64 F):x<>p ->set_var x a(set_var p b s)=set_var p b(set_var x a s).
Proof.
intro D;change(panSem.set_locals(panSem.locals s|+ (p,b) |+ (x,a))s=panSem.set_locals(panSem.locals s|+ (x,a) |+ (p,b))s);f_equal.
apply fmap_eq_flookup;intro y;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
Lemma Yhwb {F} p x b old(s:state 64 F):x<>p ->panSem.set_locals(res_var(panSem.locals(set_var p b s)) (x,old)) (set_var p b s)=set_var p b(panSem.set_locals(res_var(panSem.locals s) (x,old))s).
Proof.
intro D;change(panSem.set_locals(res_var(panSem.locals s|+ (p,b)) (x,old))s=panSem.set_locals(res_var(panSem.locals s) (x,old) |+ (p,b))s);f_equal.
apply fmap_eq_flookup;intro y;rewrite FLOOKUP_UPDATE,!FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
Theorem Yhwc {F} p q:quiet p q=true ->forall(s s' t:state 64 F)r,twin p s s' ->evaluate(q,s)=(r,t) ->r<>Some TimeOut ->exists t',evaluate(q,s')=(r,t') /\twin p t t'.
Proof.
revert q;fix IH 1;intros q Q s s' t r T E Good.
destruct q as[|x sh e q|vk x e|x op es|d e|d e|d e|q1 q2|e q1 q2|e q| | |kind f args|x sh f args q|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];cbn[quiet]in Q;try discriminate Q.
6:{   apply andb_true_iff in Q as[U Q];pose proof(IH q Q)as Body;clear IH.
remember(panSem.clock s)as n eqn:Cl;revert s s' t r T E Good Cl;induction n as[n JH]using(well_founded_induction N.lt_wf_0);intros s s' t r T E Good Cl.
destruct T as(a&b&A& ->);rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite(YhwY p e s(ValWord b)U).
destruct(eval s e)as[[[c]|vs|nm fs]|];try solve[injection E as<- <-;exists(set_var p(ValWord b)s);split;[reflexivity|exists a,b;split;[exact A|reflexivity]]].
destruct(negb _);[|injection E as<- <-;exists(set_var p(ValWord b)s);split;[reflexivity|exists a,b;split;[exact A|reflexivity]]].
change(panSem.clock(set_var p(ValWord b)s))with(panSem.clock s).
destruct(panSem.clock s=?0)eqn:C;[injection E as<- <-;contradiction|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E|-*;destruct(evaluate(q,dec_clock s))as[o u]eqn:B.
assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Body(dec_clock s) (set_var p(ValWord b) (dec_clock s))u o(ex_intro _ a(ex_intro _ b(conj A eq_refl)))B No)as(u' &B' &Tu).
change(dec_clock(set_var p(ValWord b)s))with(set_var p(ValWord b) (dec_clock s));rewrite B'.
pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[panSem.clock dec_clock set_clock]in Bound.
destruct o as[o|];[destruct o|];try solve[injection E as<- <-;exists u';split;[reflexivity|exact Tu]].
all:exact(JH(panSem.clock u)ltac:(lia)u u' t r Tu E Good eq_refl). }
all:destruct T as(a&b&A& ->);rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite ?fix_clock_evaluate in E|-*.
- injection E as<- <-;eexists;split;[reflexivity|exists a,b;split;[exact A|reflexivity]].
- apply andb_true_iff in Q as[X Q];apply andb_true_iff in Q as[U Q];assert(D:x<>p)by(intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in X;discriminate X);clear X.
rewrite(YhwY p e s(ValWord b)U);destruct(eval s e)as[v|];[|injection E as<- <-;eexists;split;[reflexivity|exists a,b;split;[exact A|reflexivity]]].
destruct(bool_decide _);[|injection E as<- <-;eexists;split;[reflexivity|exists a,b;split;[exact A|reflexivity]]].
change(panSem.set_locals(panSem.locals s|+ (x,v))s)with(set_var x v s)in E.
change(panSem.set_locals(panSem.locals(set_var p(ValWord b)s) |+ (x,v)) (set_var p(ValWord b)s))with(set_var x v(set_var p(ValWord b)s));rewrite(Yhwa p x v(ValWord b)s D).
destruct(evaluate(q,set_var x v s))as[o u]eqn:B;injection E as<- <-.
assert(A1:FLOOKUP(panSem.locals(set_var x v s))p=Some(ValWord a))by(cbn[set_var panSem.set_locals panSem.locals];rewrite FLOOKUP_UPDATE;clear IH;destruct(decide _);[congruence|exact A]).
destruct(IH q Q(set_var x v s)_ u o(ex_intro _ a(ex_intro _ b(conj A1 eq_refl)))B Good)as(u' &B' &a' &b' &A' & ->);rewrite B'.
assert(O:FLOOKUP(panSem.locals(set_var p(ValWord b)s))x=FLOOKUP(panSem.locals s)x)by(cbn[set_var panSem.set_locals panSem.locals];rewrite FLOOKUP_UPDATE;clear IH;destruct(decide _);congruence);rewrite O.
eexists;split;[reflexivity|];exists a',b';split;[|exact(Yhwb p x(ValWord b')_ u D)].
cbn[panSem.set_locals panSem.locals];destruct(FLOOKUP(panSem.locals s)x);cbn[res_var];clear IH;rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence;exact A'.
- clear IH;destruct vk;[|discriminate Q];rewrite(YhwY p e s(ValWord b)Q);destruct(eval s e)as[v|];[|injection E as<- <-;eexists;split;[reflexivity|exists a,b;split;[exact A|reflexivity]]].
unfold is_valid_value in E|-*;cbn[lookup_kvar set_kvar]in E|-*;cbn[set_var panSem.set_locals panSem.locals]in|-*;rewrite FLOOKUP_UPDATE;destruct(decide(p=x))as[->|D].
+rewrite A in E;destruct(bool_decide(shape_of v=shape_of(ValWord a)))eqn:Sh.
*apply bool_decide_spec in Sh;destruct(word_shape v Sh)as(c& ->);rewrite(proj2(bool_decide_spec(shape_of(ValWord c)=shape_of(ValWord b)))eq_refl).
injection E as<- <-;eexists;split;[reflexivity|exists c,c;split;[cbn[set_var panSem.set_locals panSem.locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|]].
change(set_var x(ValWord c) (set_var x(ValWord b)s)=set_var x(ValWord c) (set_var x(ValWord c)s));rewrite !YhwZ;reflexivity.
*change(shape_of(ValWord b))with(shape_of(ValWord a));rewrite Sh;injection E as<- <-;eexists;split;[reflexivity|exists a,b;split;[exact A|reflexivity]].
+destruct(FLOOKUP(panSem.locals s)x)as[old|];[destruct(bool_decide _)|];injection E as<- <-;eexists;(split;[reflexivity|]);exists a,b;(split;[|try reflexivity]);try exact A.
*cbn[set_var panSem.set_locals panSem.locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact A].
*exact(Yhwa p x v(ValWord b)s(fun H=>D(eq_sym H))).
- apply andb_true_iff in Q as[Q1 Q2];destruct(evaluate(q1,s))as[o u]eqn:B.
assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(IH q1 Q1 s _ u o(ex_intro _ a(ex_intro _ b(conj A eq_refl)))B No)as(u' &B' &Tu);rewrite B'.
destruct o;[injection E as<- <-;exists u';split;[reflexivity|exact Tu]|exact(IH q2 Q2 u u' t r Tu E Good)].
- apply andb_true_iff in Q as[U Q];apply andb_true_iff in Q as[Q1 Q2];rewrite(YhwY p e s(ValWord b)U).
destruct(eval s e)as[[[c]|vs|nm fs]|];try solve[injection E as<- <-;eexists;split;[reflexivity|exists a,b;split;[exact A|reflexivity]]].
destruct(negb _);[exact(IH q1 Q1 s _ t r(ex_intro _ a(ex_intro _ b(conj A eq_refl)))E Good)|exact(IH q2 Q2 s _ t r(ex_intro _ a(ex_intro _ b(conj A eq_refl)))E Good)].
- injection E as<- <-;eexists;split;[reflexivity|exists a,b;split;[exact A|reflexivity]].
- injection E as<- <-;eexists;split;[reflexivity|exists a,b;split;[exact A|reflexivity]].
Qed.
  Local Abbreviation nv:= (strlit "n").
Local Abbreviation pv:= (strlit "p").
Lemma Yhwd:quiet pv YsN=true.
Proof. vm_compute;reflexivity. Qed.
Definition hidden:prog 64:=Dec pv One(panLang.Const(n2w 0))YsN.
Definition Yhwe {F} (s:state 64 F)i:=if i=?0 then s else set_var nv(panSem.Val(panSem.memory s(YaY9(i-1))))s.
Lemma Yhwf {F} (s:state 64 F)r t:evaluate(hidden,s)=(r,t) <->exists u,evaluate(YsN,set_var pv(ValWord(n2w 0))s)=(r,u) /\t=panSem.set_locals(res_var(panSem.locals u) (pv,FLOOKUP(panSem.locals s)pv))u.
Proof.
unfold hidden;rewrite evaluate_eqn;cbn[evaluate_body eval].
change(bool_decide(shape_of(ValWord(n2w 0:word 64))=One))with(bool_decide(One=One));rewrite(proj2(bool_decide_spec(One=One))eq_refl).
change(panSem.set_locals(panSem.locals s|+ (pv,ValWord(n2w 0)))s)with(set_var pv(ValWord(n2w 0))s).
destruct(evaluate(YsN,_))as[o u];split;[intros[= <- <-];exists u;split;reflexivity|intros(u' & [= <- <-] & ->);reflexivity].
Qed.
Lemma forget {F} p b old(u:state 64 F):panSem.set_locals(res_var(panSem.locals(set_var p b u)) (p,old)) (set_var p b u)=panSem.set_locals(res_var(panSem.locals u) (p,old))u.
Proof.
change(panSem.set_locals(res_var(panSem.locals u|+ (p,b)) (p,old))u=panSem.set_locals(res_var(panSem.locals u) (p,old))u);f_equal.
apply fmap_eq_flookup;intro y;rewrite !FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
Lemma Yhwg {F} (s:state 64 F)old v r u:evaluate(YsN,set_var nv v(set_var pv(ValWord old)s))=(r,u) ->r<>Some TimeOut ->evaluate(hidden,set_var nv v s)=(r,panSem.set_locals(res_var(panSem.locals u) (pv,FLOOKUP(panSem.locals s)pv))u).
Proof.
intros E Good;assert(D:nv<>pv)by discriminate.
rewrite(Yhwa pv nv v(ValWord old)s D)in E.
assert(Tw:twin pv(set_var pv(ValWord old) (set_var nv v s)) (set_var pv(ValWord(n2w 0)) (set_var nv v s))).
{ exists old,(n2w 0);split;[cbn[set_var panSem.set_locals panSem.locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|symmetry;apply YhwZ]. }
destruct(Yhwc pv YsN Yhwd _ _ u r Tw E Good)as(u' &E' &a&b&_& ->).
apply Yhwf;eexists;split;[exact E'|].
rewrite forget;f_equal;f_equal;f_equal;cbn[set_var panSem.set_locals panSem.locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Yhwh {F} (s:state 64 F)r t:evaluate(hidden,s)=(r,t) ->r<>Some TimeOut ->panSem.clock s<=1+panSem.clock t \/exists addr,panSem.memaddrs s addr/\0<panSem.clock s/\evaluate(hidden,set_var nv(panSem.Val(panSem.memory s addr)) (dec_clock s))=(r,t).
Proof.
intros E Good;apply Yhwf in E as(u&E& ->).
destruct(YafK _ _ _ E)as[Stop|(old&addr&_&Dom&Pos&Next)];[left;exact Stop|right].
exists addr;split;[exact Dom|split;[exact Pos|]].
change(YOw nv pv(ValWord old) (panSem.Val(panSem.memory(set_var pv(ValWord(n2w 0))s)addr)) (dec_clock(set_var pv(ValWord(n2w 0))s)))with(set_var nv(panSem.Val(panSem.memory s addr)) (set_var pv(ValWord old) (set_var pv(ValWord(n2w 0)) (dec_clock s))))in Next.
rewrite YhwZ in Next;exact(Yhwg(dec_clock s)old _ r u Next Good).
Qed.
Theorem Yhwi {F}:@YuA F hidden(2+YDu).
Proof.
intros s r t M Run Good.
assert(Advance:forall i k o u,i<1+YDu ->evaluate(hidden,set_clock k(Yhwe s i))=(o,u) ->o<>Some TimeOut ->k<=1+panSem.clock u \/exists j,j<1+YDu/\0<k/\evaluate(hidden,set_clock(k-1) (Yhwe s j))=(o,u)).
{ intros i k o u _ E G;destruct(Yhwh _ _ _ E G)as[Stop|(addr&In&Pos&Next)];[left;exact Stop|].
assert(D:ordinaryDomain addr).
{ change(panSem.memaddrs(Yhwe s i)addr)in In;unfold Yhwe in In;destruct(i=?0);change(panSem.memaddrs s addr)in In;rewrite(proj2 M)in In;exact In. }
destruct(YaYA _ D)as(j&Small& ->);right;exists(1+j);split;[lia|split;[exact Pos|]].
unfold Yhwe in*;replace(1+j=?0)with false by(symmetry;apply N.eqb_neq;lia).
replace(1+j-1)with j by lia;destruct(i=?0);[exact Next|].
change(evaluate(hidden,set_var nv(panSem.Val(panSem.memory s(YaY9 j))) (set_var nv(panSem.Val(panSem.memory s(YaY9(i-1)))) (set_clock(k-1)s)))=(o,u))in Next.
rewrite YhwZ in Next;exact Next. }
eapply(Ya4o hidden(Yhwe s) (1+YDu)Advance(panSem.clock s)0);[unfold YDu;lia| |exact Good].
change(evaluate(hidden,set_clock(panSem.clock s)s)=(r,t));replace(set_clock(panSem.clock s)s)with s by(destruct s;reflexivity);exact Run.
Qed.
Theorem Yhwj {F}:@YuA F YsN(3+YDu).
Proof.
intros s r t M E Good;destruct(YafK _ _ _ E)as[Stop|(old&addr&_&Dom&Pos&Next)];[lia|].
change(evaluate(YsN,set_var nv(panSem.Val(panSem.memory s addr)) (set_var pv(ValWord old) (dec_clock s)))=(r,t))in Next.
pose proof(Yhwi _ _ _(M:mapped(set_var nv(panSem.Val(panSem.memory s addr)) (dec_clock s))) (Yhwg(dec_clock s)old _ r t Next Good)Good)as B.
cbn[set_var panSem.set_locals dec_clock set_clock panSem.clock]in B;lia.
Qed.
Definition Yhwk:N:=4+46*(3+YDu).
Theorem Yhwl {F}:@Yb1 F YA YsN Yhwk.
Proof.
intros s r t k M E good W.
destruct(Ya4f YA(YDR nv)YLc 42(proj2 insert_prices)s)as(j&Loop&Bound).
pose proof(YaDO _ _ _ _ _ Loop)as Work.
change(source_work YA YsN s=Some j)in Work;rewrite W in Work;injection Work as<-.
rewrite<-insert_shape in Bound;rewrite(proj1 insert_prices),E in Bound;cbn[snd]in Bound;pose proof(Yhwj s r t M E good);unfold Yhwk;lia.
Qed.
  Import QjE Qa8 QrN Qxh.
Definition Yhwm(_:exp 64) (_:prog 64):=Some(46*(3+YDu)).
Lemma Yhwn {F}:@loop_obligations Yhwm F(Yh guestFn_htab_set).
Proof.
cbn[Yh guestFn_htab_set panLang.body loop_obligations];repeat split;intros extra H;injection H as<-.
change(@Yb1 F YA YsN(4+46*(3+YDu)));exact Yhwl.
Qed.
Definition Yhwo f:=if bool_decide(f=strlit "memeq")then Some YhwS else Yuq f.
Lemma Yhwp {F}:@Ydq F Yhwo.
Proof.
intros f ps p sh n D;unfold Yhwo;destruct(bool_decide _)eqn:E;[|exact(Yaub _ _ _ _ _ D)].
apply bool_decide_spec in E;subst f;rewrite YhwR in D;injection D as _<- _;intros[= <-];exact Ya5A.
Qed.
Definition Yhwq:=normal_quote_using Yhwm Yhwo(Yh guestFn_htab_set).
Definition Yhwr:N:=Ybsh Yhwq.
Lemma Yhws:Yhwq=Some Yhwr.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhwt {F}:@Yb1 F YA(Yh guestFn_htab_set)Yhwr.
Proof. exact(YCj _ _ Yhwp _ _ Yhwn Yhws). Qed.
End Qqx.
Module Qrl.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qbn Qds Qg3 QrN Qa7v Qa7x Q8l QFS.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Ltac found:=vm_compute;reflexivity.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
  Lemma Yhwu F f ps body sh(P:list(panSem.v 64) ->panSem.v 64 ->Prop):FLOOKUP Yi f=Some(ps,(body,sh)) ->distinct(map fst ps)=true -> (forall(s t:state 64 F)vs v,mapped s ->env_is s(entry_env ps vs) ->(forall x u,assoc x(entry_env ps vs)=Some u ->FLOOKUP(locals s)x=Some u) ->List.map snd ps=List.map(shape_of(a:=64))vs ->evaluate(body,s)=(Some(panSem.Return v),t) ->P vs v) ->spec_ok F f(returns P).
Proof.
intros D Nd H ps' body' sh' D' s w vs kx kr M W L Sh[Hx Hr]r t k E Nt K.
rewrite D in D';injection D' as<- <- <-.
destruct r as[[]|];try exact(Hx k).
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YB4|].
assert(A:forall x u,assoc x(entry_env ps vs)=Some u ->FLOOKUP(locals s)x=Some u).
{ intros x u Q;rewrite L;apply list_env;[|exact Q];unfold entry_env;rewrite zip_names;[exact Nd|].
rewrite length_map;pose proof(f_equal(@length _)Sh)as Z;rewrite !length_map in Z;exact Z. }
refine(Hr _ _ _(H s t vs _ M _ A Sh E)).
intros x u z Q R;pose proof(A x u Q);congruence.
Qed.
  Lemma Yhwv F f ps body sh n P:FLOOKUP Yi f=Some(ps,(body,sh)) ->@Yb1 F YA body n ->spec_ok F f(returns P) ->spec_ok F f(priced(fun _=>n)P).
Proof. intros D B R;apply Yhsp;[|exact R];intros ps' body' sh' D' s vs M _ _ r t k;rewrite D in D';injection D' as<- <- <-;exact(B s r t k M). Qed.
Definition YFX lo hi(v:panSem.v 64):=match v with panSem.Val(Word c)=>lo<=w2n c/\w2n c<=hi|_=>False end.
Lemma Yhww lo hi k:lo<=k ->k<=hi ->hi<wrap ->YFX lo hi(ValWord(n2w k)).
Proof. intros A B C;cbn[YFX ValWord];rewrite Y1J by lia;lia. Qed.
Theorem Yhwx F:spec_ok F(strlit "rlp_be_len") (priced(fun _=>113) (fun _=>YFX 0 8)).
Proof.
eapply Yhwv;[found|apply length_price|].
eapply Yhwu;[found|reflexivity|].
intros s t vs v M _ A Sh E;destruct vs as[|[[c]|?|? ?] [|? ?]];try discriminate Sh.
rewrite(YbHX s t c v(A(strlit "v")_ eq_refl)E).
pose proof(YbHe 8 c);apply Yhww;unfold wrap;lia.
Qed.
Lemma Yhwy {F}:@Yb1 F YA(Yh guestFn_rlp_list_header_len)128.
Proof.
refine(Ypa F[(strlit "rlp_header_len",Ye4 126)]5 _[strlit "payload_len"]_ _ _).
- apply specs_cons;[|exact specs_nil].
eapply Yt8;[found|].
intros s r t k M E G W;refine((_:@Yb1 F YA(Yh guestFn_rlp_header_len)126)s r t k M E G W).
refine(Ypa F[(strlit "rlp_be_len",Ye4 113)]5 _[strlit "n"]_ _ _).
+apply specs_cons;[|exact specs_nil];eapply Yt8;[found|apply length_price].
+intros vs w L;destruct vs as[|v[|? ?]];try discriminate L;unfold guestFn_rlp_header_len;walk;unfold after in*;lia.
- intros vs w L;destruct vs as[|v[|? ?]];try discriminate L;unfold guestFn_rlp_list_header_len;walk;unfold after in*;lia.
Qed.
Theorem Yhwz F:spec_ok F(strlit "rlp_list_header_len") (priced(fun _=>128) (fun _=>YFX 1 9)).
Proof.
eapply Yhwv;[found| |].
2:{ eapply Yhwu;[found|reflexivity|].
intros s t vs v M _ A Sh E;destruct vs as[|[[c]|?|? ?] [|? ?]];try discriminate Sh.
rewrite(YbHZ s t c v(proj1 M) (A(strlit "payload_len")_ eq_refl)E).
pose proof(YbHf c);apply Yhww;unfold wrap;lia. }
exact(@Yhwy F).
Qed.
Ltac paid:=unfold after,wrap in*;try lia.
Definition Yhx0 n:N:=30+22*n.
Theorem Yhx1 F:spec_ok F(strlit "rlp_put_be") (priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yhx0(w2n n)|_=>0 end) (fun _ _=>True)).
Proof.
eapply(body_ok F[]10);[exact(specs_nil)|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[v]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_put_be;walk;try solve[apply Hx;unfold Yhx0;paid].
apply(Ye2(fun l _ a=>exists c v,l=[(strlit "i",ValWord c);(strlit "dst",ValWord d);(strlit "v",ValWord v);(strlit "n",ValWord n)] /\w2n c<=w2n n/\a+22*w2n c<=22*w2n n+10)).
- exists n,v;split;[reflexivity|paid].
- intros l w' a(c&u& -> &L&A);reduce;split;[apply Hx;unfold Yhx0;paid|split;intro G].
+walk;try solve[apply Hx;unfold Yhx0;paid].
all:apply Ytt in G;cbn[word_cmp]in G;rewrite YpD in G;apply N.ltb_lt in G;change(w2n(n2w 0:word 64))with 0 in G;assert(Q:w2n(c-n2w 1)%w=w2n c-1)by(apply sub_value;change(w2n(n2w 1:word 64))with 1;lia).
exists(c-n2w 1)%w;eexists;split;[reflexivity|rewrite Q;paid].
+walk;try solve[apply Hx;unfold Yhx0;paid];apply Hr;[unfold Yhx0;paid|exact I].
Qed.
  Ltac numbers:=unfold after,wrap,Yhx0,YNL,Yct in*;lazy beta iota delta[YFX panSem.ValWord]in*.
Ltac spend Hx:=try solve[apply Hx;numbers;lia].
Definition written lo hi(d:word 64) (v:panSem.v 64):=w2n d<Yct/\YFX lo hi v.
Lemma Yhx2(x:word 64)hi:w2n x<=hi ->hi+1<wrap ->1<=w2n(n2w 1+x)%w/\w2n(n2w 1+x)%w<=hi+1.
Proof. intros H L;rewrite sum_value;change(w2n(n2w 1:word 64))with 1;unfold wrap in*;lia. Qed.
Ltac tables:=repeat(apply specs_cons;[|]);[..|exact specs_nil].
Ltac below_top:=match goal with|- w2n ?x<_=>match goal with H:YoB x|- _=>pose proof(proj2(YhwF x H));numbers;lia end end.
Definition YBH(vs:list(panSem.v 64)):word 64:=match vs with panSem.Val(Word d)::_=>d|_=>n2w 0 end.
Theorem Yhx3 F:spec_ok F(strlit "rlp_write_header") (priced(fun _=>380) (fun vs v=>written 1 9(YBH vs)v)).
Proof.
eapply(body_ok F[(strlit "rlp_be_len",_);(strlit "rlp_put_be",_)]10);[tables;[exact(Yhwx F)|exact(Yhx1 F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_write_header;walk;spend Hx.
all:apply Hr;[numbers;lia|unfold written,YBH;split;[below_top|]].
- refine(Yhww 1 9 1 _ _ _);unfold wrap;lia.
- refine(Yhx2 _ 8 _ _);[numbers;lia|unfold wrap;lia].
Qed.
Theorem Yhx4 F:spec_ok F(strlit "rlp_encode_word") (priced(fun _=>380) (fun vs v=>written 1 9(YBH vs)v)).
Proof.
eapply(body_ok F[(strlit "rlp_be_len",_);(strlit "rlp_put_be",_)]10);[tables;[exact(Yhwx F)|exact(Yhx1 F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_encode_word;walk;spend Hx.
all:apply Hr;[numbers;lia|unfold written,YBH;split;[below_top|]].
1,2:refine(Yhww 1 9 1 _ _ _);unfold wrap;lia.
refine(Yhx2 _ 8 _ _);[numbers;lia|unfold wrap;lia].
Qed.
Theorem Yhx5 F:spec_ok F(strlit "rlp_encode_list_header") (priced(fun _=>390) (fun vs v=>written 1 9(YBH vs)v)).
Proof.
eapply(body_ok F[(strlit "rlp_write_header",_)]10);[tables;exact(Yhx3 F)|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_encode_list_header;walk;spend Hx.
apply Hr;[numbers;lia|assumption].
Qed.
  Definition Yi0(n:N):N:=300+20*N.min n YgD.
Definition paid_copy(h:N) (d s n:word 64) (l:env) (w:world) (a:N):Prop:=exists c,l=[(strlit "i",ValWord c);(strlit "dst",ValWord d);(strlit "src",ValWord s);(strlit "n",ValWord n)] /\ (inside d(w2n c) /\w2n c<=w2n n) /\a<=h+20*w2n c.
Ltac YZS:=to_bound;unfold after in*;match goal with I:inside ?d(w2n ?c),L:w2n ?c<=w2n ?n,A:_<=_+20*w2n ?c|- _<=Yi0(w2n ?n)=>pose proof(Y3t d _ I);unfold Yi0,YgD in*;lia end.
Ltac Yhx6 h d s n:=apply(Ye2(paid_copy h d s n)); [first[eexists;split;[reflexivity|split;[split;[first[assumption|left;reflexivity]|first[assumption|apply N.le_0_l]]|unfold after in*;first[lia|change(w2n(n2w 0:word 64))with 0;lia]]]] |intros ? ? ? (?c& -> & (?In& ?Le) & ?Co);reduce;split;[YZS|split;intro]].
Ltac paid_next:=match goal with G:(if word_cmp asm.NotLower ?n(?c+n2w ?z)%w then _ else _)<>_,E:w2n(?c+n2w ?z)%w=_,I:inside ?d(w2n ?c+?z),Co:_<=_+_*_|- _=>eexists;split;[reflexivity|split;[split;[rewrite E;exact I|rewrite E;exact(YhwK n c z E G)]|rewrite E;unfold after in*;lia]]end.
Ltac paid_round:=walk;try solve[YZS];match goal with I:inside ?d(w2n ?c) |- _=>first[match goal with A:ordinaryDomain(d+c)%w,B:ordinaryDomain(d+(c+n2w 24))%w|- _=>destruct(YhwJ d c 24 32 I eq_refl eq_refl A B)as[?In' ?E']end|match goal with A:YoB(d+c)%w,B:YoB(d+(c+n2w 7))%w|- _=>destruct(copy_step d c 7 8 I eq_refl eq_refl A B)as[?In' ?E']end|match goal with A:ordinaryDomain(d+c)%w|- _=>destruct(YhwJ d c 0 8 I eq_refl eq_refl A)as[?In' ?E'];[rewrite(proj1 WORD_ADD_0);exact A|]end]end;paid_next.
Ltac paid_last d s n:=Yhx6 90 d s n; [walk;try solve[YZS];match goal with A:YoB(d+?c)%w,G:_<>_,In:inside d(w2n ?c),Co:_<=_+_*_|- _=>destruct(copy_step d c 0 1 In eq_refl eq_refl A)as[In' E'];[rewrite(proj1 WORD_ADD_0);exact A|];apply Ytt in G;cbn[word_cmp]in G;rewrite YpD in G;apply N.ltb_lt in G;eexists;split;[reflexivity|rewrite E';split;[split;[exact In'|lia]|unfold after in*;lia]]end|walk;try solve[YZS];match goal with Hr:forall v w' k,_ ->_ ->_|- _=>apply Hr end; [YZS|unfold copied;match goal with G:_=n2w 0,In:inside d(w2n ?c) |- _=>apply YyW in G;cbn[word_cmp]in G;rewrite YpD in G;apply N.ltb_ge in G;replace(w2n n)with(w2n c)by lia;exact In end]].
Theorem Y78 F:spec_ok F(strlit "memcpy") (priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yi0(w2n n)|_=>0 end)copied).
Proof.
apply(body_ok F[]30 _ _ _ _ _(specs_nil) (proj2 scan_code_lookup)eq_refl).
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[s]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_memcpy;open_step;walk;try solve[apply Hx;unfold after,Yi0;lia].
- Yhx6 40 d s n;[paid_round|].
Yhx6 60 d s n;[paid_round|].
Yhx6 75 d s n;[paid_round|].
paid_last d s n.
- Yhx6 75 d s n;[paid_round|].
paid_last d s n.
Qed.
  Definition YOm(vs:list(panSem.v 64)) (v:panSem.v 64):=match vs with[panSem.Val(Word d);_;panSem.Val(Word n)]=>w2n d<Yct/\match v with panSem.Val(Word c)=>1<=w2n c/\w2n n<=w2n c/\w2n c<=w2n n+9/\w2n d+w2n c<=Yct+31|_=>False end|_=>False end.
Lemma equal_test(a b:word 64):(if word_cmp asm.Equal a b then n2w 1 else n2w 0:word 64)<>n2w 0 ->a=b.
Proof. intro H;apply Ytt in H;exact(proj1(bool_decide_spec _)H). Qed.
Definition Ys2(n:N):N:=800+20*N.min n YgD.
Lemma Yhx7(d h n:word 64):w2n d<Yct ->1<=w2n h ->w2n h<=9 ->inside(d+h)%w(w2n n) ->1<=w2n(h+n)%w/\w2n n<=w2n(h+n)%w/\w2n(h+n)%w<=w2n n+9/\w2n d+w2n(h+n)%w<=Yct+31.
Proof.
intros D A B I;pose proof(Y3t _ _ I)as Sz;unfold YgD in Sz;rewrite(sum_value h n)by(unfold wrap;lia).
pose proof(sum_value d h ltac:(unfold wrap,Yct in*;lia))as E;unfold inside in I;rewrite E in I;unfold YNL,Yct in*;lia.
Qed.
Lemma one_byte(d:word 64):w2n d<Yct ->1<=w2n(n2w 1:word 64) /\w2n(n2w 1:word 64)<=w2n(n2w 1:word 64) /\w2n(n2w 1:word 64)<=w2n(n2w 1:word 64)+9/\w2n d+w2n(n2w 1:word 64)<=Yct+31.
Proof. change(w2n(n2w 1:word 64))with 1;lia. Qed.
Ltac base_known:=match goal with|- ?A/\_=>let D:=fresh "Dom" in assert(D:A)by first[below_top|assumption];split;[exact D|]end.
Ltac use_equal:=match goal with G:(if word_cmp asm.Equal ?n _ then _ else _)<>_|- _=>apply equal_test in G;subst n end.
Theorem Yhx8 F:spec_ok F(strlit "rlp_encode_bytes") (priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Ys2(w2n n)|_=>0 end)YOm).
Proof.
eapply(body_ok F[(strlit "rlp_write_header",_);(strlit "memcpy",_)]10);[tables;[exact(Yhx3 F)|exact(Y78 F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[s]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_encode_bytes;walk;try solve[apply Hx;unfold Ys2,Yi0 in*;numbers;lia].
all:apply Hr;[unfold Ys2,Yi0 in*;numbers;lia|unfold YOm].
all:try match goal with H:written _ _ _ _|- _=>unfold written,YBH in H;destruct H as[? H];lazy beta iota delta[YFX panSem.ValWord]in H;destruct H end.
all:base_known.
all:try solve[match goal with C:copied _ _|- _=>unfold copied in C;apply Yhx7;assumption end].
all:use_equal;refine(one_byte _ _);assumption.
Qed.
End Qrl.
Module QcJe.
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
Import QaP QeQ Qay QbM Qao QT QN Qds Qg3 QrN Qrl QjE Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
  Definition half:N:=9223372036854775808.
Lemma Yhx9(a b:word 64):w2n a<half ->w2n b<half ->word_cmp asm.Less a b=(w2n a<?w2n b).
Proof.
intros A B;cbn[word_cmp];rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with half.
destruct(N.leb_spec half(w2n a));[lia|];destruct(N.leb_spec half(w2n b));[lia|].
destruct(N.ltb_spec(w2n a) (w2n b)),(Z.ltb_spec(Z.of_N(w2n a)) (Z.of_N(w2n b)));try reflexivity;lia.
Qed.
Lemma YhxA(a b:word 64):w2n a<half ->half<=w2n b ->word_cmp asm.Less a b=false.
Proof.
intros A B;pose proof(Yi8 b)as W;cbn[word_cmp];rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with half;change(dimword 64)with wrap.
destruct(N.leb_spec half(w2n a));[lia|];destruct(N.leb_spec half(w2n b));[|lia].
apply Z.ltb_ge;lia.
Qed.
Ltac numbers:=unfold after,wrap,half in*.
Lemma add_one(c:word 64):w2n c+1<wrap ->w2n(c+n2w 1)%w=w2n c+1.
Proof. intro H;rewrite sum_value;change(w2n(n2w 1:word 64))with 1;[reflexivity|exact H]. Qed.
Definition YXa:N:=1700.
Theorem YhxB {F}:@Yb1 F YA(Yh guestFn_bal_sort_gt)YXa.
Proof.
refine(Ypa F[]12 _[strlit "a";strlit "b";strlit "kind"]_ specs_nil _).
intros vs w L;destruct vs as[|a[|b[|kind[|? ?]]]];try discriminate L;clear L.
assert(Loop:forall(len:word 64)w1 h kn,w2n len<=32 ->h<=60 ->(forall c w2 a0,a0<=70+45*w2n len ->kn[(strlit "k",ValWord c);(strlit "len",ValWord len);(strlit "a",a);(strlit "b",b);(strlit "kind",kind)]w2 a0) ->goes[]11(match Yh guestFn_bal_sort_gt with Seq _(Dec _ _ _(Seq _(Dec _ _ _(Seq q _))))=>q|_=>panLang.Skip end) [(strlit "k",ValWord(n2w 0));(strlit "len",ValWord len);(strlit "a",a);(strlit "b",b);(strlit "kind",kind)]w1 h(fun k=>k<=YXa) (fun _ _ k=>k<=YXa)kn(fun _ _ k=>k<=YXa)).
{ intros len w1 h kn Lb Hh Kn;unfold guestFn_bal_sort_gt,Yh,panLang.body.
apply(Ye2(fun l _ a0=>exists c:word 64,l=[(strlit "k",ValWord c);(strlit "len",ValWord len);(strlit "a",a);(strlit "b",b);(strlit "kind",kind)] /\w2n c<=w2n len/\a0<=62+45*w2n c)).
- eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;numbers;lia].
- intros l w2 a0(c& -> &Lc&Co);reduce;split;[unfold YXa;numbers;lia|split;intro G].
+apply Ytt in G;rewrite Yhx9 in G by(unfold half;lia);apply N.ltb_lt in G.
walk;try solve[unfold YXa;numbers;lia].
assert(E:=add_one c ltac:(unfold wrap;lia)).
exists(c+n2w 1)%w;split;[reflexivity|rewrite E;numbers;lia].
+apply Kn;numbers;lia. }
unfold guestFn_bal_sort_gt;walk;try solve[unfold YXa;numbers;lia].
all:apply Loop;[vm_compute;discriminate|numbers;lia|intros c w2 a0 Q].
all:walk;unfold YXa;match type of Q with _<=70+45*w2n ?x=>change(w2n x)with 20 in Q||change(w2n x)with 32 in Q end;numbers;lia.
Qed.
Definition YhxC:prog 64:=match Yh guestFn_sort_elems with Seq _(DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ q)_))))))=>q|_=>panLang.Skip end.
  Lemma YhxD(a b:bool):word_and(if word_cmp asm.NotEqual(n2w 0) (if a then n2w 1 else n2w 0:word 64)then n2w 1 else n2w 0) (word_and(if word_cmp asm.NotEqual(n2w 0) (if b then n2w 1 else n2w 0:word 64)then n2w 1 else n2w 0:word 64) (word_1comp(n2w 0)))<>n2w 0 ->a=true/\b=true.
Proof. destruct a,b;intro H;try(split;reflexivity);exfalso;apply H;apply w2n_11;vm_compute;reflexivity. Qed.
Definition YhxE(v:panSem.v 64):N:=match v with panSem.Val(Word n)=>Yi0(w2n n)|_=>0 end.
Definition YhxF:specs:=[(strlit "bal_sort_gt",Ye4 YXa);(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yi0(w2n n)|_=>0 end)copied)].
Definition step_price(m:N):N:=m+YXa+100.
Definition YuB(m:N):N:=step_price m+200.
Definition YUD(m n:N):N:=YuB m*n+300.
Definition merge_state(base:env) (m:N) (Lf mid right:word 64) (h:N) (l:env) (_:world) (a:N):Prop:=exists i j k:word 64,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::(strlit "right",ValWord right)::(strlit "mid",ValWord mid)::(strlit "left",ValWord Lf)::base/\ (w2n Lf<=w2n i<=w2n mid/\w2n mid<=w2n j<=w2n right) /\a<=h+step_price m*(w2n i-w2n Lf+(w2n j-w2n mid)).
Definition pass_env(n W:word 64) (src dst e kind:panSem.v 64):env:=[(strlit "width",ValWord W);(strlit "n",ValWord n);(strlit "src",src);(strlit "dst",dst);(strlit "esz",e);(strlit "kind",kind)].
Lemma lower_test(a b:word 64):(if word_cmp asm.Lower a b then n2w 1 else n2w 0:word 64)<>n2w 0 ->w2n a<w2n b.
Proof. intro H;apply Ytt in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_lt;exact H. Qed.
Lemma YhxG(a b:word 64):(if word_cmp asm.Lower a b then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n b<=w2n a.
Proof. intro H;apply YyW in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge;exact H. Qed.
Ltac clamps:=repeat match goal with H:_<>n2w 0|- _=>apply lower_test in H|H:(if word_cmp asm.Lower _ _ then _ else _)=n2w 0|- _=>apply YhxG in H end.
Ltac less_test:=match goal with G:(if word_cmp asm.Less _ _ then _ else _)<>_|- _=>apply Ytt in G;rewrite Yhx9 in G by(unfold half in*;lia);apply N.ltb_lt in G end.
Ltac paid_step:=match goal with Paid:?a<=_+?s*?x,T1:_+?s*?y+200<=_|- _=>assert(P1:s*x<=s*y)by(apply N.mul_le_mono_l;lia)end;unfold YUD,step_price,YhxE,after in*;lia.
Ltac paid_more:=match goal with Paid:?a<=_+?s*?x,T1:_+?s*?y+200<=_|- _=>assert(P1:s*x+s<=s*y)by(rewrite<-N.mul_succ_r;apply N.mul_le_mono_l;lia)end.
Ltac YhxH:=unfold after in*;cbn[YhxE]in*;unfold YUD,step_price in*;lia.
Ltac up1 c:=let E:=fresh "Up" in assert(E:=add_one c ltac:(unfold half,wrap in*;lia)).
Ltac placed:=match goal with|- merge_state _ _ _ _ _ _((_,panSem.Val(Word ?k'))::(_,panSem.Val(Word ?j'))::(_,panSem.Val(Word ?i'))::_)_ _=>try match i' with(?c+_)%w=>up1 c end;try match j' with(?c+_)%w=>up1 c end;exists i',j',k';split;[reflexivity|split;[split;lia|]]end;match goal with P1:?s*?x+?s<=_|- _<=_+?s*?z=>assert(Z:s*z=s*x+s)by(rewrite<-N.mul_succ_r;f_equal;lia);rewrite Z;clear Z end;YhxH.
Ltac merges base m L mid right n:=let h:=match goal with|- goes _ _ _ _ _ ?a _ _ _ _=>a end in apply(Ye2(merge_state base m L mid right h)); [first[eexists _,_,_;split;[reflexivity|split;[split;lia|unfold after;lia]]|let F0:=fresh in idtac] |let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in let Co:=fresh "Paid" in intros ? ? ? (i&j&k& -> & ((? & ?) & (? & ?)) &Co);unfold pass_env;reduce].
Ltac merges_again base m L n:=lazymatch goal with Paid:_<= ?h+step_price m*(w2n ?i-w2n L+(w2n ?j-w2n ?mid)),Hj:w2n ?j<=w2n ?right,T1:_+step_price m*(w2n ?right-w2n L)+200<=_|- _=>apply(Ye2(merge_state base m L mid right(h+20))); [eexists _,_,_;split;[reflexivity|split;[split;split;assumption|unfold after in*;lia]] |clear dependent i;clear dependent j;let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in let Co:=fresh "Paid" in intros ? ? ? (i&j&k& -> & ((? & ?) & (? & ?)) &Co);unfold pass_env;reduce;split;[paid_step|split;[intro;less_test;paid_more;walk;subst m;first[solve[YhxH]|placed]|intros _]]]end.
Theorem YhxI(n W:word 64) (src dst e kind:panSem.v 64)w:w2n n<half ->0<w2n W<=half ->let m:=YhxE e in goes YhxF 40 YhxC(pass_env n W src dst e kind)w 0(fun k=>k<=YUD m(w2n n)) (fun _ _ k=>k<=YUD m(w2n n)) (fun l _ k=>k<=YUD m(w2n n) /\exists src' dst',l=pass_env n(W*n2w 2)%w src' dst' e kind) (fun _ _ k=>k<=YUD m(w2n n)).
Proof.
intros Small Wide m.
unfold pass_env,YhxF;cbv beta iota delta[YhxC guestFn_sort_elems Yh panLang.body].
open_step;split;[unfold YUD;numbers;lia|].
apply(Ye2(fun l _ a=>exists L:word 64,l=(strlit "left",ValWord L)::pass_env n W src dst e kind/\w2n L<=w2n n/\a<=20+YuB m*w2n L)).
- exists(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;numbers;lia].
- intros l w1 a(L& -> &Ln&Co);unfold pass_env;reduce.
assert(Cn:a<=20+YuB m*w2n n)by nia.
split;[unfold YUD;numbers;lia|split;intro G].
+apply Ytt in G;rewrite Yhx9 in G by(unfold half in*;lia);apply N.ltb_lt in G.
assert(Tn:YuB m*w2n L+YuB m<=YuB m*w2n n)by nia.
walk.
all:try solve[unfold YUD;numbers;lia].
all:assert(S1:=sum_value L W ltac:(unfold half,wrap in*;lia));assert(S2:=sum_value n W ltac:(unfold half,wrap in*;lia)).
all:try assert(S3:=sum_value(L+W)%w W ltac:(clamps;unfold half,wrap in*;lia)).
all:clamps.
all:lazymatch goal with|- goes _ _ _((_,ValWord ?r)::_::_::(_,_)::(_,ValWord ?q)::_)_ _ _ _ _ _=>idtac|_=>idtac end.
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>assert(O1:w2n L<w2n mid)by lia;assert(O2:w2n mid<=w2n right)by lia;assert(O3:w2n right<=w2n n)by lia;clear S1 S2;try clear S3;assert(T1:YuB m*w2n L+step_price m*(w2n right-w2n L)+200<=YuB m*w2n right)by(unfold YuB;replace(w2n right)with(w2n L+(w2n right-w2n L))at 2 by lia;nia);assert(T2:YuB m*w2n right<=YuB m*w2n n)by(apply N.mul_le_mono_l;lia);merges(pass_env n W src dst e kind)m L mid right n end end.
all:split;[try paid_step|split;[intro G2;apply YhxD in G2;destruct G2 as[G2 G3];rewrite Yhx9 in G2,G3 by(unfold half in*;lia);apply N.ltb_lt in G2,G3|intros _]].
all:lazymatch goal with|- goes _ _ _ _ _ _ _ _ _ _=>idtac| |- _=>paid_more;walk;subst m;first[solve[YhxH]|placed]end.
all:merges_again(pass_env n W src dst e kind)m L n.
all:merges_again(pass_env n W src dst e kind)m L n.
all:walk;first[paid_step|eexists;split;[reflexivity|split;[assumption|paid_step]]].
+walk;first[unfold YUD;numbers;lia|eexists _,_;reflexivity].
Qed.
End QcJe.
Module QcJf.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
    Definition rows_cap:N:=3888119741.
Definition few(n:word 64):Prop:=w2n n<=rows_cap \/half<=w2n n.
Lemma signed_true(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)<>n2w 0 ->w2n c<w2n n/\w2n n<half.
Proof.
intros C G;apply Ytt in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[|rewrite YhxA in G by assumption;discriminate G].
rewrite Yhx9 in G by assumption;apply N.ltb_lt in G;split;assumption.
Qed.
Lemma signed_false(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n n<=w2n c \/half<=w2n n.
Proof.
intros C G;apply YyW in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[left|right;exact H].
rewrite Yhx9 in G by assumption;apply N.ltb_ge in G;exact G.
Qed.
Lemma prefix_step(d k e:word 64):inside d(w2n k*w2n e) ->15<w2n e ->inside(d+k*e)%w(w2n e) ->inside d((w2n k+1)*w2n e).
Proof.
intros P Pos In;destruct P as[Z|[Lo Hi]].
- assert(Zk:w2n k=0)by nia;assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In.
- destruct(N.eq_dec(w2n k)0)as[Zk|Nk].
{ assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In. }
assert(Ek:w2n(k*e)%w=w2n k*w2n e)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with wrap;unfold Yct,wrap in*;lia).
assert(Ed:w2n(d+k*e)%w=w2n d+w2n k*w2n e)by(rewrite sum_value;rewrite Ek;[reflexivity|unfold Yct,wrap in*;lia]).
right;unfold inside in In;rewrite Ed in In;split;[exact Lo|lia].
Qed.
Definition far_price:N:=190*YgD+10000.
Lemma prefix_price(d k e:word 64):inside d(w2n k*w2n e) ->15<w2n e ->YuB(Yi0(w2n e))*w2n k<=164*YgD/\Yi0(w2n e)<=300+20*YgD.
Proof.
intros P Pos;apply Y3t in P;unfold YuB,step_price,Yi0,YXa,YgD in*.
split;[|lia];assert(16*w2n k<=w2n k*w2n e)by nia.
assert(20*N.min(w2n e)31104957928*w2n k<=20*(w2n k*w2n e))by nia.
nia.
Qed.
  Definition far_state(base:env) (m:N) (dst e Lf lo mid right:word 64) (h:N) (l:env) (_:world) (a:N):Prop:=exists i j k:word 64,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::(strlit "right",ValWord right)::(strlit "mid",ValWord mid)::(strlit "left",ValWord Lf)::base/\ (w2n lo<=w2n i<=w2n mid/\w2n mid<=w2n j<=w2n right) /\(w2n k+w2n mid=w2n i+w2n j/\inside dst(w2n k*w2n e)) /\a<=h+YuB m*w2n Lf+step_price m*(w2n k-w2n Lf).
Lemma placed_one m h l a b k:a<=h+YuB m*l+step_price m*(k-l) ->l<=k ->b<=a+m+YXa+90 ->b<=h+YuB m*l+step_price m*(k+1-l).
Proof. intros A L B;replace(k+1-l)with(k-l+1)by lia;rewrite N.mul_add_distr_l,N.mul_1_r;unfold step_price in*;lia. Qed.
Lemma turn_cost m h l a k:a<=h+YuB m*l+step_price m*(k-l) ->l<=k ->a<=h+YuB m*k.
Proof.
intros A L;assert(step_price m*(k-l)<=YuB m*(k-l))by(apply N.mul_le_mono_r;unfold YuB;lia).
assert(YuB m*k=YuB m*l+YuB m*(k-l))by(rewrite<-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Lemma turn_done m h l a b k:a<=h+YuB m*l+step_price m*(k-l) ->l<k ->b<=a+10 ->h<=200 ->b<=20+YuB m*k.
Proof.
intros A L B Hh;assert(YuB m*(k-l)=step_price m*(k-l)+200*(k-l))by(unfold YuB;lia).
assert(YuB m*k=YuB m*l+YuB m*(k-l))by(rewrite<-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Ltac far_cost:=match goal with P:inside ?d(w2n ?k*w2n ?e),Pos:15<w2n ?e|- _=>let U:=fresh in let V:=fresh in destruct(prefix_price d k e P Pos)as[U V];try match goal with Pd:_<=_+YuB _*w2n ?l+step_price _*(w2n k-w2n ?l) |- _=>let Q:=fresh in assert(Q:=turn_cost _ _ _ _ _ Pd ltac:(lia));clear Pd end;unfold after in*;unfold far_price,YgD,YXa in*;lia end.
Ltac far_placed:=match goal with|- far_state _ _ ?d ?e _ _ _ _ _((_,panSem.Val(Word(?k+_)%w))::(_,panSem.Val(Word ?j'))::(_,panSem.Val(Word ?i'))::_)_ _=>match goal with P:inside d(w2n k*w2n e),Pos:15<w2n e,In:copied _ _,Ek:w2n k+_=_+_|- _=>let Q:=fresh in let U:=fresh in assert(Q:=prefix_step d k e P Pos In);assert(U:=add_one k ltac:(unfold half,wrap in*;lia));try match i' with(?c+_)%w=>up1 c end;try match j' with(?c+_)%w=>up1 c end;exists i',j',(k+n2w 1)%w;split;[reflexivity|split;[split;lia|split;[rewrite U;split;[lia|exact Q]|rewrite U;eapply placed_one;[eassumption|lia|unfold after,YXa in*;lia]]]]end end.
Ltac far_round:=walk;first[solve[far_cost]|far_placed].
Ltac far_loop base m dst e L lo mid right h:=apply(Ye2(far_state base m dst e L lo mid right h)); [first[eexists _,_,_;split;[reflexivity|split;[split;split;first[assumption|lia]|split;[split;[first[assumption|lia]|assumption]|first[unfold after in*;lia|rewrite N.sub_diag,N.mul_0_r;unfold after in*;lia]]]]] |repeat match goal with H:_<=_+YuB m*_+step_price m*_|- _=>clear H end;let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in let Co:=fresh "Paid" in intros ? ? ? (i&j&k& -> & ((? & ?) & (? & ?)) & (? & ?) &Co);unfold pass_env;reduce;split;[far_cost|split]].
Theorem far_goes(n W:word 64) (src:panSem.v 64) (dst e:word 64) (kind:panSem.v 64)w:w2n n<half ->0<w2n W<=half ->15<w2n e ->goes YhxF 40 YhxC(pass_env n W src(ValWord dst) (ValWord e)kind)w 0(fun k=>k<=far_price) (fun _ _ k=>k<=far_price) (fun l _ k=>k<=far_price/\inside dst(w2n n*w2n e) /\l=pass_env n(W*n2w 2)%w(ValWord dst)src(ValWord e)kind) (fun _ _ k=>k<=far_price).
Proof.
intros Small Wide Pos.
unfold pass_env,YhxF;cbv beta iota delta[YhxC guestFn_sort_elems Yh panLang.body].
open_step;split;[unfold far_price;numbers;lia|].
apply(Ye2(fun l _ a=>exists L:word 64,l=(strlit "left",ValWord L)::pass_env n W src(ValWord dst) (ValWord e)kind/\w2n L<=w2n n/\inside dst(w2n L*w2n e) /\a<=20+YuB(Yi0(w2n e))*w2n L)).
- exists(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[lia|split;[left;reflexivity|numbers;lia]]].
- intros l w1 a(L& -> &Ln&InL&Co);unfold pass_env;reduce.
split;[far_cost|split;intro G].
+less_test.
walk.
all:try solve[far_cost].
all:assert(S1:=sum_value L W ltac:(unfold half,wrap in*;lia));assert(S2:=sum_value n W ltac:(unfold half,wrap in*;lia)).
all:try assert(S3:=sum_value(L+W)%w W ltac:(clamps;unfold half,wrap in*;lia)).
all:clamps.
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>assert(O1:w2n L<w2n mid)by lia;assert(O2:w2n mid<=w2n right)by lia;assert(O3:w2n right<=w2n n)by lia;clear S1 S2;try clear S3;far_loop(pass_env n W src(ValWord dst) (ValWord e)kind) (Yi0(w2n e))dst e L L mid right(20+60)end end.
all:idtac "A".
all:try(intro G2;apply YhxD in G2;destruct G2 as[G2 G3];rewrite Yhx9 in G2,G3 by(unfold half in*;lia);apply N.ltb_lt in G2,G3).
all:lazymatch goal with|- _ ->_=>intros _| |- _=>far_round end.
all:idtac "B".
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>far_loop(pass_env n W src(ValWord dst) (ValWord e)kind) (Yi0(w2n e))dst e L L mid right(20+60+20)end end.
all:lazymatch goal with|- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in*;lia]|unfold half in*;lia]end.
all:idtac "C".
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>far_loop(pass_env n W src(ValWord dst) (ValWord e)kind) (Yi0(w2n e))dst e L mid mid right(20+60+20+20)end end.
all:lazymatch goal with|- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in*;lia]|unfold half in*;lia]end.
all:idtac "D".
all:walk.
all:first[solve[far_cost]|match goal with|- exists L0:word 64,(_,panSem.Val(Word ?r))::_=_/\_=>exists r;split;[reflexivity|split;[assumption|]]end;match goal with Ek:w2n ?k+_=_+_,P:inside ?d(w2n ?k*_) |- inside ?d(w2n ?r*_) /\_=>assert(Er:w2n k=w2n r)by lia;rewrite<-Er;split;[exact P|eapply turn_done;[eassumption|lia|unfold after;lia|lia]]end].
+assert(Size:inside dst(w2n n*w2n e)).
{ assert(D:w2n n<=w2n L)by(apply signed_false in G;[lia|lia]).
replace(w2n n)with(w2n L)by lia;exact InL. }
walk;first[exact Size|far_cost|reflexivity].
Qed.
End QcJf.
Module QcJg.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
    Definition rows_cap:N:=3888119741.
Definition few(n:word 64):Prop:=w2n n<=rows_cap \/half<=w2n n.
Lemma signed_true(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)<>n2w 0 ->w2n c<w2n n/\w2n n<half.
Proof.
intros C G;apply Ytt in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[|rewrite YhxA in G by assumption;discriminate G].
rewrite Yhx9 in G by assumption;apply N.ltb_lt in G;split;assumption.
Qed.
Lemma signed_false(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n n<=w2n c \/half<=w2n n.
Proof.
intros C G;apply YyW in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[left|right;exact H].
rewrite Yhx9 in G by assumption;apply N.ltb_ge in G;exact G.
Qed.
Lemma prefix_step(d k e:word 64):inside d(w2n k*w2n e) ->0<w2n e ->inside(d+k*e)%w(w2n e) ->inside d((w2n k+1)*w2n e).
Proof.
intros P Pos In;destruct P as[Z|[Lo Hi]].
- assert(Zk:w2n k=0)by nia;assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In.
- destruct(N.eq_dec(w2n k)0)as[Zk|Nk].
{ assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In. }
assert(Ek:w2n(k*e)%w=w2n k*w2n e)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with wrap;unfold Yct,wrap in*;lia).
assert(Ed:w2n(d+k*e)%w=w2n d+w2n k*w2n e)by(rewrite sum_value;rewrite Ek;[reflexivity|unfold Yct,wrap in*;lia]).
right;unfold inside in In;rewrite Ed in In;split;[exact Lo|lia].
Qed.
Definition far_price:N:=2400*YgD+10000.
Lemma prefix_price(d k e:word 64):inside d(w2n k*w2n e) ->0<w2n e ->YuB(Yi0(w2n e))*w2n k<=2320*YgD/\Yi0(w2n e)<=300+20*YgD.
Proof.
intros P Pos;apply Y3t in P;unfold YuB,step_price,Yi0,YXa,YgD in*.
split;[|lia];assert(w2n k<=w2n k*w2n e)by nia.
assert(20*N.min(w2n e)31104957928*w2n k<=20*(w2n k*w2n e))by nia.
nia.
Qed.
  Definition far_state(base:env) (m:N) (dst e Lf lo mid right:word 64) (h:N) (l:env) (_:world) (a:N):Prop:=exists i j k:word 64,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::(strlit "right",ValWord right)::(strlit "mid",ValWord mid)::(strlit "left",ValWord Lf)::base/\ (w2n lo<=w2n i<=w2n mid/\w2n mid<=w2n j<=w2n right) /\(w2n k+w2n mid=w2n i+w2n j/\inside dst(w2n k*w2n e)) /\a<=h+YuB m*w2n Lf+step_price m*(w2n k-w2n Lf).
Lemma placed_one m h l a b k:a<=h+YuB m*l+step_price m*(k-l) ->l<=k ->b<=a+m+YXa+90 ->b<=h+YuB m*l+step_price m*(k+1-l).
Proof. intros A L B;replace(k+1-l)with(k-l+1)by lia;rewrite N.mul_add_distr_l,N.mul_1_r;unfold step_price in*;lia. Qed.
Lemma turn_cost m h l a k:a<=h+YuB m*l+step_price m*(k-l) ->l<=k ->a<=h+YuB m*k.
Proof.
intros A L;assert(step_price m*(k-l)<=YuB m*(k-l))by(apply N.mul_le_mono_r;unfold YuB;lia).
assert(YuB m*k=YuB m*l+YuB m*(k-l))by(rewrite<-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Lemma turn_done m h l a b k:a<=h+YuB m*l+step_price m*(k-l) ->l<k ->b<=a+10 ->h<=200 ->b<=20+YuB m*k.
Proof.
intros A L B Hh;assert(YuB m*(k-l)=step_price m*(k-l)+200*(k-l))by(unfold YuB;lia).
assert(YuB m*k=YuB m*l+YuB m*(k-l))by(rewrite<-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Ltac far_cost:=match goal with P:inside ?d(w2n ?k*w2n ?e),Pos:0<w2n ?e|- _=>let U:=fresh in let V:=fresh in destruct(prefix_price d k e P Pos)as[U V];try match goal with Pd:_<=_+YuB _*w2n ?l+step_price _*(w2n k-w2n ?l) |- _=>let Q:=fresh in assert(Q:=turn_cost _ _ _ _ _ Pd ltac:(lia));clear Pd end;unfold after in*;unfold far_price,YgD,YXa in*;lia end.
Ltac far_placed:=match goal with|- far_state _ _ ?d ?e _ _ _ _ _((_,panSem.Val(Word(?k+_)%w))::(_,panSem.Val(Word ?j'))::(_,panSem.Val(Word ?i'))::_)_ _=>match goal with P:inside d(w2n k*w2n e),Pos:0<w2n e,In:copied _ _,Ek:w2n k+_=_+_|- _=>let Q:=fresh in let U:=fresh in assert(Q:=prefix_step d k e P Pos In);assert(U:=add_one k ltac:(unfold half,wrap in*;lia));try match i' with(?c+_)%w=>up1 c end;try match j' with(?c+_)%w=>up1 c end;exists i',j',(k+n2w 1)%w;split;[reflexivity|split;[split;lia|split;[rewrite U;split;[lia|exact Q]|rewrite U;eapply placed_one;[eassumption|lia|unfold after,YXa in*;lia]]]]end end.
Ltac far_round:=walk;first[solve[far_cost]|far_placed].
Ltac far_loop base m dst e L lo mid right h:=apply(Ye2(far_state base m dst e L lo mid right h)); [first[eexists _,_,_;split;[reflexivity|split;[split;split;first[assumption|lia]|split;[split;[first[assumption|lia]|assumption]|first[unfold after in*;lia|rewrite N.sub_diag,N.mul_0_r;unfold after in*;lia]]]]] |repeat match goal with H:_<=_+YuB m*_+step_price m*_|- _=>clear H end;let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in let Co:=fresh "Paid" in intros ? ? ? (i&j&k& -> & ((? & ?) & (? & ?)) & (? & ?) &Co);unfold pass_env;reduce;split;[far_cost|split]].
Theorem far_goes(n W:word 64) (src:panSem.v 64) (dst e:word 64) (kind:panSem.v 64)w:w2n n<half ->0<w2n W<=half ->0<w2n e ->goes YhxF 40 YhxC(pass_env n W src(ValWord dst) (ValWord e)kind)w 0(fun k=>k<=far_price) (fun _ _ k=>k<=far_price) (fun l _ k=>k<=far_price/\l=pass_env n(W*n2w 2)%w(ValWord dst)src(ValWord e)kind) (fun _ _ k=>k<=far_price).
Proof.
intros Small Wide Pos.
unfold pass_env,YhxF;cbv beta iota delta[YhxC guestFn_sort_elems Yh panLang.body].
open_step;split;[unfold far_price;numbers;lia|].
apply(Ye2(fun l _ a=>exists L:word 64,l=(strlit "left",ValWord L)::pass_env n W src(ValWord dst) (ValWord e)kind/\w2n L<=w2n n/\inside dst(w2n L*w2n e) /\a<=20+YuB(Yi0(w2n e))*w2n L)).
- exists(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[lia|split;[left;reflexivity|numbers;lia]]].
- intros l w1 a(L& -> &Ln&InL&Co);unfold pass_env;reduce.
split;[far_cost|split;intro G].
+less_test.
walk.
all:try solve[far_cost].
all:assert(S1:=sum_value L W ltac:(unfold half,wrap in*;lia));assert(S2:=sum_value n W ltac:(unfold half,wrap in*;lia)).
all:try assert(S3:=sum_value(L+W)%w W ltac:(clamps;unfold half,wrap in*;lia)).
all:clamps.
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>assert(O1:w2n L<w2n mid)by lia;assert(O2:w2n mid<=w2n right)by lia;assert(O3:w2n right<=w2n n)by lia;clear S1 S2;try clear S3;far_loop(pass_env n W src(ValWord dst) (ValWord e)kind) (Yi0(w2n e))dst e L L mid right(20+60)end end.
all:idtac "A".
all:try(intro G2;apply YhxD in G2;destruct G2 as[G2 G3];rewrite Yhx9 in G2,G3 by(unfold half in*;lia);apply N.ltb_lt in G2,G3).
all:lazymatch goal with|- _ ->_=>intros _| |- _=>far_round end.
all:idtac "B".
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>far_loop(pass_env n W src(ValWord dst) (ValWord e)kind) (Yi0(w2n e))dst e L L mid right(20+60+20)end end.
all:lazymatch goal with|- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in*;lia]|unfold half in*;lia]end.
all:idtac "C".
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>far_loop(pass_env n W src(ValWord dst) (ValWord e)kind) (Yi0(w2n e))dst e L mid mid right(20+60+20+20)end end.
all:lazymatch goal with|- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in*;lia]|unfold half in*;lia]end.
all:idtac "D".
all:walk.
all:first[solve[far_cost]|match goal with|- exists L0:word 64,(_,panSem.Val(Word ?r))::_=_/\_=>exists r;split;[reflexivity|split;[assumption|]]end;match goal with Ek:w2n ?k+_=_+_,P:inside ?d(w2n ?k*_) |- inside ?d(w2n ?r*_) /\_=>assert(Er:w2n k=w2n r)by lia;rewrite<-Er;split;[exact P|eapply turn_done;[eassumption|lia|unfold after;lia|lia]]end].
+walk;first[far_cost|reflexivity].
Qed.
End QcJg.
Module QnR.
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
Import QaP QeQ Qay QbM Qao QT QN Qds Qg3 QrN Qrl QjE Qbn Qsq.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
  Lemma add_one(c:word 64):w2n c+1<wrap ->w2n(c+n2w 1)%w=w2n c+1.
Proof. intro H;rewrite sum_value;change(w2n(n2w 1:word 64))with 1;[reflexivity|exact H]. Qed.
Lemma lower_test(a b:word 64):(if word_cmp asm.Lower a b then n2w 1 else n2w 0:word 64)<>n2w 0 ->w2n a<w2n b.
Proof. intro H;apply Ytt in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_lt;exact H. Qed.
Lemma fixed_spec F f ps body sh k n:FLOOKUP Yi f=Some(ps,(body,sh)) ->Yuq f=Some k ->k<=n ->spec_ok F f(Ye4 n).
Proof.
intros D Q L;eapply Yt8;[exact D|].
intros s r t j M E Nt W;exact(N.le_trans _ _ _(Yaub _ _ _ _ _ D Q s r t j M E Nt W)L).
Qed.
Ltac arena:=eapply fixed_spec;[found|found|vm_compute;discriminate].
Lemma YhxJ F:spec_ok F(strlit "bswap64") (Ye4 200).
Proof. arena. Qed.
Lemma YhxK F:spec_ok F(strlit "u256_limb") (Ye4 100).
Proof. arena. Qed.
Lemma YKj F:spec_ok F(strlit "alloc") (Ye4 100).
Proof. arena. Qed.
Lemma YhxL F:spec_ok F(strlit "heap_mark") (Ye4 100).
Proof. arena. Qed.
Lemma YhxM F:spec_ok F(strlit "heap_release") (Ye4 100).
Proof. arena. Qed.
Definition YST(vs:list(panSem.v 64)):N:=match vs with[_;panSem.Val(Word n)]=>1000+200*w2n n|_=>1000 end.
Theorem YhxN F:spec_ok F(strlit "u256_from_be") (priced YST(fun _ _=>True)).
Proof.
eapply(body_ok F[(strlit "bswap64",_)]40 _ _ _(Yh guestFn_u256_from_be));[tables;exact(YhxJ F)|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;cbn[YST]in Hx,Hr.
unfold guestFn_u256_from_be;walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
all:apply(Ye2(fun l _ a=>exists c x3 x2 x1 x0:word 64,l=[(strlit "i",ValWord c);(strlit "l3",ValWord x3);(strlit "l2",ValWord x2);(strlit "l1",ValWord x1);(strlit "l0",ValWord x0);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=w2n n/\a<=100+200*w2n c)); [eexists _,_,_,_,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold after;lia]|].
all:intros l w2 a(c&x3&x2&x1&x0& -> &Le&Co);reduce;split;[apply Hx;unfold after;lia|split;intro G].
all:try(apply lower_test in G;assert(E:=add_one c ltac:(pose proof(Yi8 n);lia))).
all:walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;unfold after;lia].
Qed.
Lemma YhxO F:@Yb1 F YA(Yh guestFn_u256_byte_length)500.
Proof.
intros s r t j M E Nt W;refine(N.le_trans _ _ _(Yaub(strlit "u256_byte_length")_ _ _ 458 _ _ s r t j M E Nt W)_);[found|found|discriminate].
Qed.
Theorem YhxP F:spec_ok F(strlit "u256_byte_length") (priced(fun _=>500) (fun _=>YFX 0 32)).
Proof.
eapply(Yhwv F _ _(Yh guestFn_u256_byte_length));[found|apply YhxO|].
eapply(Yhwu F _ _(Yh guestFn_u256_byte_length));[found|reflexivity|].
intros s t vs v M _ A Sh E;destruct(YbEc s t v(proj1 M)E)as(c& -> &L);unfold YFX,panSem.ValWord;lia.
Qed.
  Definition YhxQ:N:=10000.
Theorem YhxR F:spec_ok F(strlit "u256_to_be_min") (priced(fun _=>YhxQ) (fun _=>YFX 0 32)).
Proof.
eapply(body_ok F[(strlit "u256_byte_length",_);(strlit "u256_limb",_)]20 _ _ _(Yh guestFn_u256_to_be_min));[tables;[exact(YhxP F)|exact(YhxK F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr];unfold YhxQ in Hx,Hr.
destruct vs as[|a[|o[|? ?]]];try discriminate Sh.
assert(So:shape_of o=One)by(injection Sh;intros;congruence);destruct o as[[o]|?|? ?];try discriminate So;clear Sh So.
unfold guestFn_u256_to_be_min;walk;try solve[apply Hx;unfold after;lia].
match goal with H:YFX 0 32(panSem.Val(Word ?len)) |- goes _ _ _ _ ?w _ _ _ _ _=>unfold YFX in H;apply(Ye2(fun l _ a0=>exists c:word 64,l=[(strlit "i",ValWord c);(strlit "len",ValWord len);(strlit "a",a);(strlit "out",ValWord o)] /\w2n c<=w2n len/\a0<=600+250*w2n c))end.
- eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold after;lia].
- intros l w2 a0(c& -> &Le&Co);reduce;split;[apply Hx;unfold after;lia|split;intro G].
+apply lower_test in G;assert(E:=add_one c ltac:(unfold wrap;lia)).
walk;try solve[apply Hx;unfold after;lia].
all:eexists;split;[reflexivity|rewrite E;unfold after;lia].
+walk;first[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|unfold YFX,panSem.ValWord;assumption]].
Qed.
Definition YhxS:N:=13000.
Theorem YhxT F:spec_ok F(strlit "rlp_put_u256") (priced(fun _=>YhxS) (fun vs v=>written 1 41(YBH vs)v)).
Proof.
eapply(body_ok F[(strlit "heap_mark",_);(strlit "alloc",_);(strlit "u256_to_be_min",_);(strlit "rlp_encode_bytes",_);(strlit "heap_release",_)]20 _ _ _(Yh guestFn_rlp_put_u256)); [tables;[exact(YhxL F)|exact(YKj F)|exact(YhxR F)|exact(Yhx8 F)|exact(YhxM F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr];unfold YhxS in Hx,Hr.
destruct vs as[|[[d]|?|? ?] [|a[|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_put_u256;walk.
all:repeat match goal with H:YFX 0 32 _|- _=>unfold YFX in H end;repeat match goal with H:YOm _ _|- _=>unfold YOm in H;destruct H as(? & ? & ? & ? & ?)end.
all:first[apply Hx|apply Hr];unfold YhxQ,Ys2,after in*;try lia.
unfold written,YFX,YBH,panSem.ValWord;split;[assumption|lia].
Qed.
End QnR.
Module QcJh.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QnR.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
  Lemma YhxU(d k e:word 64):inside d(w2n k*w2n e) ->inside(d+k*e)%w(w2n e) ->inside d((w2n k+1)*w2n e).
Proof.
intros P In;destruct(N.eq_dec(w2n e)0)as[Z|Z];[left;rewrite Z;lia|].
destruct P as[Zk|[Lo Hi]].
- assert(Z0:w2n k=0)by nia;assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Z0;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Z0;replace((0+1)*w2n e)with(w2n e)by lia;exact In.
- destruct(N.eq_dec(w2n k)0)as[Zk|Nk].
{ assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In. }
assert(Ek:w2n(k*e)%w=w2n k*w2n e)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with wrap;unfold Yct,wrap in*;lia).
assert(Ed:w2n(d+k*e)%w=w2n d+w2n k*w2n e)by(rewrite sum_value;rewrite Ek;[reflexivity|unfold Yct,wrap in*;lia]).
destruct In as[Q|[_ In]];[contradiction|];rewrite Ed in In;right;split;[exact Lo|lia].
Qed.
Lemma YhxV c:ordinaryDomain c ->inside c 8.
Proof. intro H;right;exact(YhwE c H). Qed.
Lemma YhxW(d c:word 64):inside d(w2n c*w2n(n2w 8:word 64)) ->w2n c<=rows_cap.
Proof. intro P;apply Y3t in P;change(w2n(n2w 8:word 64))with 8 in P;unfold YgD,rows_cap in*;lia. Qed.
Definition key_rows(v:panSem.v 64):Prop:=match v with panSem.RStruct[panSem.Val(Word _);panSem.Val(Word n)]=>few n|_=>False end.
Definition YMd:N:=4000000000000.
Theorem YhxX F:spec_ok F(strlit "htab_keys") (priced(fun _=>YMd) (fun _=>key_rows)).
Proof.
eapply(body_ok F[(strlit "alloc",_);(strlit "memcpy",_)]20 _ _ _(Yh guestFn_htab_keys));[tables;[exact(YKj F)|exact(Y78 F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_htab_keys;walk;try solve[apply Hx;unfold YMd;numbers;lia].
match goal with|- goes _ _(While _ _) (_::(_,panSem.Val(Word ?ord))::(_,panSem.Val(Word ?ks))::(_,panSem.Val(Word ?out))::(_,panSem.Val(Word ?n))::(_,panSem.Val(Word ?st))::_) ?w1 _ _ _ _ _=>apply(Ye2(fun l _ a=>exists c:word 64,l=[(strlit "i",ValWord c);(strlit "order",ValWord ord);(strlit "keys",ValWord ks);(strlit "out",ValWord out);(strlit "n",ValWord n);(strlit "stride",ValWord st);(strlit "t",ValWord t)] /\ (inside ord(w2n c*w2n(n2w 8:word 64)) /\inside out(w2n c*w2n st)) /\a<=200+(Yi0(w2n st)+60)*w2n c)); [eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[split;left;reflexivity|unfold after;lia]]|generalize ord ks out n st;clear w H H0 H1 H2 H3;clear dependent w1;intros od kb ou m sd]end.
intros l w2 a(c& -> & (Io&Iu) &Co).
assert(Rc:=YhxW od c Io).
assert(Cu:(Yi0(w2n sd)+60)*w2n c<=360*w2n c+20*YgD).
{ apply Y3t in Iu;unfold Yi0;assert(N.min(w2n sd)YgD*w2n c<=w2n c*w2n sd)by nia;nia. }
assert(Cs:Yi0(w2n sd)<=300+20*YgD)by(unfold Yi0;lia).
unfold rows_cap,YMd,YgD in*.
reduce;split;[apply Hx;unfold after;lia|split;intro G].
- walk;try solve[apply Hx;unfold after;lia].
match goal with A:ordinaryDomain _,B:copied _ _|- _=>assert(Io':=YhxU od c(n2w 8)Io(YhxV _ A));assert(Iu':=YhxU ou c sd Iu B)end.
assert(E:=add_one c ltac:(unfold wrap;lia)).
exists(c+n2w 1)%w;split;[reflexivity|rewrite E;split;[split;assumption|]].
rewrite N.mul_add_distr_l,N.mul_1_r;unfold after;lia.
- apply signed_false in G;[|unfold half;lia].
walk;first[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|unfold key_rows,few,rows_cap,half in*;lia]].
Qed.
End QcJh.
Module QcJi.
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
Import QaP QeQ Qay Qao QT QN Qds Qg3 QaFE Qlw Qn0 QaFH QrN Qrl QjE Qa8 Qbn Qxh QcJe Qxl QJ QU QaFK QaFL Qa6C QaF3 QbM QbT QQ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
  Definition YMM(r:N):N:=QaF3.row_cost Qa6C.Yum r 65.
Section Widths.
Context {F:Type}.
Lemma table_ok:@specs_ok F YhxF.
Proof.
tables;[|exact(Y78 F)].
refine(Yt8 F(strlit "bal_sort_gt")_ _ _ _ _(YhxB(F:=F)));vm_compute;reflexivity.
Qed.
Lemma YhxY(s:state 64 F)l x(w:word 64):env_is s l ->assoc x l=Some(ValWord w) ->(exists v,FLOOKUP(locals s)x=Some v) ->Ya s x w.
Proof. intros E A(v&U);unfold Ya;rewrite U;f_equal;exact(E _ _ _ A U). Qed.
Lemma YhxZ(s:state 64 F)b:eval s(fst Qa6C.Yum)=Some b ->(exists v,FLOOKUP(locals s) (strlit "width")=Some v) /\(exists v,FLOOKUP(locals s) (strlit "n")=Some v).
Proof.
change(fst Qa6C.Yum)with(Cmp asm.Less(Var Local(strlit "width")) (Var Local(strlit "n")):exp 64);cbn[eval].
destruct(FLOOKUP(locals s) (strlit "width"));[|discriminate];destruct(FLOOKUP(locals s) (strlit "n"));[|destruct v as[[]|?|? ?];discriminate].
intros _;split;eexists;reflexivity.
Qed.
Theorem Yhxa(s:state 64 F)n x src dst e kind:mapped s ->env_is s(pass_env n(QaFK.YYe x)src dst e kind) ->w2n n<half ->x<=64 ->QbT.Ybq s(Qa6C.YBt Qa6C.Yum) (YMM(YUD(YhxE e) (w2n n))).
Proof.
intros M En Small Ex r t k E Nt K.
set(R:=YUD(YhxE e) (w2n n)).
set(inv:=fun(st:state 64 F)d=>mapped st/\exists y a b,y<=64/\env_is st(pass_env n(QaFK.YYe y)a b e kind) /\d=65-y).
eapply N.le_trans with(m:=QaF3.row_cost Qa6C.Yum R(65-x));[|unfold YMM,QaF3.row_cost;nia].
eapply(Yos YA(fst Qa6C.Yum) (snd Qa6C.Yum)inv R); [|split;[exact M|exists x,src,dst;auto]|exact E|exact Nt|exact K].
intros st d bit res u(Map&y&a&b&Bound&Env& ->)G Nz Fuel Run Good.
destruct(YhxZ _ _ G)as[Dw Dn].
assert(Hw:=YhxY st _(strlit "width")_ Env eq_refl Dw);assert(Hn:=YhxY st _(strlit "n")_ Env eq_refl Dn).
destruct(N.eq_dec y 64)as[->|Ne].
{ change(QaFK.YYe 64)with(n2w 0:word 64)in Hw.
exfalso;apply Good;exact(QaFK.Ybt9(dec_clock st)u n bit res Hw Hn G Nz Run). }
destruct(Yaz YA(snd Qa6C.Yum) (dec_clock st))as(h&Hh).
assert(Map':mapped(dec_clock st))by exact Map.
assert(W0:=YB4 F(dec_clock st)).
pose proof(YhxI n(YYe y)a b e kind {|wm:=memory(dec_clock st);wg:=FLOOKUP(globals(dec_clock st))|} Small(Ybt4 y ltac:(lia)))as Step;cbv zeta in Step.
pose proof(goes_sound _ _ table_ok _ _ _ _ _ _ _ _ _ Map' Env W0 Step res u h Run Good Hh)as Out;rewrite N.add_0_l in Out.
split.
- intros h' Hh';rewrite Hh in Hh';injection Hh' as<-;destruct res as[[]|];cbn[outcome]in Out;try exact Out;try contradiction.
+destruct Out as(l' &w' &_&_&Q);exact Q.
+destruct Out as(w' &_&Q);exact Q.
+destruct Out as(l' &w' &_&_&Q&_);exact Q.
- destruct res as[[]|];cbn[outcome]in Out;try contradiction;try lia.
destruct Out as(l' &w' &E' &_&_&a' &b' & ->).
exists(65-N.succ y);split;[lia|split;[exact(YI _ _ _ _ Run Map')|]].
exists(N.succ y),a',b';split;[lia|split;[rewrite<-QaFK.Ybt5;exact E'|reflexivity]].
Qed.
End Widths.
Definition YbTR:N:=Yi0 YgD.
Definition Yhxb:N:=YMM(YUD YbTR half).
Lemma Yhxc v:YhxE v<=YbTR.
Proof. destruct v as[[c]|?|? ?];cbn[YhxE];unfold YbTR,Yi0,YgD;lia. Qed.
Lemma Yhxd a b:a<=b ->YMM a<=YMM b.
Proof. unfold YMM,QaF3.row_cost;lia. Qed.
Lemma Yhxe a b n m:a<=b ->n<=m ->YUD a n<=YUD b m.
Proof. intros A B;unfold YUD,YuB,step_price;assert((a+YXa+100+200)*n<=(b+YXa+100+200)*m)by(apply N.mul_le_mono;lia);lia. Qed.
Section Whole.
Context {F:Type}.
Lemma Yhxf(s:state 64 F):mapped s ->Ya s(strlit "width") (n2w 1) ->QbT.Ybq s(Qa6C.YBt Qa6C.Yum)Yhxb.
Proof.
intros M Wd.
destruct(FLOOKUP(locals s) (strlit "n"))as[v|]eqn:Nn;[destruct v as[a|?|? ?];[destruct a as[n]| |]|].
2-4:assert(G:eval s(fst Yum)=None)by(change(fst Yum)with(Cmp asm.Less(Var Local(strlit "width"))(Var Local(strlit "n")):exp 64);cbn[eval];rewrite Wd,Nn;reflexivity).
2-4:intros r t k E Nt W;unfold YBt in W;rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W;rewrite G in W;change(Some(YA(YBt Yum)+0)=Some k)in W;injection W as<-;unfold Yhxb,YMM,row_cost;lia.
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- destruct(Yhso F s[strlit "src";strlit "dst";strlit "esz";strlit "kind"])as(vs&L&En);destruct vs as[|a[|b[|e[|kd[|? ?]]]]];try discriminate L.
assert(En':env_is s(pass_env n(YYe 0)a b e kd)).
{ intros x v u A U;unfold pass_env in A;cbn[assoc]in A.
destruct(Yc8 x(strlit "width"))as[->|];[injection A as<-;unfold Ya in Wd;rewrite Wd in U;injection U as<-;reflexivity|].
destruct(Yc8 x(strlit "n"))as[->|];[injection A as<-;rewrite Nn in U;injection U as<-;reflexivity|exact(En x v u A U)]. }
intros r t k E Nt W;eapply N.le_trans;[exact(Yhxa s n 0 a b e kd M En' Small ltac:(discriminate)r t k E Nt W)|].
apply Yhxd,Yhxe;[apply Yhxc|lia].
- intros r t k E NT W;unfold YBt in W;rewrite YaO in W;cbn[work_layer]in W.
unfold Yam in W;rewrite(Ybt8 s n _ Wd Nn),(YbtC n Large)in W.
change(Some(YA(YBt Yum)+0)=Some k)in W;injection W as<-;unfold Yhxb,YMM,row_cost;lia.
Qed.
Lemma Yhxg:@YbtF F(Dec(strlit "width")One(Const(n2w 1))Ybse) (2+(1+(Yhxb+3825909825659))).
Proof.
intros s r t k M E Nt W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V z o h;injection V as<-;set(st:=set_var(strlit "width")(ValWord(n2w 1))s).
apply(Yr1 st(YBt Yum)Ybsd Yhxb 3825909825659).
- apply Yhxf;[exact M|unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros u Run out fin cost;refine(leaf_budget Ybsd u Ybsd 3825909825659 _ u out fin cost(reached_root _ _)_).
+vm_compute;reflexivity.
+exact(YI _ st _ _ Run M).
Qed.
Definition Yhxh:=normal_quote_using(fun(_:exp 64) (_:prog 64)=>Some(Yhxb-YA(YBt Yum)))Yuq Ybsc.
Definition Yhxi:=Ybsh Yhxh.
Theorem Yhxj:@Yb1 F YA(Yh guestFn_sort_elems)Yhxi.
Proof.
change(@YbtF F Ybsc Yhxi);eapply YbtM.
- unfold Ybsc,Yh;cbn[guestFn_sort_elems panLang.body].
eapply YbtJ;[exact Ybsi|].
eapply YbtI;[exact(ltac:(vm_compute;reflexivity):Yuq(strlit "heap_mark")=Some 2)|].
eapply YbtI;[exact(ltac:(vm_compute;reflexivity):Yuq(strlit "alloc")=Some 84)|].
do 2 eapply YbtH;exact Yhxg.
- vm_compute;reflexivity.
Qed.
End Whole.
End QcJi.
Module QcJj.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QT QN Qds Qg3 QaFH QrN Qrl QjE QcJe QJ QU QbM QcJi QnR QcJh.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Import Qad.
Definition Yhxk(vs:list(panSem.v 64))(v:panSem.v 64):Prop:=match vs,v with[panSem.Val(Word n)],panSem.Val(Word p)=>w2n(Yac p n)<=w2n Yy|_,_=>False end.
Lemma Yhxl F:spec_ok F(strlit "alloc") (priced(fun _=>100)Yhxk).
Proof.
intros ps body sh D s w vs kx kr M W L Sh[Hx Hr]r t k E Nt K.
assert(Le:k<=100).
{ pose proof(YKj F ps body sh D s w vs(fun k=>k<=100) (fun _ _ k=>k<=100)M W L Sh(conj(fun k H=>H) (fun _ _ k H _=>H))r t k E Nt K)as Out.
destruct r as[[]|];try exact Out;destruct Out as(? &_&H);exact H. }
destruct r as[[]|];try exact(Hx k Le).
pose proof D as D2;vm_compute in D2;injection D2 as Eps Eb _;subst ps;change(Yh guestFn_alloc=body)in Eb;subst body.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:Ya s(strlit "n")n).
{ unfold Ya;rewrite L,FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(Yd8 s t n _(proj1 M)N0 E)as(p&_&_&Bound& -> &_).
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YB4|apply Hr;[exact Le|exact Bound]].
Qed.
Lemma Yhxm(p n e:word 64):w2n(Yac p(n*e)%w)<=w2n Yy ->inside p(w2n n*w2n e) ->w2n n*w2n e<=251658240.
Proof.
intros Bound[Z|(L&U)];[lia|].
unfold YNL,Yct in*.
change(w2n Yy)with 2952790016 in Bound;unfold Yac in Bound;rewrite w2n_align in Bound.
assert(E:w2n(n*e)%w=w2n n*w2n e).
{ rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
unfold word_add in Bound;rewrite !w2n_n2w,E in Bound;change(w2n(n2w 7:word 64))with 7 in Bound;change(dimword 64)with 18446744073709551616 in Bound.
rewrite !N.mod_small in Bound by lia;change(2^3)with 8 in Bound;pose proof(N.div_mod(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));lia.
Qed.
End QcJj.
Module QcJk.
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
Import QaP QeQ Qay Qao QT QN Qds Qg3 QaFH QrN Qrl QjE Qbn QcJe QJ QaFK Qa6C QaF3 QbM QbT QQ QcJi QcJf QnR QcJh.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Import Qad QcJj.
Definition short_price(r:N):N:=6000000000000.
Section Far.
Context {F:Type}.
Theorem widths_far(s:state 64 F)n x(src dst e:word 64)kind:mapped s ->env_is s(pass_env n(YYe x) (ValWord src) (ValWord dst) (ValWord e)kind) ->w2n n<half ->x=0 ->w2n(Yac dst(n*e)%w)<=w2n Yy ->15<w2n e ->QbT.Ybq s(Qa6C.YBt Qa6C.Yum) (short_price far_price).
Proof.
intros M En Small Ex Alloc Pos r t k E Nt K;subst x.
destruct(N.le_gt_cases(w2n n*w2n e)251658240)as[Fits|Large].
{ pose proof(Yhxa(F:=F)s n 0(ValWord src) (ValWord dst) (ValWord e)kind M En Small ltac:(discriminate)r t k E Nt K)as B.
change(YhxE(ValWord e))with(Yi0(w2n e))in B.
refine(N.le_trans _ _ _ B _).
unfold YMM,QaF3.row_cost,YUD,YuB,step_price,YXa,Yi0,short_price.
change(YA(Qa6C.YBt Qa6C.Yum))with 4.
pose proof(N.le_min_l(w2n e)YgD);nia. }
set(R:=far_price).
set(inv:=fun(st:state 64 F) (d:N)=>st=s/\d=1).
eapply N.le_trans with(m:=QaF3.row_cost Qa6C.Yum R 1);[|vm_compute;discriminate].
eapply(Yos YA(fst Qa6C.Yum) (snd Qa6C.Yum)inv R); [|split;reflexivity|exact E|exact Nt|exact K].
intros st d bit res u(-> & ->)G Nz Fuel Run Good.
destruct(Yaz YA(snd Qa6C.Yum) (dec_clock s))as(h&Hh).
assert(Map':mapped(dec_clock s))by exact M.
assert(W0:=YB4 F(dec_clock s)).
pose proof(far_goes n(YYe 0) (ValWord src)dst e kind {|wm:=memory(dec_clock s);wg:=FLOOKUP(globals(dec_clock s))|} Small(Ybt4 0 ltac:(lia))Pos)as Step;cbv zeta in Step.
pose proof(goes_sound _ _ table_ok _ _ _ _ _ _ _ _ _ Map' En W0 Step res u h Run Good Hh)as Out;rewrite N.add_0_l in Out.
split.
- intros h' Hh';rewrite Hh in Hh';injection Hh' as<-;destruct res as[[]|];cbn[outcome]in Out;try exact Out;try contradiction.
+destruct Out as(l' &w' &_&_&Q);exact Q.
+destruct Out as(w' &_&Q);exact Q.
+destruct Out as(l' &w' &_&_&Q&_);exact Q.
- destruct res as[[]|];cbn[outcome]in Out;try contradiction;try lia.
destruct Out as(l' &w' &E' &_&_&Size& ->).
pose proof(Yhxm _ _ _ Alloc Size);lia.
Qed.
End Far.
Lemma far_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->15<w2n e ->w2n(Yac dst(n*e)%w)<=w2n Yy ->loop_price(fst Qa6C.Yum) (snd Qa6C.Yum) [(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w(short_price far_price).
Proof.
intros Small Pos Alloc G s M En _.
assert(En':env_is s(pass_env n(YYe 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold pass_env;cbn[assoc].
destruct(Yc8 x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(Yc8 x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(Yc8 x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(Yc8 x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(Yc8 x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(Yc8 x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
exact(widths_far(F:=G)s n 0 src dst e kind M En' Small eq_refl Alloc Pos).
Qed.
Definition far_sort:N:=short_price far_price+Yi0 YgD+1000.
Definition sort_need(vs:list(panSem.v 64)):Prop:=match vs with[_;_;panSem.Val(Word e);_;_]=>15<w2n e|_=>True end.
Definition sort_table_full:specs:=[(strlit "heap_mark",Ye4 100);(strlit "alloc",priced(fun _=>100)Yhxk);(strlit "heap_release",Ye4 100);(strlit "bal_sort_gt",Ye4 YXa); (strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yi0(w2n n)|_=>0 end)copied)].
Lemma sort_table_full_ok F:@specs_ok F sort_table_full.
Proof.
unfold sort_table_full;tables;[exact(YhxL F)|exact(Yhxl F)|exact(YhxM F)| |exact(Y78 F)].
refine(Yt8 F(strlit "bal_sort_gt")_ _ _ _ _(YhxB(F:=F)));vm_compute;reflexivity.
Qed.
Definition loop_env(width dst src aux mark:panSem.v 64) (p n e:word 64) (kind tmp:panSem.v 64):env:= [(strlit "width",width);(strlit "dst",dst);(strlit "src",src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)].
Ltac free_loop:=match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Ye2(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base)); [eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i&j&k& ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs/\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yh guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
assert(Fs:exists C,C=short_price far_price)by(eexists;reflexivity);destruct Fs as(C&EC).
assert(Hc:forall c,Yi0 c<=Yi0 YgD)by(intro c;unfold Yi0;lia).
unfold far_sort in Hx,Hr;rewrite<-EC in Hx,Hr.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- apply(YhwI C(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+rewrite EC;apply far_loop_price;cbn[Yhxk]in*;assumption.
+intros h Hk;apply Hx;unfold after in*;lia.
+eexists _,_,_;reflexivity.
+intros l w2 b(x&y&z& ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
*walk.
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Ye2(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L& ->);reduce;split;[exact I|split;intro]]end.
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
*walk;repeat match goal with H:_<=Yi0 ?c|- _=>lazymatch c with YgD=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
- apply(Ye2(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp/\a<=800)).
+split;[reflexivity|unfold after;lia].
+intros l w2 a(-> &Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
*exfalso;apply Ytt in G;rewrite YhxA in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
*walk;repeat match goal with H:_<=Yi0 ?c|- _=>lazymatch c with YgD=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
Qed.
Definition skeys_price:N:=YMd+far_sort+100.
Theorem sorted_keys_spec F:spec_ok F(strlit "sorted_keys32") (priced(fun _=>skeys_price) (fun _=>key_rows)).
Proof.
eapply(body_ok F[(strlit "htab_keys",_);(strlit "sort_elems",_)]20 _ _ _(Yh guestFn_sorted_keys32));[tables;[exact(YhxX F)|exact(sort_spec F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|tmp[|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_sorted_keys32;walk;try solve[apply Hx;unfold skeys_price,after;lia].
- exact(eq_refl:(15?=32)=Lt).
- apply Hr;[unfold skeys_price,after;lia|assumption].
Qed.
End QcJk.
Module QcJl.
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
Import QaP QeQ Qay QbM Qao QT QN Qds Qg3 QrN Qqx Qrl QjE Qa8 Qbn QcJe Qe4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
  Definition with_price(l:decname ->option N)f0 q:decname ->option N:=fun f=>if bool_decide(f=f0)then q else l f.
Definition body_of f:=match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Lemma with_price_sound {F} l f0 q:@Ydq F l ->(forall n,q=Some n ->@Yb1 F YA(body_of f0)n) ->@Ydq F(with_price l f0 q).
Proof.
intros E H f ps p sh n D;unfold with_price;destruct(bool_decide _)eqn:B;[|exact(E _ _ _ _ _ D)].
apply bool_decide_spec in B;subst f;intro Q;pose proof(H n Q)as R;unfold body_of in R;rewrite D in R;exact R.
Qed.
Lemma set_body:body_of(strlit "htab_set")=Yh guestFn_htab_set.
Proof. vm_compute;reflexivity. Qed.
Definition set_literal:N:=51638118288547.
Lemma set_literal_sound {F}:@Yb1 F YA(Yh guestFn_htab_set)set_literal.
Proof. assert(E:Yhwr=set_literal)by(vm_compute;reflexivity);rewrite<-E;exact Yhwt. Qed.
Definition table_lookup:=with_price Yhwo(strlit "htab_set") (Some set_literal).
Lemma table_lookup_sound {F}:@Ydq F table_lookup.
Proof. apply with_price_sound;[exact Yhwp|intros n[= <-];rewrite set_body;exact set_literal_sound]. Qed.
Definition ensure_price:N:=56906520540301.
Lemma ensure_checked:Ym4 table_lookup 2(Yh guestFn_bal_ensure_account)=Some ensure_price.
Proof. vm_compute;reflexivity. Qed.
Definition ensure_lookup:=with_price table_lookup(strlit "bal_ensure_account") (Some ensure_price).
Lemma ensure_body:body_of(strlit "bal_ensure_account")=Yh guestFn_bal_ensure_account.
Proof. vm_compute;reflexivity. Qed.
Lemma ensure_lookup_sound {F}:@Ydq F ensure_lookup.
Proof. apply with_price_sound;[exact table_lookup_sound|intros n[= <-];rewrite ensure_body;exact(YaIV _ 2 table_lookup_sound _ _ ensure_checked)]. Qed.
Lemma counted_spec F f ps body sh k n:FLOOKUP Yi f=Some(ps,(body,sh)) ->Ym4 ensure_lookup 2 body=Some k ->k<=n ->spec_ok F f(Ye4 n).
Proof.
intros D Q L;eapply Yt8;[exact D|].
intros s r t j M E Nt W;exact(N.le_trans _ _ _(YaIV _ 2 ensure_lookup_sound _ _ Q s r t j M E Nt W)L).
Qed.
Ltac counted b:=eapply(counted_spec _ _ _(Yh b));[found|found|vm_compute;discriminate].
Definition get_price:N:=2000000000000.
Theorem Yhxn F:spec_ok F(strlit "htab_get") (Ye4 get_price).
Proof. counted guestFn_htab_get. Qed.
Theorem Yhxo F:spec_ok F(strlit "htab_has") (Ye4 get_price).
Proof. counted guestFn_htab_has. Qed.
Theorem add_read_spec F:spec_ok F(strlit "add_storage_read") (Ye4 200000000000000).
Proof. counted guestFn_add_storage_read. Qed.
Theorem add_touched_spec F:spec_ok F(strlit "add_touched_account") (Ye4 100000000000000).
Proof. counted guestFn_add_touched_account. Qed.
End QcJl.
Module QcJm.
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
Import QaP QeQ Qay Qao QT QN Qds Qg3 QaFH QrN Qrl QjE Qbn QcJe QJ QaFK Qa6C QaF3 QbM QbT QQ QcJi QcJg QnR QcJh.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Section Far.
Context {F:Type}.
Theorem widths_far(s:state 64 F)n x(src dst e:word 64)kind:mapped s ->env_is s(pass_env n(YYe x) (ValWord src) (ValWord dst) (ValWord e)kind) ->w2n n<half ->x<=64 ->0<w2n e ->QbT.Ybq s(Qa6C.YBt Qa6C.Yum) (YMM far_price).
Proof.
intros M En Small Ex Pos r t k E Nt K.
set(R:=far_price).
set(inv:=fun(st:state 64 F)d=>mapped st/\exists y(a b:word 64),y<=64/\env_is st(pass_env n(YYe y) (ValWord a) (ValWord b) (ValWord e)kind) /\d=65-y).
eapply N.le_trans with(m:=QaF3.row_cost Qa6C.Yum R(65-x));[|unfold YMM,QaF3.row_cost;nia].
eapply(Yos YA(fst Qa6C.Yum) (snd Qa6C.Yum)inv R); [|split;[exact M|exists x,src,dst;auto]|exact E|exact Nt|exact K].
intros st d bit res u(Map&y&a&b&Bound&Env& ->)G Nz Fuel Run Good.
destruct(YhxZ _ _ G)as[Dw Dn].
assert(Hw:=YhxY st _(strlit "width")_ Env eq_refl Dw);assert(Hn:=YhxY st _(strlit "n")_ Env eq_refl Dn).
destruct(N.eq_dec y 64)as[->|Ne].
{ change(YYe 64)with(n2w 0:word 64)in Hw.
exfalso;apply Good;exact(Ybt9(dec_clock st)u n bit res Hw Hn G Nz Run). }
destruct(Yaz YA(snd Qa6C.Yum) (dec_clock st))as(h&Hh).
assert(Map':mapped(dec_clock st))by exact Map.
assert(W0:=YB4 F(dec_clock st)).
pose proof(far_goes n(YYe y) (ValWord a)b e kind {|wm:=memory(dec_clock st);wg:=FLOOKUP(globals(dec_clock st))|} Small(Ybt4 y ltac:(lia))Pos)as Step;cbv zeta in Step.
pose proof(goes_sound _ _ table_ok _ _ _ _ _ _ _ _ _ Map' Env W0 Step res u h Run Good Hh)as Out;rewrite N.add_0_l in Out.
split.
- intros h' Hh';rewrite Hh in Hh';injection Hh' as<-;destruct res as[[]|];cbn[outcome]in Out;try exact Out;try contradiction.
+destruct Out as(l' &w' &_&_&Q);exact Q.
+destruct Out as(w' &_&Q);exact Q.
+destruct Out as(l' &w' &_&_&Q&_);exact Q.
- destruct res as[[]|];cbn[outcome]in Out;try contradiction;try lia.
destruct Out as(l' &w' &E' &_&_& ->).
exists(65-N.succ y);split;[lia|split;[exact(YI _ _ _ _ Run Map')|]].
exists(N.succ y),b,a;split;[lia|split;[rewrite<-Ybt5;exact E'|reflexivity]].
Qed.
End Far.
Lemma far_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->0<w2n e ->loop_price(fst Qa6C.Yum) (snd Qa6C.Yum) [(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w(YMM far_price).
Proof.
intros Small Pos G s M En _.
assert(En':env_is s(pass_env n(YYe 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold pass_env;cbn[assoc].
destruct(Yc8 x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(Yc8 x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(Yc8 x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(Yc8 x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(Yc8 x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(Yc8 x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
exact(widths_far(F:=G)s n 0 src dst e kind M En' Small ltac:(discriminate)Pos).
Qed.
Definition far_sort:N:=YMM far_price+Yi0 YgD+1000.
Definition sort_need(vs:list(panSem.v 64)):Prop:=match vs with[_;_;panSem.Val(Word e);_;_]=>0<w2n e|_=>True end.
Definition sort_table_full:specs:=[(strlit "heap_mark",Ye4 100);(strlit "alloc",Ye4 100);(strlit "heap_release",Ye4 100);(strlit "bal_sort_gt",Ye4 YXa); (strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yi0(w2n n)|_=>0 end)copied)].
Lemma sort_table_full_ok F:@specs_ok F sort_table_full.
Proof.
unfold sort_table_full;tables;[exact(YhxL F)|exact(YKj F)|exact(YhxM F)| |exact(Y78 F)].
refine(Yt8 F(strlit "bal_sort_gt")_ _ _ _ _(YhxB(F:=F)));vm_compute;reflexivity.
Qed.
Definition loop_env(width dst src aux mark:panSem.v 64) (p n e:word 64) (kind tmp:panSem.v 64):env:= [(strlit "width",width);(strlit "dst",dst);(strlit "src",src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)].
Ltac free_loop:=match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Ye2(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base)); [eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i&j&k& ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs/\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yh guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
assert(Fs:exists C,C=YMM far_price)by(eexists;reflexivity);destruct Fs as(C&EC).
assert(Hc:forall c,Yi0 c<=Yi0 YgD)by(intro c;unfold Yi0;lia).
unfold far_sort in Hx,Hr;rewrite<-EC in Hx,Hr.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- apply(YhwI C(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+rewrite EC;apply far_loop_price;assumption.
+intros h Hk;apply Hx;unfold after in*;lia.
+eexists _,_,_;reflexivity.
+intros l w2 b(x&y&z& ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
*walk.
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Ye2(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L& ->);reduce;split;[exact I|split;intro]]end.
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
*walk;repeat match goal with H:_<=Yi0 ?c|- _=>lazymatch c with YgD=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
- apply(Ye2(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp/\a<=800)).
+split;[reflexivity|unfold after;lia].
+intros l w2 a(-> &Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
*exfalso;apply Ytt in G;rewrite YhxA in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
*walk;repeat match goal with H:_<=Yi0 ?c|- _=>lazymatch c with YgD=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
Qed.
Definition skeys_price:N:=YMd+far_sort+100.
Theorem sorted_keys_spec F:spec_ok F(strlit "sorted_keys32") (priced(fun _=>skeys_price) (fun _=>key_rows)).
Proof.
eapply(body_ok F[(strlit "htab_keys",_);(strlit "sort_elems",_)]20 _ _ _(Yh guestFn_sorted_keys32));[tables;[exact(YhxX F)|exact(sort_spec F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|tmp[|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_sorted_keys32;walk;try solve[apply Hx;unfold skeys_price,after;lia].
- exact(eq_refl:(0?=32)=Lt).
- apply Hr;[unfold skeys_price,after;lia|assumption].
Qed.
End QcJm.
Module QcJn.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
  Definition item_rate:N:=20000.
Definition slot_rate:N:=5000000000000000.
Definition list_rate:N:=slot_rate+100.
Definition account_rate:N:=slot_rate+200.
Definition account_base:N:=8000000000000000000000.
Definition account_cap:N:=account_base+2*account_rate*(Yct+300).
Definition account_out(d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val(Word c)=>w2n d<Yct/\1<=w2n c/\w2n d+w2n c<=Yct+50/\k<=account_base+account_rate*w2n c|_=>False end.
Definition far_sort_cost:N:=4852995536578124.
Lemma far_sort_literal:far_sort=far_sort_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_affine n:Yi0 n<=300+20*n.
Proof. unfold Yi0;lia. Qed.
Lemma string_affine n:Ys2 n<=800+20*n.
Proof. unfold Ys2;lia. Qed.
Lemma string_cap n:Ys2 n<=800+20*31104957928.
Proof. unfold Ys2,YgD;lia. Qed.
Definition encode_table:specs:=[ (strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Ys2(w2n n)|_=>0 end)YOm); (strlit "rlp_encode_word",priced(fun _=>380) (fun vs v=>written 1 9(YBH vs)v)); (strlit "rlp_put_u256",priced(fun _=>YhxS) (fun vs v=>written 1 41(YBH vs)v)); (strlit "rlp_list_header_len",priced(fun _=>128) (fun _=>YFX 1 9)); (strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YBH vs)v)); (strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yi0(w2n n)|_=>0 end)copied); (strlit "heap_mark",Ye4 100);(strlit "heap_release",Ye4 100); (strlit "sorted_keys32",priced(fun _=>skeys_price) (fun _=>key_rows)); (strlit "htab_keys",priced(fun _=>YMd) (fun _=>key_rows)); (strlit "htab_get",Ye4 get_price);(strlit "htab_has",Ye4 get_price); (strlit "u256_from_be",priced YST(fun _ _=>True)); (strlit "sort_elems",fun vs w kx kr=>sort_need vs/\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr)].
Lemma encode_table_ok F:@specs_ok F encode_table.
Proof.
unfold encode_table;tables;[exact(Yhx8 F)|exact(Yhx4 F)|exact(YhxT F)|exact(Yhwz F)|exact(Yhx5 F)|exact(Y78 F) |exact(YhxL F)|exact(YhxM F)|exact(sorted_keys_spec F)|exact(YhxX F)|exact(Yhxn F)|exact(Yhxo F)|exact(YhxN F)|exact(sort_spec F)].
Qed.
  Definition near(x:word 64):Prop:=w2n x<=Yct+100.
Lemma small_add(x:word 64)k:w2n x<=Yct+1000 ->k<=1000 ->w2n(x+n2w k)%w=w2n x+k.
Proof. intros H K;rewrite sum_value;rewrite Y1J;unfold wrap,Yct in*;lia. Qed.
Lemma cursor_add(x y:word 64):w2n x<=Yct+1000 ->w2n y<=Yct+1000 ->w2n(x+y)%w=w2n x+w2n y.
Proof. intros H K;apply sum_value;unfold wrap,Yct in*;lia. Qed.
  Lemma close_list(b c h:word 64):w2n b<Yct ->1<=w2n h<=9 ->w2n b+9<=w2n c ->w2n c<=Yct+1000 ->let l:=(c-(b+n2w 9))%w in inside(b+h)%w(w2n l) ->w2n l=w2n c-w2n b-9/\w2n(b+(h+l))%w=w2n b+w2n h+(w2n c-w2n b-9) /\w2n(b+(h+l))%w<=Yct+9.
Proof.
intros B H L C l In;assert(E9:=small_add b 9 ltac:(unfold Yct in*;lia)ltac:(lia)).
assert(El:w2n l=w2n c-w2n b-9)by(unfold l;rewrite sub_value;rewrite E9;lia).
assert(Eh:w2n(b+h)%w=w2n b+w2n h)by(apply cursor_add;unfold Yct in*;lia).
assert(Es:w2n(h+l)%w=w2n h+w2n l)by(apply cursor_add;unfold Yct in*;lia).
assert(Et:w2n(b+(h+l))%w=w2n b+(w2n h+w2n l))by(rewrite<-Es;apply sum_value;rewrite Es;unfold wrap,Yct in*;lia).
split;[exact El|split;[rewrite Et,El;lia|]].
rewrite Et;destruct In as[Z|[_ Hi]];[rewrite Z;lia|rewrite Eh in Hi;lia].
Qed.
Lemma pair_shape(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b:word 64,v=panSem.RStruct[panSem.Val(Word a);panSem.Val(Word b)].
Proof.
intro H;destruct v as[?|l|? ?];try discriminate H;cbn[shape_of]in H;injection H as H.
destruct l as[|x[|y[|? ?]]];try discriminate H;cbn[List.map MAP]in H;injection H as Hx Hy.
destruct x as[[a]|?|? ?];try discriminate Hx;destruct y as[[b]|?|? ?];try discriminate Hy;exists a,b;reflexivity.
Qed.
Ltac opened:=match goal with|H:shape_of ?v=Comb[One;One] |- _=>is_var v;apply pair_shape in H;destruct H as(? & ? & ->) |H:key_rows ?v,G:shape_of ?v=_|- _=>is_var v;clear G;destruct v as[|?l|];try contradiction|H:key_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(few b)in H end.
Ltac picked:=match goal with|- context[EL 0(?x::?l)]=>change(EL 0(x::l))with x;cbv beta iota| |- context[EL 1(?x::?y::?l)]=>change(EL 1(x::y::l))with y;cbv beta iota end.
Ltac wstep:=first[exact I|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Ltac wwalk:=repeat wstep.
Lemma skeys_literal:skeys_price=4856995536578224.
Proof. unfold skeys_price;rewrite far_sort_literal;reflexivity. Qed.
Ltac plain:=repeat match goal with|H:written _ _ _ ?v|- _=>is_var v;unfold written,YBH in H;destruct H as(? &_) |H:written _ _ _ _|- _=>unfold written,YBH,YFX,panSem.ValWord in H;destruct H as(? & ? & ?) |H:YFX _ _ _|- _=>unfold YFX,panSem.ValWord in H;destruct H as(? & ?) |H:YOm _ _|- _=>unfold YOm in H;destruct H as(? & ? & ? & ? & ?) |H:_<=Ys2 ?x|- _=>pose proof(N.le_trans _ _ _ H(string_cap x));apply(fun G=>N.le_trans _ _ _ G(string_affine x))in H|H:_<=Yi0 ?x|- _=>apply(fun G=>N.le_trans _ _ _ G(copy_affine x))in H end.
Ltac numerals:=rewrite ?skeys_literal in*;unfold after,account_cap,account_base,account_rate,list_rate,slot_rate,item_rate,YhxS,get_price,YMd,far_sort_cost,Yct in*.
Ltac paid Hx:=apply Hx;plain;numerals;lia.
Lemma steps_20:Ys2(w2n(n2w 20:word 64))=1200.
Proof. vm_compute;reflexivity. Qed.
Lemma be_steps_32 x:YST[x;ValWord(n2w 32)]=7400.
Proof. vm_compute;reflexivity. Qed.
  Fixpoint whiles(p:prog 64):list(prog 64):=match p with While _ _=>[p]|Seq a b=>whiles a++whiles b|If _ a b=>whiles a++whiles b|Dec _ _ _ q=>whiles q|DecCall _ _ _ _ q=>whiles q|_=>[]end.
Definition loop_at k p:=nth k(whiles p)panLang.Skip.
Definition inner k p:=match p with While _ q=>loop_at k q|_=>panLang.Skip end.
Definition account_loop k:=loop_at k(Yh guestFn_bal_encode_account).
Ltac show_loop:=cbv beta iota zeta delta[account_loop inner loop_at whiles List.app List.nth guestFn_bal_encode_account Yh panLang.body].
Ltac sums:=repeat match goal with| |- context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)by(sums;unfold Yct in*;lia) | |- context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)by(sums;unfold Yct in*;lia)end.
Ltac payload:=repeat match goal with H:_<=300+20*w2n(?c-(?b+n2w 9))%w|- _=>let E:=fresh "Lp" in assert(E:w2n(c-(b+n2w 9))%w=w2n c-(w2n b+9))by(rewrite sub_value;sums;lia);rewrite E in H;clear E;try match c with(_+_)%w=>let E2:=fresh "Lc" in eassert(E2:w2n c=_)by(sums;reflexivity);rewrite E2 in H;clear E2 end end.
Ltac closing b c h In:=let L1:=fresh "Len" in let L2:=fresh "New" in let L3:=fresh "Top" in destruct(close_list b c h ltac:(assumption)ltac:(lia)ltac:(sums;lia)ltac:(sums;unfold Yct in*;lia)In)as(L1&L2&L3);try match c with(_+_)%w=>let E:=fresh "Sum" in eassert(E:w2n c=_)by(sums;reflexivity);rewrite E in L2 end.
Ltac norm:=repeat match goal with|H:w2n(?x+n2w ?k)%w<_|- _=>rewrite(small_add x k)in H by(sums;unfold Yct in*;lia) |H:w2n(?x+?y)%w<_|- _=>rewrite(cursor_add x y)in H by(sums;unfold Yct in*;lia)end.
Ltac norm_sum:=repeat match goal with H:?A<=Yct+_|- _=>match A with|context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)in H by(sums;unfold Yct in*;lia) |context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)in H by(sums;unfold Yct in*;lia)end end.
Ltac close_one:=norm;norm_sum;match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_|- _=>unfold copied in In;closing b c h In;clear In end;match goal with N:w2n ?x=_+_+_,T:w2n ?x<=Yct+9|- _=>generalize dependent x;intros end;try payload.
End QcJn.
Module QcJo.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl QcJn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
  Definition Yhxp(t o:word 64) (w:world):Prop:=w2n(YgM w(t+n2w 24)%w)<=w2n o \/ordinaryDomain(YgM w(t+n2w 48)+o*n2w 8)%w.
Definition item_result(v:panSem.v 64):Prop:=exists a b c:word 64,v=panSem.RStruct[panSem.Val(Word a);panSem.Val(Word b);panSem.Val(Word c)].
Definition Yhxq:spec:=fun vs w kx kr=>(forall k,k<=100 ->kx k) /\forall v k,k<=100 ->item_result v ->(match vs with[panSem.Val(Word t);panSem.Val(Word o)]=>Yhxp t o w|_=>True end) ->kr v w k.
Theorem item_ok F:spec_ok F(strlit "htab_item")Yhxq.
Proof.
eapply(body_ok F[]20 _ _ _(Yh guestFn_htab_item));[exact specs_nil|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|[[o]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_htab_item;walk;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|eexists _,_,_;reflexivity|].
- left;match goal with H:_<>_|- _=>apply Ytt in H;cbn[word_cmp]in H;rewrite YpD in H end.
destruct(N.ltb_spec(w2n o) (w2n(YgM w(t+n2w 24)%w)));[discriminate|assumption].
- right;assumption.
Qed.
  Definition laid(d:word 64) (k:N):Prop:=k=0 \/YNL<=w2n d/\w2n d+24*(k-1)+8<=Yct.
Lemma Yhxr(d c:word 64):laid d(w2n c) ->w2n c<1000000000000 ->ordinaryDomain(d+c*n2w 24)%w ->laid d(w2n c+1).
Proof.
intros L Small A;apply YhwE in A.
assert(Ec:w2n(c*n2w 24)%w=w2n c*24)by(unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 24:word 64))with 24;apply N.mod_small;change(dimword 64)with wrap;unfold wrap;lia).
right;destruct L as[Z|[Lo Hi]].
- assert(E0:(c*n2w 24)%w=n2w 0)by(apply w2n_11;rewrite Ec,Z;reflexivity).
rewrite E0,(proj1 WORD_ADD_0)in A;rewrite Z;lia.
- assert(Es:w2n(d+c*n2w 24)%w=w2n d+w2n c*24)by(rewrite sum_value;rewrite Ec;[reflexivity|unfold wrap,Yct in*;lia]).
rewrite Es in A;lia.
Qed.
Lemma Yhxs d k:laid d k ->k<=rows_cap.
Proof. unfold laid,YNL,Yct,rows_cap;lia. Qed.
End QcJo.
Module QcJp.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl QcJn QcJo.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
  Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_cap ->kx k) /\forall v w' k,account_out(YBH vs)v k ->kr v w' k.
Definition read_cost:N:=200000000000000.
Definition touch_cost:N:=100000000000000.
Definition list_table:specs:=[ (strlit "htab_item",Yhxq);(strlit "add_storage_read",Ye4 read_cost);(strlit "add_touched_account",Ye4 touch_cost);(strlit "alloc",Ye4 100); (strlit "htab_keys",priced(fun _=>YMd) (fun _=>key_rows)); (strlit "sort_elems",fun vs w kx kr=>sort_need vs/\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr); (strlit "htab_get",Ye4 get_price);(strlit "bal_encode_account",account_spec); (strlit "rlp_list_header_len",priced(fun _=>128) (fun _=>YFX 1 9)); (strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YBH vs)v))].
Definition list_loop k:=loop_at k(Yh guestFn_build_block_access_list_rlp).
Ltac show_list:=cbv beta iota zeta delta[list_loop inner loop_at whiles List.app List.nth guestFn_build_block_access_list_rlp Yh panLang.body].
Ltac titem:=match goal with H:item_result ?v|- _=>is_var v;destruct H as(? & ? & ? & ->)end.
Ltac third:=match goal with|- context[EL 2(?x::?y::?z::?l)]=>change(EL 2(x::y::z::l))with z;cbv beta iota end.
Ltac lwalk:=repeat first[third|match goal with|- Yhxq _ _ _ _=>unfold Yhxq;cbv beta iota| |- account_spec _ _ _ _=>unfold account_spec;cbv beta iota end|progress intros|titem|wstep].
Lemma step_word(c:word 64):w2n c<half ->w2n(c+n2w 1)%w=w2n c+1.
Proof. intro H;apply add_one;unfold half,wrap in*;lia. Qed.
Definition scan_rate:N:=300000000000000.
  Definition Yoj(addrs tmp ar i cap sr:panSem.v 64):env:=[(strlit "addrs",addrs);(strlit "tmp",tmp);(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)].
  Theorem Yhxt n t(ad m:panSem.v 64)total(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h -> (forall k,k<=h+400*(rows_cap+1) ->kx k) -> (forall j total' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "j",ValWord j)::(strlit "scap",ValWord(YgM w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yoj va vt vr vi vc vs)w k) ->goes list_table(Nat.add 20 n) (inner 0(list_loop 2)) ((strlit "j",ValWord(n2w 0))::(strlit "scap",ValWord(YgM w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Yoj va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn[Nat.add].
apply(Ye2(fun l0 w0 a0=>w0=w/\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord(YgM w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yoj va vt vr vi vc vs/\ inside(YgM w(t+n2w 48)%w) (w2n j*w2n(n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0(-> &j&total' & -> &In&Co);unfold list_table,Yoj;reduce.
pose proof(YhxW _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QcJg.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=step_word j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:Yhxp _ _ _|- _=>destruct R as[R|R];[exfalso;lia|apply YhxV in R;pose proof(YhxU _ _ _ In R)as In']end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Lemma Yhxu(d x y:word 64):(d+(x+y))%w=((d+y)+x)%w.
Proof. rewrite(proj1 WORD_ADD_COMM x y)||rewrite(WORD_ADD_COMM x y);rewrite ?WORD_ADD_ASSOC;reflexivity. Qed.
Theorem Yhxv n cp cnt(cl scap sc ad m:panSem.v 64)total j0(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h -> (forall k,k<=h+400*(rows_cap+1) ->kx k) -> (forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yoj va vt vr vi vc vs)w' k) ->w2n j0=0 ->goes list_table(Nat.add 20 n) (inner 1(list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Yoj va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yoj va vt vr vi vc vs/\ laid(cp+n2w 16)%w(w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0(j&total' & -> &In&Co);unfold list_table,Yoj;reduce.
pose proof(Yhxs _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QcJg.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=step_word j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:ordinaryDomain(?c+(_+_))%w|- _=>rewrite Yhxu in R;pose proof(Yhxr _ _ In ltac:(unfold rows_cap in*;lia)R)as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
End QcJp.
Module QcJq.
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
Import QaP QeQ Qay QbM Qao QT QN Qds Qg3 QrN Qrl QnR QjE Qem Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
  Definition Yhxw:N:=13000.
Definition word_cost:N:=380.
Definition Yhxx:N:=622099159360.
Definition header_cost:N:=390.
Lemma Yhxy x k:k<=Ys2 x ->k<=622099159360.
Proof. unfold Ys2,YgD;lia. Qed.
Lemma Yhxz x k:k<=Yi0 x ->k<=622099158860.
Proof. unfold Yi0,YgD;lia. Qed.
Lemma Yhy0(x:word 64)k:0<=w2n x/\w2n x<=32 ->k<=Ys2(w2n x) ->k<=1440.
Proof. unfold Ys2,YgD;lia. Qed.
Ltac closes:=match goal with Hx:forall k,k<=_ ->_ k|- _=>apply Hx end;repeat match goal with W:YFX 0 32(panSem.Val(Word ?x)),H:_<=Ys2(w2n ?x) |- _=>apply(Yhy0 x _ W)in H end;repeat match goal with H:_<=Ys2 _|- _=>apply Yhxy in H|H:_<=Yi0 _|- _=>apply Yhxz in H end;repeat match goal with H:YFX _ _(panSem.Val(Word _)) |- _=>lazy beta iota delta[YFX]in H end;unfold Yhx0,after,YhxQ in*;lia.
Lemma Yhy1 {F} T d p xs n:@Qds.specs_ok F T -> (forall vs w kx,length vs=length xs ->(forall k,k<=n ->kx k) ->goes T d p(ZIP(xs,vs))w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx)) ->@Yb1 F YA p n.
Proof. intros Ts H;apply(Ypa F T d p xs n Ts);intros vs w L;exact(H vs w(fun k=>k<=n)L(fun k K=>K)). Qed.
Lemma Yhy2 F:@Yb1 F YA(Yh guestFn_rlp_put_u256)Yhxw.
Proof.
refine(Yhy1[(strlit "heap_mark",_);(strlit "alloc",_);(strlit "u256_to_be_min",_);(strlit "rlp_encode_bytes",_);(strlit "heap_release",_)]20 _[strlit "dst";strlit "v"]_ _ _);[tables;[exact(YhxL F)|exact(YKj F)|exact(YhxR F)|exact(Yhx8 F)|exact(YhxM F)]|].
intros[|dst[|a[|? ?]]]w kx L Hx;try discriminate L;clear L;unfold Yhxw in Hx.
destruct dst as[[?]|?|? ?];unfold guestFn_rlp_put_u256;walk.
all:try closes.
Qed.
Lemma Yhy3 F:@Yb1 F YA(Yh guestFn_rlp_encode_word)word_cost.
Proof.
refine(Yhy1[(strlit "rlp_be_len",_);(strlit "rlp_put_be",_)]20 _[strlit "dst";strlit "w"]_ _ _);[tables;[exact(Yhwx F)|exact(Yhx1 F)]|].
intros[|dst[|a[|? ?]]]w kx L Hx;try discriminate L;clear L;unfold word_cost in Hx.
destruct dst as[[?]|?|? ?],a as[[?]|?|? ?];unfold guestFn_rlp_encode_word;walk.
all:try closes.
Qed.
Lemma Yhy4 F:@Yb1 F YA(Yh guestFn_rlp_encode_list_header)header_cost.
Proof.
refine(Yhy1[(strlit "rlp_write_header",_)]20 _[strlit "dst";strlit "payload_len"]_ _ _);[tables;exact(Yhx3 F)|].
intros[|dst[|a[|? ?]]]w kx L Hx;try discriminate L;clear L;unfold header_cost in Hx.
destruct dst as[[?]|?|? ?],a as[[?]|?|? ?];unfold guestFn_rlp_encode_list_header;walk.
all:try closes.
Qed.
Lemma Yhy5 F:@Yb1 F YA(Yh guestFn_rlp_encode_bytes)Yhxx.
Proof.
refine(Yhy1[(strlit "rlp_write_header",_);(strlit "memcpy",_)]20 _[strlit "dst";strlit "src";strlit "n"]_ _ _);[tables;[exact(Yhx3 F)|exact(Y78 F)]|].
intros[|dst[|a[|b[|? ?]]]]w kx L Hx;try discriminate L;clear L;unfold Yhxx in Hx.
destruct dst as[[?]|?|? ?],a as[[?]|?|? ?],b as[[?]|?|? ?];unfold guestFn_rlp_encode_bytes;walk.
all:try closes.
Qed.
End QcJq.
Module QcJr.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl QcJn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Local Opaque Ys2 YST.
  Definition items_env(j cs r w1 lp cnt:word 64) (sv l m slot i q slots sc mark p d ad acc tmp:panSem.v 64):env:= [(strlit "j",ValWord j);(strlit "cs",ValWord cs);(strlit "sv",sv);(strlit "r",ValWord r);(strlit "lp",ValWord lp);(strlit "n",ValWord cnt);(strlit "l",l);(strlit "m",m);(strlit "slot",slot);(strlit "i",i);(strlit "q",q); (strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem items_goes n lp cnt sv l m slot i q slots sc mark p d ad acc tmp cs0 r w0 w a(kx:N ->Prop)kb kn kr h:w2n r<=Yct+60 ->w2n cs0=w2n r+9 ->a<=h -> (forall k,k<=h+item_rate*(Yct+200) ->kx k) -> (forall j cs w1 w' k,w2n r+9<=w2n cs<=Yct+100 ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->kn(items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (inner 0(account_loop 0)) (items_env(n2w 0)cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp/\w2n r+9<=w2n cs<=Yct+100/\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold Yct in*;lia|rewrite Hc,N.sub_diag;lia]].
- intros l0 w2 a0(j&cs&w1& -> &Fc&Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold item_rate,Yct in*;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_|- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End QcJr.
Module QcJs.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl QcJn QcJr.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Local Opaque Ys2 YST.
  Definition slots_env(i q w1:word 64) (slots:panSem.v 64) (sc mark p:word 64) (d ad acc tmp:panSem.v 64):env:= [(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",ValWord sc);(strlit "mark",ValWord mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem slots_goes n ks cnt sc mark p d ad acc tmp q0 w0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Yct+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Yct+200) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Yct+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn(slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w' k) ->goes encode_table(Nat.add 80 n) (account_loop 0) (slots_env(n2w 0)q0 w0(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp/\w2n p+9<=w2n q<=Yct+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Yct in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold slots_env,encode_table;rewrite far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,Yct in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+wwalk.
all:rewrite ?be_steps_32 in*.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with|- sort_need _=>exact(eq_refl:(0?=40)=Lt)end).
all:idtac "left".
all:norm.
refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(a0+4860000000000000)_ _ _ _ _).
*sums;unfold Yct in*;lia.
*sums;reflexivity.
*numerals;lia.
*intros k9 Hk;apply Hp;numerals;lia.
*idtac "after items";match goal with|- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=Yct+41)by(sums;unfold Yct in*;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2(try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End QcJs.
Module QcJt.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl QcJn QcJr QcJs.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Local Opaque Ys2 YST.
  Definition tail_env(kept:word 64) (rk sr hl4:panSem.v 64) (i q:word 64) (slots sc mark:panSem.v 64) (w1 p:word 64) (d ad acc tmp:panSem.v 64):env:= [(strlit "kept",ValWord kept);(strlit "rk",rk);(strlit "sr",sr);(strlit "hl4",hl4);(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Definition read_rate:N:=2000000000200.
Theorem reads_goes n ks cnt sr hl4 q slots sc mark w1 p d ad acc tmp w a(kx:N ->Prop)kb kn kr h:few cnt ->a<=h -> (forall k,k<=h+read_rate*(rows_cap+1) ->kx k) -> (forall i kept w' k,w2n kept<=rows_cap ->k<=h+10+read_rate*rows_cap ->kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 1) (tail_env(n2w 0) (panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q slots(ValWord sc)mark w1 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i kept:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp/\w2n kept<=w2n i<=rows_cap/\a0<=h+read_rate*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold rows_cap;split;lia].
- intros l0 w2 a0(i&kept& -> & (Ki&Ic) &Co);unfold tail_env,encode_table;reduce.
split;[apply Hx;unfold after,read_rate,rows_cap in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word ks);panSem.Val(Word cnt)])with(panSem.Val(Word cnt))in G;cbv beta iota in G.
apply signed_true in G;[destruct G as[G1 G2]|unfold rows_cap,half in*;lia].
assert(Ci:w2n i+1<=rows_cap)by(destruct Few;[lia|unfold half in*;lia]).
wwalk.
all:try solve[apply Hx;unfold after,read_rate,get_price,rows_cap in*;lia].
all:assert(Ei:=add_one i ltac:(unfold wrap,rows_cap in*;lia));assert(Ek:=add_one kept ltac:(unfold wrap,rows_cap in*;lia)).
all:eexists _,_;split;[reflexivity|rewrite ?Ei,?Ek;unfold after,read_rate,get_price in*;split;lia].
+apply Hn;[lia|unfold after,read_rate,rows_cap in*;lia].
Qed.
Theorem kept_goes n ks cnt sr hl4 kept slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Yct+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Yct+200) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Yct+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 2) (tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i q w1:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp/\w2n p+9<=w2n q<=Yct+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Yct in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,Yct in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+wwalk.
all:rewrite ?be_steps_32 in*.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:eexists _,_,_;split;[reflexivity|sums;split;[unfold Yct in*;lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem balances_goes n lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Yct+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Yct+200) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Yct+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 3) ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=Yct+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Yct in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,Yct in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "balances".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem nonces_goes n lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Yct+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Yct+200) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Yct+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 4) ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=Yct+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Yct in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,Yct in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "nonces".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem codes_goes n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Yct+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Yct+200) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Yct+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 5) ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=Yct+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Yct in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,Yct in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "codes".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End QcJt.
Module QcJu.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl QcJn QcJr QcJs QcJt.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac runs Hx:=wwalk;try needs;rewrite ?be_steps_32 in*;plain;try payload;try solve[apply Hx;numerals;lia];try close_one;try solve[apply Hx;numerals;lia].
Lemma last_header(d np h st9:word 64):st9=(d+n2w 9)%w ->w2n d<Yct ->1<=w2n h ->w2n h<=9 ->w2n st9+1<=w2n np ->w2n np<=Yct+9 ->inside(d+h)%w(w2n(np-(d+n2w 9))%w) ->w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n st9) /\w2n d+w2n(h+(np-(d+n2w 9)))%w<=Yct+9.
Proof.
intros ->D H1 H9 L T In;assert(E9:=small_add d 9 ltac:(unfold Yct in*;lia)ltac:(lia)).
destruct(close_list d np h D(conj H1 H9)ltac:(lia)ltac:(unfold Yct in*;lia)In)as(El&Et&Top).
cbv zeta in El,Et,Top.
assert(Eh:w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n(d+n2w 9)%w))by(rewrite(cursor_add h(np-(d+n2w 9))%w)by(unfold Yct in*;lia);lia).
split;[exact Eh|rewrite Et in Top;rewrite Eh;lia].
Qed.
Ltac ending_with d np h st9 Ep In D H1 H9 Hr:=let E:=fresh "Eh" in let T:=fresh "Td" in unfold copied in In;destruct(last_header d np h st9 eq_refl D H1 H9 ltac:(lia)ltac:(lia)In)as(E&T);apply Hr;unfold account_out;rewrite E in*.
Ltac ending Hr:=lazymatch goal with D:w2n ?d<Yct,Ep:w2n(?np-(?d+n2w 9))%w=w2n ?np-w2n ?st9,In:copied[panSem.Val(Word(?d+?h)%w);_;_]_,H1:1<=w2n ?h,H9:w2n ?h<=9|- _=>ending_with d np h st9 Ep In D H1 H9 Hr end.
Lemma vc_open T n p e0 w a kx kb kn kr:YhwG p=false ->goes T(Datatypes.S n)p e0 w a kx kb kn kr ->Qds.vc T(goes T n)p e0 w a kx kb kn kr.
Proof. destruct p;cbn[YhwG];intros L H;try discriminate L;exact H. Qed.
Ltac old_costs:=repeat match goal with H:?k<=_|- _=>is_var k;clear H end.
  Ltac stage base p a HP HA:=match goal with st9:=_:word 64|- _=>match goal with N:w2n ?np=_+_+_,T:w2n ?np<=Yct+9|- goes _ _ _ _ _ ?a0 _ _ _ _=>assert(HP:w2n st9+1<=w2n np<=Yct+9)by lia;assert(HA:a0<=base+list_rate*(w2n np-w2n st9))by(numerals;lia);clear N T;old_costs;revert HP HA;generalize a0;generalize np;intros p a HP HA end end.
Ltac seg thm Hx:=match goal with|- goes _ _ _ _ _ ?a0 _ _ _ _=>eapply thm with(h:=a0)end;[lia|sums;reflexivity|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
  Fixpoint after_loops(n:nat) (p:prog 64):prog 64:=match p with|Seq(While _ _)q=>match n with O=>q|S n=>after_loops n q end|Seq _ q=>after_loops n q|Dec _ _ _ q=>after_loops n q|DecCall _ _ _ _ q=>after_loops n q|_=>panLang.Skip end.
Definition codes_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 5(Yh guestFn_bal_encode_account))in exact p).
Definition kept_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 2(Yh guestFn_bal_encode_account))in exact p).
Definition reads_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 1(Yh guestFn_bal_encode_account))in exact p).
Ltac joins_with G:=cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,codes_rest,kept_rest,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;reduce in G;exact G.
Theorem codes_end n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<Yct ->w2n(d+n2w 9)%w+1<=w2n p<=Yct+9 ->w2n p+9<=w2n q<=Yct+50 ->a<=7776600000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) -> (forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 60 n)codes_rest((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PD FqV CkV Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
all:match goal with N:w2n ?np=_+_+_,T:w2n ?np<=Yct+9|- _=>let Ep:=fresh "Ep" in assert(Ep:w2n(np-(d+n2w 9))%w=w2n np-w2n st9)by(apply sub_value;change(w2n st9<=w2n np);lia);rewrite ?Ep in*end.
all:try solve[apply Hx;numerals;lia].
all:ending Hr.
all:try(split;[assumption|split;[lia|split;[lia|numerals;lia]]]).
Qed.
  Theorem kept_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<Yct ->w2n(d+n2w 9)%w+1<=w2n p<=Yct+9 ->w2n p+9<=w2n q<=Yct+50 ->a<=7776310000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) -> (forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 170 n)kept_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA FqS CkS Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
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
Unshelve. all:first[match goal with W:world|- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
End QcJu.
Module QcJv.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl QcJn QcJr QcJs QcJt QcJu.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<Yct ->w2n(d+n2w 9)%w+1<=w2n p<=Yct+9 ->a<=7776300000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w) -> (forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 180 n)reads_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA HAR Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
seg kept_goes Hx.
intros iS qS wS xS kS FqS CkS;cbv beta iota.
epose proof(kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world|- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem account_goes d ad acc tmp w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop): (forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table 200(Yh guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in*.
all:try solve[paid Hx].
set(st9:=(d+n2w 9)%w)in*.
match goal with P:YOm _ _|- goes _ _ _((_,_)::(_,panSem.Val(Word(?p+_)%w))::(_,panSem.RStruct[panSem.Val(Word ?ks);panSem.Val(Word ?cnt)])::(_,panSem.Val(Word ?sc))::(_,panSem.Val(Word ?mark))::(_,panSem.Val(Word ?w0))::_) ?w' ?a _ _ _ _=>assert(Fp:w2n st9<Yct/\w2n st9+1<=w2n p<=Yct+31)by(plain;split;[assumption|rewrite cursor_add by(unfold Yct in*;lia);lia]);assert(Ha:a<=10000000000000000+list_rate*(w2n p-w2n st9))by(plain;numerals;lia);revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0(Dt&Pt)Ha.
refine(slots_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
- lia.
- sums;reflexivity.
- lia.
- intros k9 Hk;apply Hx;numerals;lia.
- intros i q w1 w2 k9 Fq Ck;unfold slots_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 30000000000000000 pA aA PA HA1.
match goal with K:key_rows(panSem.RStruct[panSem.Val(Word ?x);panSem.Val(Word ?y)]) |- _=>assert(Few:few y)by exact K;clear K end.
eapply reads_goes with(h:=aA);[exact Few|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;clear Few;unfold read_rate,rows_cap in*;numerals;lia|].
clear Fq;intros iR kept wR kR Kk CkR.
assert(HAR:kR<=7776300000000000000000+list_rate*(w2n pA-w2n st9))by(clear Few;unfold read_rate,rows_cap in*;lia).
clear CkR Kk Few HA1;unfold tail_env,panSem.ValWord;cbv beta iota;reduce.
epose proof(reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA HAR Hx Hr)as G;cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;revert G;reduce;intro G;exact G.
Unshelve. all:assumption.
Qed.
End QcJv.
Module QcJw.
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
Import QaP QeQ Qay QbM Qao QT QN Qds Qg3 QrN Qrl QjE Qbn QcJe QcJg QcJh QnR QcJm QcJl QcJn QcJo QcJp QcJq QcJv.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
  Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Definition Yv6:N:=6000000000000.
Theorem Yhy6 n x y total vt vr vc vs w a(kx:N ->Prop)kb kn kr h:few y ->a<=h -> (forall k,k<=h+Yv6*(rows_cap+1) ->kx k) -> (forall i total' w' k,k<=h+10+Yv6*rows_cap ->kn((strlit "total",ValWord total')::Yoj(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->goes list_table(Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::Yoj(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::Yoj(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=rows_cap/\a0<=h+Yv6*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold rows_cap;split;lia].
- intros l0 w2 a0(i&total' & -> &Ir&Co);unfold list_table,Yoj;reduce.
split;[apply Hx;unfold after,Yv6,rows_cap in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QcJg.signed_true i _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=rows_cap)by(destruct Few;[lia|unfold half in*;lia]).
assert(Ei:=step_word i ltac:(unfold rows_cap,half in*;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yv6,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply Yhxt with(h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,Yv6,rows_cap,get_price in*;lia|]end.
intros j t2 k9 Ck;unfold Yoj,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yv6,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply Yhxv with(h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,Yv6,rows_cap,get_price in*;lia| |reflexivity]end.
intros j3 t3 w3 k8 Ck3;unfold Yoj,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yv6,rows_cap,get_price in*;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,Yv6,get_price,rows_cap in*;split;lia].
+apply Hn;unfold after,Yv6,rows_cap in*;lia.
Qed.
Definition account_turn:N:=8000000010000000000000.
Definition Yhy7:N:=account_turn*rows_cap+account_rate*(Yct+100)+2*account_cap.
Definition YSO(p buf total:word 64) (addrs vt vr vi vc vs:panSem.v 64):env:=(strlit "p",ValWord p)::(strlit "buf",ValWord buf)::(strlit "total",ValWord total)::Yoj addrs vt vr vi vc vs.
Theorem Yhy8 n x y total buf p0 vt vr vc vs w a(kx:N ->Prop)kb kn kr h:few y ->a<=h -> (forall k,k<=h+Yhy7 ->kx k) -> (forall i p w' k,k<=h+Yhy7 ->kn(YSO p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->goes list_table(Nat.add 60 n) (list_loop 3) (YSO p0 buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i p:word 64,l0=YSO p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=rows_cap/\ (p=p0 \/w2n p0<=w2n p<=Yct+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[unfold rows_cap;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0(i&p& -> &Ir&Pp&Co);unfold list_table,YSO,Yoj;reduce.
assert(Gap:w2n p-w2n p0<=Yct+50)by(destruct Pp as[->|?];lia).
assert(Turn:account_turn*w2n i<=account_turn*rows_cap)by(apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,Yhy7,account_turn,account_cap,account_base,account_rate,slot_rate,Yct in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QcJg.signed_true i _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=rows_cap)by(destruct Few;[lia|unfold half in*;lia]).
assert(Ei:=step_word i ltac:(unfold rows_cap,half in*;lia)).
lwalk.
all:repeat match goal with O:account_out _ ?v _|- _=>unfold account_out,YBH in O;first[is_var v;destruct v as[[?]|?|? ?];try contradiction|destruct O as(? & ? & ? & ?)]end.
all:try solve[apply Hx;unfold after,Yhy7,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,Yct in*;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,Yhy7,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,Yct in*;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by(unfold Yct in*;lia);split;[right;destruct Pp as[->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,Yct in*;destruct Pp as[->|?];lia.
+apply Hn;unfold after,Yhy7,account_turn,account_cap,account_base,account_rate,slot_rate,Yct in*;lia.
Qed.
Definition Yhy9:N:=32000000000000000000000000000000.
Ltac small_sums:=unfold Yhy7,after,far_sort_cost,Yv6,rows_cap,get_price,YMd,Yhy7,account_turn,account_cap,account_base,account_rate,slot_rate,Yct in*;lia.
Definition list_tail:prog 64:=match Yh guestFn_build_block_access_list_rlp with Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(Seq _ t)))))))=>t|_=>panLang.Skip end.
Theorem YhyA ar i cap sr w(kx:N ->Prop):(forall k,k<=Yhy9 ->kx k) ->goes list_table 150 list_tail[(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intro Hx;unfold Yhy9 in Hx;unfold list_table;rewrite far_sort_literal.
cbv beta iota zeta delta[list_tail guestFn_build_block_access_list_rlp Yh panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;small_sums].
all:try needs.
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply Yhy6 with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;small_sums|]end.
intros iA tA wA kA CA;unfold Yoj,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;small_sums].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply Yhy8 with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;small_sums|]end.
intros iB pB wB kB CB;unfold YSO,Yoj,panSem.ValWord;cbv beta iota.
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
Theorem list_table_ok F:@Qds.specs_ok F list_table.
Proof.
unfold list_table;tables.
- exact(item_ok F).
- exact(add_read_spec F).
- exact(add_touched_spec F).
- exact(YKj F).
- exact(YhxX F).
- exact(sort_spec F).
- exact(Yhxn F).
- exact(account_ok F).
- exact(Yhwz F).
- exact(Yhx5 F).
Qed.
Theorem YhyB F:@Yb1 F YA list_tail Yhy9.
Proof.
refine(Yhy1 list_table 150 _[strlit "ar";strlit "i";strlit "cap";strlit "sr"]_(list_table_ok F)_).
intros[|ar[|i[|cap[|sr[|? ?]]]]]w kx L Hx;try discriminate L;exact(YhyA ar i cap sr w kx Hx).
Qed.
End QcJw.
Module QcJx.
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
Import QN QT QU Qaa Qa1 Qbe Qf0 QZ Qdd Qag QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import QG.
Import QN QT QU QZ Qaa QQ Qab Qa1 QgM Qjy QJ QaQ Qau QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qac ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO QG Qat QCf QAW QQ.
Import QcJM QcJI QeS QwW QcJN.
Import QZ7 Qau.
Import QcJP QcJQ QcJR.
Import QcJU Qab.
Import QcJW Q4b Qjy.
Import QcJX.
Import QcJY QcJZ.
Import QcJa QT.
Import QcJb QcJN QcJc QH7 Qag QJ.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation block_field k:=(panLang.Load One(Op asm.Add[Var Global(strlit "bs");panLang.Const(n2w k)])).
Definition YhyC:prog 64:=Dec(strlit "ar")One(block_field 8) (Seq(Assign Local(strlit "cap")(panLang.Load One(Op asm.Add[Var Local(strlit "ar");panLang.Const(n2w 24)]))) (Seq(Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq touched_loop access_tail))).
Definition first_part:prog 64:=Dec(strlit "sr")One(block_field 24) (Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "sr");panLang.Const(n2w 24)])) (Dec(strlit "i")One(panLang.Const(n2w 0))(Seq read_loop YhyC))).
Lemma YhyD:listbody=first_part.
Proof. reflexivity. Qed.
Lemma one_shape {F}(s:state 64 F)e v:eval s(panLang.Load One e)=Some v ->One=shape_of v.
Proof. intros Ev;destruct(YgT s e v Ev)as(w& ->);reflexivity. Qed.
Lemma field_word {F}(s:state 64 F)bs k v:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->eval s(block_field k)=Some v ->v=Val(Yl s bs k).
Proof. intros G Ev;exact(Yhuo s _ _ v(Yhum s(Var Global(strlit "bs"))_ bs G)Ev). Qed.
  Theorem YhyE {F}(X Y:word 64->N->Prop)(start en z:state 64 F)v hp acc rows R out Q parts records zones bs r8 r24:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->Yqa X en hp acc rows R out Q ->YA3 X Y en hp acc rows R Q parts records zones ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->Yl en bs 8=Word(Yo r8) ->Yl en bs 24=Word(Yo r24) ->YaB en hp r8 ->YaB en hp r24 ->Yaw r8=20 ->Yaw r24=52 -> (forall b n,YV r8 b n ->X b n/\Y b n) ->(forall b n,YV r24 b n ->X b n/\Y b n) ->evaluate(listbody,en)=(Some(panSem.Return v),z) ->forall b n a,X b n ->YD b n a ->memory z a=memory en a.
Proof.
intros Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 Run.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite YhyD in At,Run.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(sr&u1&E1&Run1&Z1);clear Run.
pose proof(field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yo r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(one_shape _ _ _ E1)))as At1.
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(cp&u2&E2&Run2&Z2);clear Run1.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(one_shape _ _ _ E2)))as At2.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(iv&u3&E3&Run3&Z3);clear Run2.
assert(Siv:One=shape_of iv)by(cbn[eval]in E3;injection E3 as<-;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 Siv))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")iv _)in*.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YOC X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yo r24))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3 Siv.
destruct(seq_split _ _ s3 u3 _ Run3 ltac:(vm_compute;reflexivity)(or_intror(ex_intro _ v eq_refl)))as(s4&Lp1&Run4);clear Run3.
pose proof(YhwA X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yao _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
destruct(returned_decl _ _ _ _ _ _ _ Run4)as(ar&u5&E5&Run5&Z5);clear Run4.
pose proof(field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yl s4 bs 8=Yl en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YD.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yo r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(one_shape _ _ _ E5)))as At5;clear At4.
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YOC X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yo r8))by(unfold s5,Ya;looks;reflexivity).
clearbody s5;assert(Ok:Some(panSem.Return v)=None \/exists w,Some(panSem.Return v)=Some(panSem.Return w))by(right;exists v;reflexivity).
destruct(seq_split _ _ s5 u5 _ Run5 eq_refl Ok)as(s6&A6&Run6);destruct(seq_split _ _ s6 u5 _ Run6 eq_refl Ok)as(s7&A7&Run7).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))(seq_right_run _ _ _ _ A7))as At7.
destruct(YF2 _ _ _ _ A6)as(c6&_& ->);destruct(YF2 _ _ _ _ A7)as(c7&_& ->).
set(s7:=set_var(strlit "i")c7 _)in*.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YOC X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yo r8))by(unfold s7,Ya;looks;exact L5).
clearbody s7;destruct(seq_split _ _ s7 u5 _ Run7 ltac:(vm_compute;reflexivity)Ok)as(s8&Lp2&Run8).
pose proof(YhwB X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
pose proof Cat8 as(M8&_& (hp' &rows' &Q' &parts' &records' &zones' &_&Rd' &Wc') &Keep8).
destruct(Yhw4 X Y s8 hp' acc rows' R out Q' parts' records' zones' Rd' Wc' M8(n2w 0))as(E' &T).
assert(S0:sem s8 hp' rows' R out Q' records' zones'(n2w 0)[]s8).
{ pose proof(Yhtv X s8 hp' acc rows' R out Q' records' zones' Rd' M8)as E0;pose proof E0 as(_&_&_& (h&H&_) &_);split;[exact E0|exists h;split;[exact H|intros x c[]]]. }
destruct(proj2(T s8 u5 _ S0 Run8)v eq_refl)as((_&_&_&_&Kp) &_).
intros b n a Xbn Ca;rewrite Z1,Z2,Z3,Z5;change(memory u5 a=memory en a).
rewrite<-(Keep8 b n a Xbn Ca);apply Kp.
refine(Yhtw s8 hp' R out records' zones' b n a(YhtL X Y s8 hp' acc rows' R out Q' parts' records' zones' Rd' Wc' b n Xbn)_ Ca).
exact(proj1(proj2(proj2(proj1(proj2(proj1(proj1 Rd')))b n(or_introl Xbn))))).
Qed.
End QcJx.
Module Q0F.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QU QQ QT Qab.
Import Qat QaJ QJ SiteTracker.
Open Scope N_scope.
Import QaT Qgc QKR Qbi.
Open Scope N_scope.
  Definition YTE {F} (s:state 64 F) (tab:word 64)limit:=exists pos,Yan s tab 24 pos/\w2n pos<=limit.
Lemma YhyF {F} (s:state 64 F)hp r:mapped s ->Ybl s hp r ->YTE s(Yo r) (YDs(table_stride r)).
Proof.
intros M(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&_).
pose proof(YauF _ _ _ _ _ _ _ _ _ M Lay)as(_&Count).
exists pos;split;[apply Lay|exact Count].
Qed.
Lemma YhyG {F} (s:state 64 F)key tab limit:YTE s tab limit ->Ya s key tab ->Ye68 s key limit.
Proof. intros(pos&Slot&Le)K;exists tab,pos;exact(conj K(conj Slot Le)). Qed.
Lemma YhyH {F} (s:state 64 F)tab a b:a<=b ->YTE s tab a ->YTE s tab b.
Proof. intros Le(pos&Slot&C);exists pos;split;[exact Slot|lia]. Qed.
  Lemma Yg0u {F} (s:state 64 F)hp base spec r:mapped s ->YaU s base spec r ->Ybl s hp r ->Yan s base(record_offset spec) (Yo r) /\YTE s(Yo r) (YDs(record_stride spec)).
Proof. intros M(Slot&_&St)Rdy;split;[exact Slot|rewrite<-St;exact(YhyF s hp r M Rdy)]. Qed.
End Q0F.
Module Qd6.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qj3 QmN Qa4u.
Open Scope N_scope.
  Definition YhyI(P:_ ->_ ->Prop) :Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->P input out.
Definition YhyJ work:Prop:=YhyI(fun input out=>Yajn input out work).
  Definition Indexed(k:N) :Prop:=exists work,YamA work=k/\ YhyJ work.
    Lemma YhyK input out v w:v<=w ->Yajn input out v ->Yajn input out w.
Proof.
intros le bound ctxt s0 k res t work D I E O W.
exact(N.le_trans _ _ _(bound ctxt s0 k res t work D I E O W)le).
Qed.
      End Qd6.
Module Qfl.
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
Import QG Qgr QfC Qxt Qay Qj3 QN QT QQ QJ Qah Qa3e QrR QbY Qq4 Qd6 Qcl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
    Definition YhyL(P:state 64 HostMemory ->Prop):Prop:=YhyI(fun input out=>forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YXZ res out ->P(set_clock k s0)).
  Definition YjL p n:Prop:=covered_starts(fun _ _ s0 k=>YbZ QG.entry_call(set_clock k s0)p n).
Inductive phase:= |Oversized|Main|Merkle|Attempt|Init|Header|Block|Transactions|PayloadTrie|SystemCall|Withdrawals|Requests|AccessList|AccessCheck|StateRoot.   Definition prices:=phase ->N.
Definition YhyM(a b:phase):bool:=match a,b with|Oversized,Oversized|Main,Main|Merkle,Merkle|Attempt,Attempt|Init,Init|Header,Header|Block,Block|Transactions,Transactions|PayloadTrie,PayloadTrie|SystemCall,SystemCall|Withdrawals,Withdrawals|Requests,Requests|AccessList,AccessList|AccessCheck,AccessCheck|StateRoot,StateRoot=>true|_,_=>false end.
Lemma YhyN a b:YhyM a b=true ->a=b.
Proof. destruct a,b;(reflexivity||discriminate). Qed.
  Definition Y4Y(p:prices) (f:mlstring):N:=if bool_decide(f=Yann)then p Transactions else if bool_decide(f=strlit "build_mpt_indexed")then p PayloadTrie else if bool_decide(f=strlit "process_unchecked_system_transaction")then p SystemCall else if bool_decide(f=strlit "process_withdrawals")then p Withdrawals else if bool_decide(f=strlit "process_general_purpose_requests")then p Requests else if bool_decide(f=strlit "build_block_access_list_rlp")then p AccessList else if bool_decide(f=strlit "validate_block_access_list_gas_limit")then p AccessCheck else p StateRoot.
Definition phase_ok(ph:phase) (n:N):Prop:=match ph with|Oversized=>forall input out,1073741808<Yy6 input ->Yajn input out n|Main=>YhyL(fun start=>forall hash verify,YbZ QG.entry_call start(Yh guestFn_htr_new_payload_request)hash ->YbZ QG.entry_call start(Yh guestFn_verify_stateless_new_payload)verify ->YbZ QG.entry_call start(Yh guestFn_main) (n+hash+verify)) |Merkle=>YhyL(fun start=>YbZ QG.entry_call start(Yh guestFn_htr_new_payload_request)n) |Attempt=>covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall init header block,YbZ QG.entry_call start(Yh guestFn_state_init)init ->YbZ QG.entry_call start(Yh guestFn_payload_header)header ->YbZ QG.entry_call start(Yh guestFn_execute_block)block ->YbZ QG.entry_call start(Yh guestFn_run_attempt) (n+init+header+block)) |Block=>covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall cost,Yanx QG.entry_call start cost ->YbZ QG.entry_call start Yeb(4+cost Yann) ->YbZ QG.entry_call start Yjs(open_value cost(n,Yano))) |Init=>YjL(Yh guestFn_state_init)n|Header=>YjL(Yh guestFn_payload_header)n|Transactions=>YjL Yeb(4+n) |PayloadTrie=>YjL(Yh guestFn_build_mpt_indexed)n|SystemCall=>YjL(Yh guestFn_process_unchecked_system_transaction)n|Withdrawals=>YjL(Yh guestFn_process_withdrawals)n|Requests=>YjL(Yh guestFn_process_general_purpose_requests)n|AccessList=>YjL(Yh guestFn_build_block_access_list_rlp)n|AccessCheck=>YjL(Yh guestFn_validate_block_access_list_gas_limit)n|StateRoot=>YjL(Yh guestFn_compute_state_root)n end.
Definition YMp(p:prices):Prop:=forall ph,phase_ok ph(p ph).
Definition replaced(p:prices) (ph:phase) (n:N):prices:=fun x=>if YhyM ph x then n else p x.
Theorem YEK p ph n:YMp p ->phase_ok ph n ->YMp(replaced p ph n).
Proof. intros H Here x;unfold replaced;destruct(YhyM ph x)eqn:E;[apply YhyN in E;subst x;exact Here|exact(H x)]. Qed.
Definition YhyO(p:prices):N:=p Block+(2*p SystemCall+p Transactions+p Withdrawals+p Requests+p AccessList+p AccessCheck+p StateRoot+3*p PayloadTrie).
Definition YhyP(p:prices):N:=p Attempt+p Init+p Header+YhyO p.
Definition entry_total(p:prices) (attempt:N):N:=1+(p Main+p Merkle+(attempt+119)).
Definition YhyQ(p:prices):N:=N.max(p Oversized) (entry_total p(YhyP p)).
Lemma YhyR p:open_value(Y4Y p) (p Block,Yano)=YhyO p.
Proof.
unfold open_value,Yano;cbn[fst snd map fold_right].
change(Y4Y p(strlit "$transaction_loop"))with(p Transactions).
change(Y4Y p(strlit "build_mpt_indexed"))with(p PayloadTrie).
change(Y4Y p(strlit "process_unchecked_system_transaction"))with(p SystemCall).
change(Y4Y p(strlit "process_withdrawals"))with(p Withdrawals).
change(Y4Y p(strlit "process_general_purpose_requests"))with(p Requests).
change(Y4Y p(strlit "build_block_access_list_rlp"))with(p AccessList).
change(Y4Y p(strlit "validate_block_access_list_gas_limit"))with(p AccessCheck).
change(Y4Y p(strlit "compute_state_root"))with(p StateRoot).
unfold YhyO;lia.
Qed.
Local Ltac named_callee D name fn args ret Bound:=let Fn:=fresh in assert(Fn:FLOOKUP Yi(strlit name)=Some(args,(Yh fn,ret)))by(vm_compute;reflexivity);rewrite Fn in D;injection D as _<- _;exact Bound.
Lemma YhyS(start:state 64 HostMemory)p:let root:=QG.entry_call in YbZ root start(Yh guestFn_build_mpt_indexed) (p PayloadTrie) ->YbZ root start(Yh guestFn_process_unchecked_system_transaction) (p SystemCall) ->YbZ root start(Yh guestFn_process_withdrawals) (p Withdrawals) ->YbZ root start(Yh guestFn_process_general_purpose_requests) (p Requests) ->YbZ root start(Yh guestFn_build_block_access_list_rlp) (p AccessList) ->YbZ root start(Yh guestFn_validate_block_access_list_gas_limit) (p AccessCheck) ->YbZ root start(Yh guestFn_compute_state_root) (p StateRoot) ->Yanx root start(Y4Y p).
Proof.
cbv zeta;intros T S W R A C O f args q sh Member D.
unfold Yanm in Member;cbn[map List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- change(Y4Y p(strlit "process_unchecked_system_transaction"))with(p SystemCall).
named_callee D "process_unchecked_system_transaction" guestFn_process_unchecked_system_transaction[(strlit "target",One);(strlit "data",One);(strlit "data_n",One)]One S.
- change(Y4Y p(strlit "process_withdrawals"))with(p Withdrawals).
named_callee D "process_withdrawals" guestFn_process_withdrawals[(strlit "pl",One)]One W.
- change(Y4Y p(strlit "process_general_purpose_requests"))with(p Requests).
named_callee D "process_general_purpose_requests" guestFn_process_general_purpose_requests(@nil(mlstring*shape))One R.
- change(Y4Y p(strlit "build_block_access_list_rlp"))with(p AccessList).
named_callee D "build_block_access_list_rlp" guestFn_build_block_access_list_rlp(@nil(mlstring*shape)) (Comb[One;One])A.
- change(Y4Y p(strlit "validate_block_access_list_gas_limit"))with(p AccessCheck).
named_callee D "validate_block_access_list_gas_limit" guestFn_validate_block_access_list_gas_limit[(strlit "block_gas_limit",One)]One C.
- change(Y4Y p(strlit "compute_state_root"))with(p StateRoot).
named_callee D "compute_state_root" guestFn_compute_state_root[(strlit "out",One)]One O.
- change(Y4Y p(strlit "build_mpt_indexed"))with(p PayloadTrie).
named_callee D "build_mpt_indexed" guestFn_build_mpt_indexed[(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)]One T.
Qed.
  Lemma YhyT(s:state 64 HostMemory)n:mapped s ->YbZ QG.entry_call s(Yh guestFn_main)n ->QbT.Ybq s QG.entry_call(1+n).
Proof.
intros M Body r t k.
refine(YUL QG.entry_call s(fun _ _=>None) (Yajb(strlit "main")n)_ QG.entry_call(1+n)Logic.I eq_refl s r t k(reached_root _ _)M).
intros f args q sh price Decl Q;unfold Yajb in Q;destruct(bool_decide _)eqn:B;[|discriminate Q].
apply bool_decide_spec in B;subst f;injection Q as<-.
named_callee Decl "main" guestFn_main(@nil(mlstring*shape))One Body.
Qed.
Theorem YhyU p:YMp p ->YhyJ(YhyQ p).
Proof.
intros H input Gas out events E O.
destruct(N.ltb_spec 1073741808(Yy6 input))as[Big|Fits].
{ apply(YhyK input out(p Oversized));[apply N.le_max_l|exact(H Oversized input out Big)]. }
apply(YhyK input out(entry_total p(YhyP p)));[apply N.le_max_r|].
intros ctxt s0 k res t j C D Run Outcome Work.
assert(Map:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Try:YbZ QG.entry_call(set_clock k s0) (Yh guestFn_run_attempt) (YhyP p)).
{ destruct(YcAL input)eqn:Allowed.
2:{ intros u r v w Path;pose proof(YcAM input ctxt s0 k u D Path);congruence. }
unfold YcAL in Allowed;apply andb_true_iff in Allowed as(Hdr&S);apply andb_true_iff in Hdr as(A&P);apply N.eqb_eq in A,P;apply N.leb_le in S.
assert(Budget:le64 input 474<=200000000)by(change(le64 input(YUG input+412)<=200000000)in Gas;rewrite P in Gas;exact Gas).
assert(Use:forall Q,covered_starts Q ->Q input ctxt s0 k)by(intros Q HQ;exact(HQ input Gas out events E O A P Budget S ctxt s0 k res t C D Run Outcome)).
apply(Use _(H Attempt));[exact(Use _(H Init))|exact(Use _(H Header))|].
rewrite<-YhyR;apply(Use _(H Block)).
- exact(YhyS(set_clock k s0)p(Use _(H PayloadTrie)) (Use _(H SystemCall)) (Use _(H Withdrawals)) (Use _(H Requests)) (Use _(H AccessList)) (Use _(H AccessCheck)) (Use _(H StateRoot))).
- exact(Use _(H Transactions)). }
pose proof(H Main input Gas out events E O ctxt s0 k res t C D Run Outcome _ _(H Merkle input Gas out events E O ctxt s0 k res t C D Run Outcome) (Yaje _ _ _ Try))as Whole.
exact(YhyT(set_clock k s0)_ Map Whole res t j Run ltac:(intros ->;exact Outcome)Work).
Qed.
End Qfl.
Module QiQ.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import Qbx Qmd QmS Qsy Qj0 Qxg Qb0 Qhj QwD Qem.
Open Scope N_scope.
Open Scope hol_string_scope.
  Definition YhyV row credit:=9+(4+row)*credit.
Definition YhyW:=4407660785509045020107165802110628456767192026243406053079107858195919036520465613251866.
Definition YhyX:=13466609398749234132536730127523469323695535954255232195628090647354416082125984331988495535939693837190337.
Lemma message_checked:YaI(YbrW(YhyV Ybrk YYi))(strlit "process_message_call")=Some YhyW.
Proof. vm_compute;reflexivity. Qed.
Lemma YhyY:Ybsn YhyW YbrO=Some YhyX.
Proof. vm_compute;reflexivity. Qed.
End QiQ.
Module Q2L.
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
Import Qfa Qbf QcA QbEH Qji QBV Qgu Qkq Qap Qbl QCw QCM Qbo QpI QbOP Qj7 Qs4 Qql QaM QAB QQ Qac Qaq QJ Qab Qaj Qfz QN SiteTracker QSe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YC3(writers:funname->bool)f:=YcN f||bool_decide(f=strlit "u256_lt") ||bool_decide(f=strlit "charge_state_gas") ||bool_decide(f=strlit "credit_state_gas_refund") ||writers f.
Definition create_checked writers:=Yjk YfYb(YC3 writers).
Definition YI7 f:=bool_decide(f=strlit "warm_address") ||bool_decide(f=strlit "is_account_alive") ||bool_decide(f=strlit "account_deployable").
Definition YWW f:=bool_decide(f=strlit "get_account").
Definition YNK f:=bool_decide(f=strlit "increment_nonce").
Example create_segments:create_checked YWW(before_mark gc_m1 Yby)=true/\ create_checked(fun _=>false)YfYc=true/\ create_checked YI7(before_mark gc_m2 Ygg)=true/\ create_checked YNK gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YhyZ {F}(o:state 64 F)ev rec(q:panLang.prog 64)(s:state 64 F)(writers:funname->bool):=forall site f args,writers f=true ->YJ site f args ->Yhc q s(qbb o ev rec)site f args.
Lemma Yhya {F}(s t o:state 64 F)ev rec stmt r writers:create_checked writers stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YhyZ o ev rec stmt s writers ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qbb o ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _;exact(YqP o x y ev rec E)).
assert(Calls:forall site f args,YFY(YC3 writers)f=true ->YJ site f args ->Yhc stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply Ytz;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YC3 in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply Ytz;exact(YX5 stmt s o ev rec site f args M Fr Gap Se Here).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytz;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply Ytz;exact(Yfy9 stmt s o ev rec site args M Fr Gap Here).
- apply bool_decide_spec in Cr;subst f;apply Ytz;exact(Yfxw stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }
refine(Yeu5 stmt s Q(fun x y=>YqP o x y ev rec) (fun p=>YfYb p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(YqP o x z ev rec(YdJ _(Yb3 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold YfYb,YfYC in Sp;rewrite !Bool.orb_true_iff in Sp;destruct Sp as[[Rc|Sp]|Sp].
- apply YfYA in Rc;subst q.
exact(YfyA x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
assert(R0:r0=None).
{ pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[dst]| |]|],(eval x e0);try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _);try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _;reflexivity. }
subst r0;destruct Ix as(Bx&Px).
split;[exact(Yfxa x z o ev rec _ _ Sp Fr Gap Bx Body)|exact(proj2(YfRO x z ev rec _ _ Sp Fr(conj(proj1(proj1 Bx))Px)Body))].
- destruct q;try discriminate Sp.
exact(YfyB x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.
  Lemma Yhyb {F}(en u last o:state 64 F)ev rec c a b ret writers:create_checked writers a=true ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->reached Yby en(Seq(If c a panLang.Skip)b)u ->(forall s,reached Yby en a s ->YhyZ o ev rec a s writers) ->qbb o ev rec u ->evaluate(Seq(If c a panLang.Skip)b,u)=(Some(panSem.Return ret),last) ->qbb o ev rec last \/exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m/\evaluate(b,m)=(Some(panSem.Return ret),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m&IfRun&Rest)|(_&IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(Yhya u m o ev rec a None writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(Yhya u last o ev rec a _ writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.
Lemma Yhyc {F}(en u last o:state 64 F)ev rec c a b ex writers:create_checked writers a=true ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->reached Yby en(Seq(If c a panLang.Skip)b)u ->(forall s,reached Yby en a s ->YhyZ o ev rec a s writers) ->qbb o ev rec u ->evaluate(Seq(If c a panLang.Skip)b,u)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last \/exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m/\evaluate(b,m)=(Some(Exception(strlit "EvmErr")ex),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m&IfRun&Rest)|(_&IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(Yhya u m o ev rec a None writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(Yhya u last o ev rec a _ writers Ck Mu Fe Gap(Wa u SiteB)Iu E eq_refl).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.
  Definition Yhyd {F}(o:state 64 F)ev rec(en:state 64 F):=YhyZ o ev rec(before_mark gc_m1 Yby)en YWW/\ (forall s,reached Yby en gc_col s ->YhyZ o ev rec gc_col s YNK) /\ (forall s,reached Yby en Ygg s ->YhyZ o ev rec(before_mark gc_m2 Ygg)s YI7).
Lemma Yhye {F}(o:state 64 F)ev rec q s:YhyZ o ev rec q s(fun _=>false).
Proof. intros site f args H;discriminate H. Qed.
Theorem Yhyf {F}(en t o:state 64 F)ev rec ret:mapped en ->YH ev ->w2n rec+104<=w2n ev ->Yhyd o ev rec en ->qbb o ev rec en ->evaluate(Yby,en)=(Some(panSem.Return ret),t) ->qbb o ev rec t \/exists u last,reached Yby en YcK u/\qbb o ev rec u/\ evaluate(YcK,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros M Fe Gap(W1&Wr&W2)Ien Run.
destruct create_segments as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1).
destruct(Yhh _ _ _ _ C1 _ _ _ _ _(reached_root Yby en)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yhya en pre o ev rec _ None YWW K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(YqP o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(Yhyb en u last o ev rec _ _ _ _(fun _=>false)K2 Mu Fe Gap Site(fun s R=>Yhye _ _ _ _ _)Iu Bind)as[Il|(m&IfRun&Im&Rest)].
{ left;exact(Yho o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2&S2).
destruct(Yhh _ _ _ _ C2 _ _ _ _ _ SiteR Rest)as(u2&last2&Path2&Site2&_&Bind2).
destruct(Ykq _ _ _ _ _ Path2 _ _ Bind2)as(z2&Back2&Exit2);rewrite Rest in Back2;injection Back2 as<-.
destruct(YfS _ _ _ _ _ Path2)as(pre2&Exec2&Data2).
pose proof(Yhya m pre2 o ev rec _ None YI7 K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(YqP o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yj t=Yj last2)by(rewrite Exit;exact Exit2).
destruct(Yhyb en u2 last2 o ev rec _ _ _ _ YNK K4 Mu2 Fe Gap Site2 Wr Iu2 Bind2)as[Il|(m2&IfRun2&Im2&Rest2)].
{ left;exact(Yho o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.
  Theorem Yhyg {F}(en t o:state 64 F)ev rec ex:mapped en ->YH ev ->w2n rec+104<=w2n ev ->Yhyd o ev rec en ->qbb o ev rec en ->evaluate(Yby,en)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb o ev rec t \/exists u last,reached Yby en YcK u/\qbb o ev rec u/\ evaluate(YcK,u)=(Some(Exception(strlit "EvmErr")ex),last) /\Yj t=Yj last.
Proof.
intros M Fe Gap(W1&Wr&W2)Ien Run.
destruct create_segments as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1).
destruct(YDG _ _ _ C1 Yby en en t _ ex(reached_root Yby en)Run)as[Pre|(u&last&Path&Site&Bind)].
{ left;exact(Yhya en t o ev rec _ _ YWW K1 M Fe Gap W1 Ien Pre eq_refl). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yhya en pre o ev rec _ None YWW K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(YqP o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(Yhyc en u last o ev rec _ _ _ _(fun _=>false)K2 Mu Fe Gap Site(fun s R=>Yhye _ _ _ _ _)Iu Bind)as[Il|(m&IfRun&Im&Rest)].
{ left;exact(Yho o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2&S2).
destruct(YDG _ _ _ C2 Yby en m last _ ex SiteR Rest)as[Pre2|(u2&last2&Path2&Site2&Bind2)].
{ left;exact(Yho o last t ev rec Exit(Yhya m last o ev rec _ _ YI7 K3 Mm Fe Gap(W2 m SiteR)Im Pre2 eq_refl)). }
destruct(Ykq _ _ _ _ _ Path2 _ _ Bind2)as(z2&Back2&Exit2);rewrite Rest in Back2;injection Back2 as<-.
destruct(YfS _ _ _ _ _ Path2)as(pre2&Exec2&Data2).
pose proof(Yhya m pre2 o ev rec _ None YI7 K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(YqP o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yj t=Yj last2)by(rewrite Exit;exact Exit2).
destruct(Yhyc en u2 last2 o ev rec _ _ _ _ YNK K4 Mu2 Fe Gap Site2 Wr Iu2 Bind2)as[Il|(m2&IfRun2&Im2&Rest2)].
{ left;exact(Yho o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.
End Q2L.
Module QYn.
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
Import QOs QVS QZ QdX QmM QaF Qaa QVL Qx8 Qfp QQ Qbu Qbc QJ QN QG Qkh.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qb1 QwK Qap FrameIterationWork Qay Qao QgH QfP Qab Qfx Qfa QaV.
Lemma Yhyh {F}(a:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->let x:=(ev+n2w 112)%w in Yna ev rec x/\Yfq ev rec x/\cellP a ev rec x(memory a x).
Proof.
intros Fe Gap Sx x.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Lw&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite X,Off in E by lia;lia).
assert(Cls:Yna ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yfq ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP a ev rec x(memory a x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;lia. }
exact(conj Cls(conj Hd Cell)).
Qed.
Lemma Yhyi {F}(s t:state 64 F)ev rec op fuel:Yyl YcN fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->Yl t ev 112=Yl s ev 112.
Proof.
intros Check Fetch M Fr Gap St Call.
destruct(Yhyh s ev rec Fr Gap St)as(Cls&Hand&Live).
set(a:=(ev+n2w 112)%w)in*;unfold Yl;fold a.
set(en:=Ya2 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good;unfold Yyl in Check.
destruct(Ygr op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(Y56 leaf en z ev rec fuel r a _ Check M Fr Gap Cls Live Run).
destruct r as[[| | | |rv|tag ex|evt]|];exact Good||contradiction. }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.
Lemma Yhyj input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a -> (w2n op=53 \/exists c,w2n op=YHN c) ->eval a Yar=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->YaE a ev rec ->evaluate(Yz,a)=(None,out) ->YdX a out ev rec/\Yl out ev 112=Yl a ev 112.
Proof.
intros D start Site Test Fetch M N Sx Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
destruct(Yhyh a ev rec Fe Gap Sx)as(Cls&Hd&Cell).
set(x:=(ev+n2w 112)%w)in*.
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w).
{ intros i I Diff E;apply(f_equal w2n)in E;unfold x in E.
destruct Fe as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:scratchStart<=w2n x).
{ destruct Fe as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n ev)in Low;unfold x;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch.
assert(Post:YdX a out ev rec/\memory out x=memory a x).
{ destruct Test as[Data|(c&Jump)].
- rewrite Data in Fetch;destruct calldata_nullary_route as(R&Fn).
exact(conj(YfLC input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call) (YfLh input ctxt s0 k a out ev rec _ _ _ x D R Fn(YfLg input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls ltac:(lia))Site Fetch M Fe Gap Hd Cell Call)).
- rewrite Jump in Fetch.
exact(conj(YfKC c a out ev rec Fetch M Fe Gap Sx Call) (YfLJ c a out ev rec x Fetch M Fe Gap Cls(Ne 0 ltac:(lia)ltac:(lia))Hd Cell Call)). }
exact Post.
Qed.
End QYn.
Module QcJy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbIr QbIm QbIa QbFj QbIb QbFk QbIn QT Qa4 Q2L QeY FirstDirectRows QwW Qap QFc QbOQ QgJ QaV QsI Qj7 QdJ QQ Qba Qf2 Qij QdF QJ QN SiteTracker Qaz Qbz Qad.
Import Qac Qs4 Qaa QZ Qbf Qfa QbO7 Qdx Qfz Qkh QYn Qaj Qab Qaq QbK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Import ListNotations.
Local Example warm_globals:forallb(fun k=>call_global_check k(enabled(YHB k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yhyk f:=bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage").
Lemma load_checked:create_checked Yhyk(Yh guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Ygf,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition Yhyl f:=YcN f||arithmetic_reader 5 f||Yhyk f.
Lemma Yhym:Yfm Yqe Yhyl(Yh guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhyn {F}(origin s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev -> (forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->qbb origin ev rec s ->Yl s ev 112=Yl origin ev 112 ->qbb origin ev rec t/\Yl t ev 112=Yl origin ev 112.
Proof.
intros Fr Gap G W Q Ptr;split;[exact(YDV origin s t ev rec Fr Gap G W(proj1 Q)(proj2 Q))|].
rewrite<-Ptr;unfold Yl;apply W.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition Yhyo {F}(h x z:state 64 F):=exists site f args body ls rt r,Yhyk f=true/\lreach(Yh guestFn_op_sload)h site x/\YJ site f args/\ QJ.entry_call x f args body ls rt/\ evaluate(body,set_locals ls(dec_clock x))=(r,z) /\Yah r.
Theorem Yhyp {F}(I:state 64 F->Prop)(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev -> (forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->I x ->I y) -> (forall site f args,YcN f=true ->YJ site f args ->YcR(Yh guestFn_op_sload)h(fun x=>qbb h ev rec x/\I x)site f args) -> (forall x z,Yhyo h x z ->qbb h ev rec x ->I x -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->I z) ->I h ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->qbb h ev rec t/\I t.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Keep StackStep High Init Live Run Good.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
set(Q:=fun y:state 64 F=>qbb h ev rec y/\I y).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y _ Eq D By(B&Ptr);split;[exact(YqP h x y ev rec Eq B)|exact(Keep x y Eq D By Ptr)]).
assert(Lift:forall x z,Yhyo h x z -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->qbb h ev rec x ->I x ->Q z).
{ intros x z Call G H B W;exact(conj(YDV h x z ev rec Fr Gap G H(proj1 B)(proj2 B))(High x z Call B W G H)). }
refine(Y1j(Yh guestFn_op_sload)h Q Move Yhyl _ M Yhym r t(conj Live Init)Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold Yhyl in Ch;apply orb_true_iff in Ch as[Other|Ch].
{ apply orb_true_iff in Other as[Stack|Read].
- apply Ytz;exact(StackStep site f args Stack Here).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Y8 _ _ _ _ At)) (Yb3 5 f Read vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W). }
pose proof Ch as Writer.
unfold Yhyk in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W&Saved)En Body Flow.
assert(Call:Yhyo h x z)by(eexists site,_,args,b,ls,rt,o;exact(conj Writer(conj At(conj Here(conj En(conj Body Flow)))))).
pose proof(YcS x ev rec(proj1(proj1 W)))as Floor.
destruct(Yxe guestFn_op_sload h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
refine(Lift x z Call _ _ W Saved);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W&Saved)En Body Flow.
assert(Call:Yhyo h x z)by(eexists site,_,args,b,ls,rt,o;exact(conj Writer(conj At(conj Here(conj En(conj Body Flow)))))).
pose proof(YcS x ev rec(proj1(proj1 W)))as Floor.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeU f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
pose proof(All _ _(Y8 _ _ _ _ At))as K.
destruct(YLe(set_locals ls(dec_clock x))z v(YE bs)C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
refine(Lift x z Call _ _ W Saved);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+destruct(Yfh7 h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(YgW x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Yxg)as ->.
refine(Lift x z Call _ _ W Saved).
-- intros k In;exact(YbU k _(@Yoh F k)_(proj1(forallb_forall _ _)warm_globals k In) (set_locals ls(dec_clock x))z _ C Body).
-- intros addr A;exact(YfZA(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx R' E Fr Links K Order Body addr(N.le_trans _ _ _ Floor A)).
*pose proof(Frames site x args b ls rt z v At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YfgB(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
refine(Lift x z Call _ _ W Saved).
-- exact(YfhG(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YfZE(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v Mx R' K Order(YcS x ev rec(proj1(proj1 W))) (YfgL(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)Mx R' K Order(YcS x ev rec(proj1(proj1 W)))H)Body).
Qed.
Theorem Yhyq {F}(I:state 64 F->Prop)(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev -> (forall x y,Yx y=Yx x ->I x ->I y) -> (forall site f args,YcN f=true ->YJ site f args ->YcR(Yh guestFn_op_sload)h(fun x=>qbb h ev rec x/\I x)site f args) -> (forall x z,qbb h ev rec x ->I x -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->I z) ->I h ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->qbb h ev rec t/\I t.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Keep StackStep High Init Live Run Good.
exact(Yhyp I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r M Rh Ev Fr Gap Kb Lo Hi All Order Frames(fun x y Eq _ _=>Keep x y Eq)StackStep(fun x z _=>High x z)Init Live Run Good).
Qed.
Theorem Yhyr {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->qbb h ev rec t/\Yl t ev 112=Yl h ev 112.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
refine(Yhyq(fun x=>Yl x ev 112=Yl h ev 112)h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r M Rh Ev Fr Gap Kb Lo Hi All Order Frames _ _ _ eq_refl Live Run Good).
- intros x y Eq Ptr;unfold Yl;rewrite(f_equal(@fst _ _)Eq:memory y=memory x);exact Ptr.
- intros site f args Stack Here x b ls rt o z At(W&Ptr)En Body Flow.
split;[exact(YX5 _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At W En Body Flow)|].
destruct(Yhyh x ev rec Fr Gap(proj1(proj1 W)))as(Clear&_&Sx).
exact(eq_trans(proj2(proj2(YD9 _ h ev rec _ _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Sx En Body Flow)))Ptr).
- intros x z W Ptr G H;exact(proj2(Yhyn h x z ev rec Fr Gap G H W Ptr)).
Qed.
End QcJy.
Module QcJz.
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
Import QaD Qio QbhV QGR QbZ QbOC QEo QjU Qb2 QZ QT QEW Qx5 Qeu FirstDirectRows QwW QFl Qap QJy QQ Qba Qhl Qax Q8c QaC Qab Qbv QkM QaJ QN Qat Qaz Qbz QIJ QaT QaA.
Import QC5.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Lemma Yhys {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YfF c fl ev a b ->Ybi c ev msg ->Yaj bs tx ->Yak c bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Ymb c t bs tx msg fence first(fun _ _=>True).
Proof.
intros Floor M Fr Ev Sk Car Links Order Rx Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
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
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;apply active_key_region).
assert(Q:Yfx6 b hp(YE bs)).
{ right;refine(Yecq hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size(-> & ->)Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_&_&_&_&TF&FM&_).
pose proof(proj2 Order)as BT.
rewrite<-Tb in T.
assert(Final:Yj(YcX c u1(strlit "k"))=Yj u2).
{ change(Yj u1=Yj u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Pre:Ycb c e bs tx msg fence first).
{ refine(YKm c e(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx(N.le_refl 88)_ Order G1 D1 B1(fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(YiS c e _ bs tx msg fence first(fun _ _=>True) (YhOn c e _ _ _ _ _ _ Pre _)_).
{ intros ptr LoP _;apply U1;right;lia. }
refine(YiS e u2 _ bs tx msg fence first(fun _ _=>True)_(Ypf u2 _ bs tx msg fence first(fun _ _=>True)Final)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 e bs tx msg fence first base X Re RX)as Tables.
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yfx7 e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables(or_intror Field)Tb2 Hp Q T K V Run2)as(Post&Keep&_).
split;[exact(Yen u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc(or_intror Hit)Cell).
Qed.
End QcJz.
Module QcK0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbhV QGR QbIl QbIm QbIn QT Qx5 FirstDirectRows QwW Qap QgJ QaV QsI Qj7 QcJy QdJ QQ Qba Qbe Qf2 Qac QdF Qaq QJ QcJz QaJ QN SiteTracker Qaz Qbz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem Yhyt {F} sel(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r:let Pass:=fun s t=>Ymb s t bs tx msg fence first sel in mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->Yhyk f=true ->lreach(Yh guestFn_op_sload)h site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->qbb h ev rec x ->Pass h x -> (f=strlit "get_storage" ->forall v,r=Some(panSem.Return v) ->Pass x z) ->Pass x z.
Proof.
intros Pass M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank P Get.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(RM:Yak x bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(P _(proj1 Links))).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof Order as(Lo&Hi).
pose proof(All _ _(Y8 _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x -> (Yeh x z(w2n kb)32 \/Yeh x z(w2n(YE bs))52) ->Pass x z).
{ intros G W;refine(YhOn x z _ _ _ _ _ _(YKm x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _)_).
- intros p End A H;destruct W as[Key|Block];auto.
- intros p High End;destruct W as[Key|Block];[apply Key|apply Block];right;lia. }
unfold Yhyk in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(Yxe guestFn_op_sload h x z site args body ls rt r kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(G&W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:YeU f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Other as[->|[->| ->]].
+pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
destruct(YLe(set_locals ls(dec_clock x))z v(YE bs)C Sx ltac:(pose proof(w2n_lt tx);lia)Body)as(G&_&_&_&W&_).
exact(Buf G(or_intror W)).
+pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Yxg)as ->.
pose proof(YUr h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(Y8S h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
set(c:=set_locals ls(dec_clock x)).
refine(YiS x c z bs tx msg fence first _(Ypf x c _ _ _ _ _ _ eq_refl)_).
pose proof(Yhys c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ltac:(lia)Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yi5 x c fl ev a' b' eq_refl Car)L Order(YgW x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl)Body)as AllWords.
intros X Init;destruct(AllWords X Init)as(Post&Keep);split;[exact Post|].
intros ptr len addr Owned _;exact(Keep ptr len addr Owned Logic.I).
+exact(Get eq_refl v eq_refl).
Qed.
End QcK0.
Module QcK1.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QrM QCJ Qkm Qaq Qab QN SiteTracker.
Import QbO8 QfX QMy QJ QQ Qap Qct QaV.
Import Parameters.
Import Qac.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yi guestAst.
Lemma Yhyu {F}(h t x z:state 64 F)ev rec site args body ls rt r v:mapped h ->YH ev ->Ya9 z ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall p,w2n p+8<=scratchStart ->memory t p=memory z p.
Proof.
intros M Fr St Run Good At Here En Body.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
pose proof(YI _ _ _ _ Body Mx)as Mz.
destruct(YsW Yfwy(strlit "get_storage") (Yh guestFn_op_sload)Yfwz h x site args eq_refl At Here)as(mid&Prefix&Rest).
unfold Yfwz in Rest.
apply Yfy in Rest;destruct Rest as[[-> ->]|(p&l&ty&w&u&_&_&_&_&Later)].
2:{ exfalso;refine(Yjh _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
destruct(evaluate(Yfwz,mid))as[out last]eqn:Exit.
destruct(YsJ _ _ _ _ _ Prefix out last Exit)as(end_&Whole&Same).
rewrite Run in Whole;injection Whole as<- <-.
cbn[YJ]in Here;destruct Here as(_&Ha);subst args.
destruct En as(vs&Args&Look&Left).
unfold Yfwz in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite Args,Look in Exit;destruct(clock mid=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Body in Exit.
destruct(_&&_)%bool in Exit.
- lazymatch type of Exit with context[evaluate(?q,?s)]=>set(tail:=q)in*;set(entry:=s)in*end.
destruct(evaluate(tail,entry))as[result y]eqn:Post;injection Exit as<- <-.
destruct(Yt0 tail entry y ev rec 5 result ltac:(vm_compute;reflexivity)Mz Fr St Post ltac:(destruct result;[exact Good|contradiction]))as(_&_&Words).
intros p Hi;rewrite(f_equal fst Same:memory t=memory y);exact(Words p Hi).
- injection Exit as<- <-;destruct Good.
Qed.
End QcK1.
Module QcK2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QGR QbIr QT Qap QaV Qj7 Qs4 QcJy QdJ QQ Qba Qx7 Qaq QJ QcK0 Qnc QN SiteTracker QMy Qaz Qbz Qae.
Import QcK1 QbOQ Qf2 QdF Qau QaR.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition Yhyv {F}(x z:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):=forall X,Y7 x bs tx msg fence first X ->forall b len addr,X b len ->sel b len ->w2n msg+176<=w2n b ->YD b len addr ->memory z addr=memory x addr.
Theorem Yhyw {F} sel(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o:let Pass:=fun s t=>Ymb s t bs tx msg fence first sel in mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev -> (forall x z site args body ls rt v,lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->qbb h ev rec x ->Pass h x ->Yhyv x z bs tx msg fence first sel) ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yah o ->Yhyv h t bs tx msg fence first sel.
Proof.
intros Pass M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
  set(Done:=Yhyv h t bs tx msg fence first sel).
set(I:=fun x=>Pass h x \/Done).
assert(End:I t).
2:{ destruct End as[PassT|Result];[intros X R;exact(proj2(PassT X R))|exact Result]. }
refine(proj2(Yhyp I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(or_introl(Ypf h h _ _ _ _ _ _ eq_refl))Q Run Good)).
- intros x z E D B[Prior|Result];[left|now right].
refine(YiS h x z _ _ _ _ _ _ Prior(YhOn x z _ _ _ _ _ _ _ _)).
+intros owns R;refine(Yji x z _ _ _ _ _ owns R D B _ _).
*intros k _;now rewrite(f_equal snd E:globals z=globals x).
*intros addr _;now rewrite(f_equal fst E:memory z=memory x).
+intros addr _ _;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At(Bank&Prior)En Body Flow.
split;[exact(YX5 _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[Prior|Result];[left|now right].
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt r z At(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(YiS h x z _ _ _ _ _ _ Prior(YhOn x z _ _ _ _ _ _ _(fun u _ H=>LowW u H))).
intros X Tx.
pose proof Tx as(hp&_&_&_&Hp&A&Lim&_).
refine(YuI x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x z(site&f&args&body&ls&rt&r&Writer&At&Here&En&Body&Flow)Bank[Prior|Result]Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeU(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
pose proof(YDV h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
pose proof(Yhyu h t x z ev rec site args body ls rt o v M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body)as Last.
intros X R base len addr Own Sel Floor Cell.
destruct(Prior X R)as(Rx&Eq).
rewrite Last.
- rewrite(Get x z site args body ls rt v At Here En Body Bank Prior X Rx base len addr Own Sel Floor Cell).
exact(Eq base len addr Own Sel Floor Cell).
- destruct R as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as Fit;change(w2n top<=scratchStart)in Bound.
unfold YD in Cell;lia. }
left;refine(YiS h x z _ _ _ _ _ _ Prior(Yhyt sel h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior _)).
intros ->;discriminate Test.
Qed.
End QcK2.
Module QhH.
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
Import QaB QazC QT Qag Qaw QZl QaF QaW Qah Qa6 Qfq Qdn Qlh Qbd Qfn QcB QaM QQ Qac QfX Qdf Qaf QJ Qg8 QbG QbW QY Qaxc QN QG Qdi Qak QaA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Yhyx {F}(s:state 64 F):=exists bs key,sourceBase<=w2n key/\aligned 3 key/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)YeE=Some(ValWord key) /\w2n key+128<=w2n bs.
Theorem Yhyy {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->Yhyx t.
Proof.
intros M Base Site Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yhh _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(A:reached QG.entry_call start(Ymm(strlit "bs")80)u)by(eapply reached_child;[exact Visit|apply seq_left_run]).
destruct(YeWo start u(Ymm(strlit "bs")80)M Base eq_refl A)as(ws&BaseW&AlW&_&W&bs&H&Low&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaG(Ymm(strlit "bs")80)YB7 u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytu u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YsJ _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ws;split;[exact BaseW|];split;[exact AlW|];split;[rewrite Gl,(Yao _ _(proj1 block_pointer_after_init) (YB7,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Low]].
rewrite Gl,(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (YB7,mid)(proj1(YI _ _ _ _ Alloc Mu))eq_refl _ _ Init);cbn[snd];rewrite G,FLOOKUP_UPDATE;exact W.
Qed.
Theorem Yhyz input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev st ->Yhyx st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkM _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yev<>Call(Some(None,None))(strlit "state_init")YFS)by(vm_compute;discriminate);congruence. }
destruct(YbP _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkD _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Yhyy start _ _ _ M(Yaa _ _ _ D)E Run).
Qed.
Theorem Yhm input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Yhyx s.
Proof.
intros D start Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Reach&From).
pose proof(Yc7 Yeg _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Yhyz input ctxt s0 k st D Reach)as(bs&ws&BaseW&Al&B&W&Room).
pose proof(YN _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[exact BaseW|];split;[exact Al|];split;[rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B|].
split;[rewrite(proj2(Yaf _ _(proj1(proj2(proj2 evm_startup_checks)))Yev st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End QhH.
Module Q1C.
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
Import Qs6 QU QaF QbD QQ Qbc Qgz Qj7 QJ8 QbSQ Qap Qb1 QmM QJ Qab QT QN Qs4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem Yhz0 {F}(s t:state 64 F)ev rec op:List.In op YDf ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev -> (forall h,reached Yz s(Yh(YuP op))h ->Yj h=Yj s ->mapped h ->qbb s ev rec h ->forall u r,evaluate(Yh(YuP op),h)=(r,u) ->QaV.Yah r ->qbb s ev rec u) ->evaluate(Yz,s)=(None,t) ->qbb s ev rec t.
Proof.
intros Byte Fetch M Fe Gap Sx Bf WW Call.
pose proof(Yjn _ s s t(n2w op)(proj1 M)(reached_root Yz s)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
unshelve epose proof(YgA7 s t ev rec(n2w op)(fun _=>False)Fetch M Fe Gap _ Call)as Result.
2:{ destruct Result as[Ok|(_&Bad&_)];[exact Ok|contradiction]. }
intros z r Run Fl;left.
assert(Done:forall h t' o,reached Yz s(Yh(YuP op))h ->Yj h=Yj s ->evaluate(Yh(YuP op),h)=(o,t') ->Yj z=Yj t' ->QaV.Yah o ->YdX s z ev rec/\YjK z ev rec).
{ intros h t' o At En Exec End Flow.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite En;exact M).
pose proof(Yho s s h ev rec En(conj(conj Sx(fun _ _=>eq_refl))Bf))as Init.
destruct(Yho s t' z ev rec End(WW h At En Mh Init t' o Exec Flow))as(B&P).
exact(conj B(conj(proj1(proj1 B))P)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YBO _ s(Ya2 s(n2w op))z op _ _ rv(YIc op Byte)(YIb op Byte)(proj1 M)Hop DL Run)as(h&t' &value&At&En&Exec&End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YBN _ s(Ya2 s(n2w op))z op _ _ exn(YIc op Byte)(YIb op Byte)(proj1 M)Hop DL Run)as(h&t' &At&En&Exec&End).
exact(Done h t' _ At En Exec End eq_refl).
Qed.
End Q1C.
Module QO1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import panLang.
Import QT Qag Qav QaF QaW Qa6 Qlh QnM Qbd QQF Qd4 Qc1 Qai QaXB Qaf QJ QbR Qcw QY QkH QN QG Qo3 Qb48 Qae Qad QGZ Qcr Qjp.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Theorem Y22 input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF.
Proof.
intros D start Root Later.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(YN _ _ C _ _ Visit)Stable Route)).
exact(Y3s input ctxt s0 k st D Visit).
Qed.
Local Example witness_decode_keeps_cache_pointer_sr:keeps_key(strlit "ws")YmX root_read=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhz1 input ctxt s0 k sys en last lower hp base ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys root_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn en base ->w2n hp<=w2n base<=w2n Yy ->Ya1 start ws ->YbY en hp ws item ->evaluate(root_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->exists stop,Yn last stop/\ w2n base<=w2n stop<=w2n Yy/\ YbY last stop ws item/\ (forall lo hi,YHj en ws hp lo hi ->YHj last ws hp lo hi) /\ YZH start en last hp.
Proof.
intros D start Sys Visit Prior Saved H(Fit&Max)Workspace Cache Run Time.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(YN _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge&_&_& (nib&Startup&Room)).
assert(Ptr:FLOOKUP(globals en)YaF=Some(ValWord nib)).
{ rewrite(Y22 input ctxt s0 k sys root_read en D Sys Visit);exact Startup. }
destruct(Yie root_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop&Stop&Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yao _ _(proj1 decoder_keeps_ws) (root_read,en)Ce witness_decode_keeps_cache_pointer_sr _ _ Run)as WsKeep.
assert(Wide:YZH start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr(Front&Below& (saved_nib&Binding&Old)).
rewrite Startup in Binding;injection Binding as<-.
apply(YFt en last addr ret Ce);[|exact Run].
exact(YFE input ctxt s0 k en last base nib addr lower ret D At H Max ltac:(lia)Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(YA4 en last hp stop ws item Cache ltac:(lia)Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(YcoP en last ws hp lo hi Forest WsKeep Keep).
Qed.
End QO1.
Module QcK3.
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
Import panSem.
Import alist.
Import panProps.
Import list.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import finite_map alist.
Import SourceSemantics Parameters.
Import QbNZ QbNX QT QsX QO1 Qav Qan QaF Qah Qbs QQ Qac Qai Q6S Qaf QgV QJ QaU QbR Qab QY QN QG QbNY QarI Qaya QbIZ Qae Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma entries_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YF5;eassumption]]. Qed.
Local Lemma storage_get_binding:Ycy=DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.
  Theorem Yhz2 input ctxt s0 k sys before cache h lower ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ycy before ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn before h ->w2n h<=w2n Yy ->YbY before h ws item ->lower<=clock(snd(evaluate(Ycy,before))) ->reached Ycy before Ywa cache ->exists h',Yn cache h' /\YbY cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(p&u&Edge&Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(q&e&No&_)];[discriminate Bad|inversion No]. }
match goal with Enter:QJ.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs&_&Lookup&_)end.
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YuV,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in*end.
assert(C1:code en1=Yi)by exact Cb.
unfold YuV in Tail,R1;cbn[Yh guestFn_ws_get_storage body]in Tail,R1.
  destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(p1&u1&E1&T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(YfvN _ _ _ _ _ T1);first[exact C1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:YfvM f=true)by(vm_compute;reflexivity);exact(YeI _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A)end]].
match goal with|Enter:QJ.entry_call en1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>rename Enter into Enter1;rename Run into RootRun;set(e0:=x)in*;set(z0:=y)in*end.
pose proof Enter1 as(vs1&_&Look1&_).
assert(RootDecl:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C1,RootDecl in Look1;destruct(_&&_)%bool in Look1;[injection Look1 as Eb _ _|discriminate Look1].
rewrite<-Eb in RootRun;change(evaluate(Yh guestFn_ws_storage_root_of,e0)=(Some(panSem.Return val),z0))in RootRun.
assert(R2:reached(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))))before(Yh guestFn_ws_storage_root_of)e0).
{ rewrite<-Eb in Enter1;refine(reached_trans _ _ _ _ _ _ R1(reached_child _ _ _ _ _ _(reached_root _ _)_));eapply bound_run;exact Enter1. }
assert(Clock:lower<=clock z0).
{ pose proof(entries_return_clock _ _ _ _ R2)as Cl;rewrite RootRun in Cl;cbn[snd]in Cl;lia. }
rewrite<-storage_get_binding in R2.
destruct(Yhz1 input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(reached_trans _ _ _ _ _ _ Pre R2)U P H(conj(N.le_refl _)Hi)Work(Yyt before e0 h ws item eq_refl WC)RootRun Clock)as(stop&Hz&Bz&Wz&_).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in*end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=Yi)by exact(proj1(YI _ _ _ _ RootRun Me0)).
  destruct(Ya3 _ _ _ _ T1)as[(Bad&_)|(p2&v2&E2&T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(YfvN _ _ _ _ _ T2);first[exact Cu1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:YfvM f=true)by(vm_compute;reflexivity);exact(YeI _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A)end]].
match goal with|Enter:QJ.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in*;set(z2:=y)in*end.
pose proof Enter2 as(vs2&_&Look2&_).
assert(EqDecl:exists ps sh,FLOOKUP Yi(strlit "memeq")=Some(ps,(Yh guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps&sh&EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite<-Eb2 in EqRun.
assert(EqFr:Yj z2=Yj e1)by exact(YVr e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in*end.
assert(Cu2:code u2=Yi).
{ change(code(Yj u2)=Yi);change(code(Yj z2)=Yi);rewrite EqFr;exact Cu1. }
  destruct(Ya3 _ _ _ _ T2)as[(Bad&_)|(p3&v3&E3&T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(YfvN _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(YfvO _ _ _ _ Skip)as Same;subst w end.
  destruct(Ya3 _ _ _ _ T3)as[(Bad&_)|(p4&v4&E4&T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(YfvN _ _ _ _ _ T4);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:YfvM f=true)by(vm_compute;reflexivity);exact(YeI _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A)end]].
match goal with Enter:QJ.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4&_&Look4&_).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- _ _|discriminate Look4].
assert(Fr:forall x,Yj x=Yj u2 ->Yj x=Yj z0).
{ intros x Ex;rewrite Ex;change(Yj z2=Yj z0);rewrite EqFr;reflexivity. }
destruct(Ya3 _ _ _ _ T4)as[(_& <-)|(p5&v5&E5&T5)].
- lazymatch goal with|-exists _,Yn ?c _/\_=>assert(F0:Yj c=Yj z0)by(apply Fr;reflexivity);exists stop;split;[change(Yn(Yj c)stop);rewrite F0;exact Hz|exact(Yyt z0 c stop ws item F0 Wz)]end.
- exfalso;unfold Ywa in E5;cbn[Yh guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(YfvN _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.
Theorem Yhz3 input ctxt s0 k sys h lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YfvY start h ->YfvJ h lower.
Proof.
intros D start main M Sys At Time U P Before en z v Cache Run End.
destruct(YfvX h en(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys At))Cache)as(x&Mark&Tail).
destruct(Before x Mark)as(hp&ws&item&Heap&Limit&Work&Ready).
pose proof(reached_trans _ _ _ _ _ _ At Mark)as Site.
destruct(Yhz2 input ctxt s0 k sys x en hp lower ws item D Sys Site U P Work Heap Limit Ready(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Tail)as(next&H&R).
exists next,ws,item;split;[exact H|split;[|exact R]].
exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)(proj1 Work)).
Qed.
End QcK3.
Module QBS.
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
Import QUH Qag QaF QaW Qa6 Qlh QmA Qbd Qc1 Qdf Qaf QJ QY QkH QN QG Qjp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yhz4 input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys p u ->YcuQ u YaF 64.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycvj input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
Lemma Yvm {F}(s t:state 64 F)p:code s=Yi ->reached Yz s p t ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs").
Proof.
intros C Path.
exact(proj2(Yaf _ _(proj1 block_pointer_after_init)Yz s p t C ltac:(vm_compute;reflexivity)Path)).
Qed.
End QBS.
Module QcK4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QCr QiZ Qbf QbIk QbFi QbNW QbIc QbIz QT Qag QBS Qav Qb9v QCJ Qan QaF QdD Qeq QAl QgJ Qyy QQ Qac Qai Qcc Qf7 Qk2 Qaf QgV QJ QaU Qaj QD5 QY QN SiteTracker QG Qar Qad QbKn QbNV QHL.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Import SourceSemantics.
Local Definition leaf_site:=YNX(strlit "ws_account_leaf").
Local Example leaf_excluded:forallb(YaD leaf_site Ynx)(functions guestAst)=true/\ forallb(YaD leaf_site Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example nibble_same:forallb(Qag.entry_ok YRY Yf44)(functions guestAst)=true/\ Qag.keeps_key YRY Yf44 YxB=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yhz5 input ctxt s0 k sys s t sp lower v base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YxB s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->Ym8 sp(globals s) ->lower<=clock t ->evaluate(YxB,s)=(Some(panSem.Return v),t) ->forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base BsBound Ptr Time Run a High Cap.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(Arena:YZ s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Clock.
refine(Yld leaf_site start s YxB lower(proj1 leaf_excluded)(proj2 leaf_excluded)eq_refl eq_refl _ _ _ M B U P eq_refl Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Arena)as(hp&fp&top& (H&_) &_&L&_).
destruct(Yhz4 input ctxt s0 k sys YxB s D Sys Path)as(bs&nib&G&N&Below).
assert(Nib:forall p u,reached YxB s p u ->FLOOKUP(globals u)YRY=Some(ValWord nib)).
{ intros p u A;rewrite(proj2(Yaf _ _(proj1 nibble_same)_ _ _ _ C(proj2 nibble_same)A));exact N. }
assert(Fl:YkB(YlB 0)s)by(exists hp;split;[exact H|split;[lia|exact L]]).
assert(Sponge:w2n YG<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(Top:w2n Yy<=w2n a)by exact High.
assert(Fit:w2n bs<=w2n Yy).
{ rewrite(Yvm sys s _(YN _ _(proj1 M)_ _ Sys)Path),Base in G;injection G as<-;exact BsBound. }
refine(Yfng s t a nib _ 0 C ltac:(lia)ltac:(lia)Top Nib Fl(YfvD start s M B Root)_ Run Logic.I).
refine(witness_decoder_high start s a sp M B(YXh input ctxt s0 k D)Root Ptr Cap High _).
intros u At.
pose proof(Yxt _ _ _ _ At)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(Yld YJK start u Yw0 lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M B U P eq_refl(reached_trans _ _ _ _ _ _ Root At)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem Yhz6 input ctxt s0 k sys s t sp lower v base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->Ym8 sp(globals s) ->lower<=clock t ->evaluate(Yh guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run a High Cap.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys Path))as C.
cbn[Yh guestFn_ws_storage_root_of body]in Run.
destruct(Yxm _ s s t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z&last&En&Body&L&Post& ->).
assert(Fn:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(YxB,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Visit:reached main sys YxB(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Path|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
assert(T:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Post)as E;change(clock last<=clock z)in E;exact(N.le_trans _ _ _ Time E). }
lazymatch type of Post with evaluate(?q,?y)=_=>pose proof(YgH _(Yb3 8)q ltac:(vm_compute;reflexivity)y last _(Ydb _ _ _ _ C L)Post)as Data;change(memory last a=memory s a);rewrite(f_equal fst Data:memory last=memory y)end.
exact(Yhz5 input ctxt s0 k sys _ z sp lower val base D M B Sys Visit U P Base Limit Ptr T Body a High Cap).
Qed.
Theorem Yhz7 input ctxt s0 k sys x t sp lower v base floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YLM x ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->Ym8 sp(globals x) ->lower<=clock t ->evaluate(YLM,x)=(Some(panSem.Return v),t) ->scratchStart<=floor ->w2n sp<=floor ->YfvG x sp lower floor ->YfhY x floor.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run High Bound Trie site y f args b ls rt z val At Here Cases En Body.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Path))as Mx.
pose proof(YfgM x y YLM sp site Mx Ptr(proj1(proj2 storage_cursor_checks))At)as K.
pose proof(reached_child _ _ _ _ _ _(Y8 _ _ _ _ At)(Qk2.call_child _ _ _ _ _ _ _ Here En))as Call.
pose proof(YaP _ _ _ _ Call)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct Cases as[->| ->];[|exact(Trie site y args b ls rt z val At Here En K(N.le_trans _ _ _ Time T)Body)].
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(Ydb _ _ _ _(proj1 Mx)At)En Fn)as ->.
intros a A;exact(Yhz6 input ctxt s0 k sys _ z sp lower val base D M B Sys(reached_trans _ _ _ _ _ _ Path Call)U P Base Limit K(N.le_trans _ _ _ Time T)Body a(N.le_trans _ _ _ High A)(N.le_trans _ _ _ Bound A)).
Qed.
End QcK4.
Module QcK5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbIr QbFk QbIc QbIx QT QBS QeY QbIw QaF QgJ QQ Qk2 Qaf QJ QY QN SiteTracker QG QFs Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Import SourceSemantics.
Lemma Yhz8 input ctxt s0 k sys s t bs args b ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->reached QG.entry_call start main sys ->reached main sys YLM s ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->forall site x,lreach YLM s site x ->QJ.entry_call x(strlit "trie_lookup")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->Ywx x t scratchStart.
Proof.
intros D start main M Sys Path G Limit site x L En Run.
pose proof(reached_trans _ _ _ _ _ _ Path(Y8 _ _ _ _ L))as Site.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys Site))as C.
destruct(Yhz4 input ctxt s0 k sys site x D Sys Site)as(bs' &nib&B&N&Bound).
rewrite(Yvm sys x _(YN _ _(proj1 M)_ _ Sys)Site),G in B;injection B as<-.
assert(Fn:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(Yh guestFn_trie_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(YfhQ(set_locals ls(dec_clock x))t v nib C N ltac:(lia)Run)as(_&Keep).
intros a A;change scratchStart with(w2n Yy)in A;exact(Keep a ltac:(lia)).
Qed.
Theorem Yhz9 input ctxt s0 k sys h rec bs pl rows n bo arr tx log builder msg fence first ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YfhT h rec ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start main M Sys Path G Limit Sites p s args b ls rt t v L Here En Run(Ms&_)Bank.
destruct(proj1(proj2(proj1 Bank)))as(base&cap&top&_&_&Ptr&Bound&_).
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Ygf,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Ms)En Fn)as ->.
pose proof(reached_child _ _ _ _ _ _(Y8 _ _ _ _ L)(Qk2.call_child _ _ _ _ _ _ _ Here En))as Enter.
refine(YfgR(set_locals ls(dec_clock s))top(w2n rec)Ms Ptr Bound _).
intros x z val Route Sp End.
pose proof(reached_trans _ _ _ _ _ _ Enter Route)as Visit.
destruct(Sites x z val top Visit Sp Bound End)as(Arena&Rest).
split;[exact Arena|].
intros q y f inputs body local sh u rv At Call Leaf Entry Body.
destruct Leaf as[Root|[Trie|[Hash| ->]]].
- exact(Rest q y f inputs body local sh u rv At Call(or_introl Root)Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_introl Trie))Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_intror Hash))Entry Body).
- intros a A;exact(Yhz8 input ctxt s0 k sys x u bs inputs body local sh rv D M Sys(reached_trans _ _ _ _ _ _ Path Visit)G Limit q y At Entry Body a(N.le_trans _ _ _(YcS s ev rec(proj1 Bank))A)).
Qed.
End QcK5.
Module QcK6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbIn QbIp QT Q2L QeY Qb1 QKZ QD2 QKm QaF Qap QbD QbOQ QaE QaV QsI Qj7 QQ Qba QgY QaJ QN Q1C SiteTracker Qaz Qbz Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Definition YhzA f:=bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "set_transient_storage").
Lemma YhzB:create_checked YhzA(Yh guestFn_op_tstore)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhzC {F}(h t o:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->qbb o ev rec h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->qbb o ev rec t.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(Yhya h t o ev rec _ r YhzA YhzB M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold YhzA in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt rv z At(Bank&Buf)En Body Flow.
pose proof(YcS x ev rec(proj1 Bank))as Floor.
destruct(Yxe guestFn_op_tstore h x z site args b ls rt rv kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
refine(YDV o x z ev rec Fr Gap _ _ Bank Buf);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt rv z At(Bank&Buf)En Body Flow.
pose proof(YcS x ev rec(proj1 Bank))as Floor.
refine(YDV o x z ev rec Fr Gap _ _ Bank Buf).
+exact(Yfh8 x z args b ls rt rv(Ydb _ _ _ _(proj1 M)At)En Body).
+assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
intros a Addr;exact(YfhC h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt rv M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Floor Addr)).
Qed.
Theorem YhzD {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->qbb s ev rec t.
Proof.
intros Ms Fr Gap St Buf R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
refine(Yhz0 s t ev rec 93 ltac:(cbn;tauto)Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh Live z r Body Flow.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycu s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
refine(YhzC h z s bs pl rows n bo arr tx log builder msg fence first ev rec kb r Mh Ready(proj1(proj1(proj1(proj1 Live))))Fr Gap _ Fit Before After _ _ _ Order Live Body Flow);now rewrite G.
Qed.
End QcK6.
Module QcK7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QhH Qb1 QaF Qap QbD Qah Qzs Qyf QaE Qj7 QcK6 QQ Qac QJ QaJ QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhzE(s:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,Yak s bs pl rows n bo arr tx log builder msg fence first/\ w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)).
Theorem YhzF input ctxt s0 k(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YaE s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->YhzE s ev rec ->qbb s ev rec t.
Proof.
intros D start Site Fetch Run St Buf Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&Before&After&J&Cap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Ykt input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
exact(YhzD s t ev rec bs pl rows n bo arr tx log builder msg fence first kb(path_mapped _ _ _ _ M Site)Fr Gap St Buf R Key ltac:(change sourceBase with 2701131776 in Lo;lia)Space Before After J Cap Sk Order Fetch Run).
Qed.
End QcK7.
Module QP3.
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
Import QdX QeY Qb1 Qan Qaa Qap Qf8 Qfp Qbc QaJ QN Qkh.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YhzG {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first,Yak s bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs.
Lemma YhzH {F}(s:state 64 F)msg bs pl rows n bo arr tx log builder other fence first:YhzG s msg ->Yd5 s bs pl rows n bo arr tx log builder other fence first ->w2n YG<=w2n bs/\ exists p rs count b ar lg tag f j,Yd5 s bs p rs count b ar tx lg tag msg f j.
Proof.
intros(b0&p&rs&count&b&ar&t0&lg&tag&f&j&R&Low)(T&Index).
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&B&V&_).
pose proof T as(_&_&_&_&_&_&_&_&_&_&_&_&G&H&_).
rewrite G in B;injection B as<-;rewrite H in V;injection V as<-.
split;[exact Low|exists p,rs,count,b,ar,lg,tag,f,j;exact(conj R Index)].
Qed.
Lemma YhzI {F}(s:state 64 F)msg:YhzG s msg ->w2n(msg+n2w 32)%w+8<=scratchStart.
Proof.
intros(_&_&_&_&_&_&_&_&_&_&first& (hp&_&_&_&_&_&Limit&_&_&_&Fit&Top&_) &_).
change(w2n hp<=scratchStart)in Limit.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Y1d {F}(a:state 64 F)ev rec x v:w2n x+8<=scratchStart ->YaE a ev rec ->memory a x=v ->cellP a ev rec x v.
Proof.
intros Low St Eq;split;[exact St|split;[|exact Eq]].
destruct St as((_&_&_&base&sp&cap&fp&top&B&_&_&_&_&Floor&_) &_).
intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;left;lia.
Qed.
Lemma YYo {F}(a:state 64 F)ev rec x:YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->w2n x+8<=scratchStart ->Yna ev rec x/\Yfq ev rec x/\cellP a ev rec x(memory a x).
Proof.
intros Fe Gap Live Low.
pose proof(YcS a ev rec Live)as Floor.
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(A:forall i,i<=232 ->x<>(ev+n2w i)%w).
{ intros i Size E;rewrite E,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split;[left;exact Low|intros i I;apply A;cbn in I;lia]|].
split;[split;[intros i I;apply A;cbn in I;lia|]|exact(Y1d a ev rec x _ Low Live eq_refl)].
intro E;rewrite E,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QP3.
Module QcK8.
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
Import QaD Qbbd QZ QT QU Qaa QaE QQ Qac QJ Qab Qm5 QlH Qs2 Qb0k QJr QaJ QWB QN Qau Qat QaT Qae Qa0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Lemma YhzJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->Yl t msg 32=Yl s msg 32.
Proof.
intros R Member Field M T Body.
destruct(YAZ s bs pl rows n bo arr tx log builder msg fence first spec tab R Member Field)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
subst tab.
destruct R as(h&_&_&_&H&_&_&_&_&FM&Top&Fit&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(Lo&Size&End).
assert(Cell:YD fence(w2n first-w2n fence)(msg+n2w 32)%w).
{ unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Body as[(key&value&K&V&Run)|Run].
- exact(Ylk s t hp row key value ret Ready Hp Hi M T K V Run fence _ _ Lo Size End(proj1(YfV _ _)Apart _ _ Own)Cell).
- apply(Ywu s t row hp ret Ready(proj1 M)T Run).
intros(x&k&Seg&C);pose proof(Apart _ _ x k Own Seg);unfold YD,YU in*;lia.
Qed.
Lemma YhzK {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value(Map:mapped start) (Layout:Yak s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ))) (Member:List.In spec tx_rows) (Field:Yl s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl s msg 32.
Proof.
intros Value Visit Run.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YEM root start s t hp log tab key value ret Ms Ptr Hi ltac:(pose proof(w2n_lt tx);lia)J Cap Tab Key Value Visit Run)as(en&last&v&stop&count&At&Eval&End&_&Te&Ke&V&Al&Span&_&Names&Domain&Byte&Frame).
assert(Stop:Yn en stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(In:Yak en bs pl rows n bo arr tx log builder msg fence first).
{ apply(YeVf s en bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Al Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
assert(Slot:Yl en tx(record_offset spec)=Word tab).
{ rewrite<-Field;unfold Yl;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(Yl(Yj t)msg 32=Yl s msg 32);rewrite End.
refine(eq_trans(YhzJ en last bs pl rows n bo arr tx log builder msg fence first spec tab v In Member Slot(path_mapped _ _ _ _ Map At)Te(or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval))))))_).
exact(proj1(YgWB s en bs pl rows n bo arr tx log builder msg fence first hp stop Layout In Ptr After Domain Byte Frame)).
Qed.
Lemma YhzL {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret(Map:mapped start) (Layout:Yak s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ))) (Member:List.In spec tx_rows) (Field:Yl s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl s msg 32.
Proof.
intros Visit Run.
destruct(YebS root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(en&last&v&Seen&Eval&End&Live&Table&Key&Old&_&hp&top&Ptr&_&_&_&_&_&Dom&Byte&Frame)].
- exact(f_equal(fun z=>fst z(msg+n2w 32)%w)Early).
- change(Yl(Yj t)msg 32=Yl s msg 32);rewrite End.
exact(eq_trans(YhzJ en last bs pl rows n bo arr tx log builder msg fence first spec tab v Live Member(eq_trans(Old _(transaction_field_fits spec Member))Field) (path_mapped _ _ _ _ Map Seen)Table(or_intror Eval)) (proj1(YgWB s en bs pl rows n bo arr tx log builder msg fence first hp top Layout Live Ptr After Dom Byte Frame))).
Qed.
End QcK8.
Module QcK9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QC5 Qbt Qbf QaB QbIo QbFi QeS QZ QT Qyx Qeu FirstDirectRows QME Qwr QwW QD2 Qaa Qap QnC QgJ QaE QaV QQ Qba Qf2 Qax QdF QJV Qk2 Qaq QJ QcK8 QaJ QN QzW SiteTracker Qaz Qbz QaT Qae QaA QanS Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Local Example journal_parameters:sget(Qk2.params(strlit "jset"))(strlit "key")=Some One/\ sget(Qk2.params(strlit "jset"))(strlit "value")=Some One/\ sget(Qk2.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhzM {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret:YeVy u args bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl u msg 32.
Proof.
intros(M&Ru&_&J&Cap&Ts&row&rest&Row& ->)Before After Hg En Run.
destruct(YeVt u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab&T&Slot).
pose proof(QzW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in*.
assert(Ms:mapped s)by(destruct M as(C&D);split;[exact C|exact D]).
pose proof(YgW u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk&Sv&Dk).
destruct Hg as[->| ->].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QME.YeVv)as ->.
destruct(So _ _ Sk)as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] &V&Shv);try discriminate Shv.
exact(YhzK _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run).
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QME.YeVw)as ->.
destruct(So _ _ Dk)as([[key]| |] &K&Sh);try discriminate Sh.
exact(YhzL _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run).
Qed.
Theorem YhzN {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t:mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->sok(params(strlit "set_transient_storage"))e ->lreach(Yh guestFn_set_transient_storage)e q u ->YJ q g args ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yah r ->Yl t msg 32=Yl u msg 32.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow.
pose proof(YeW0 e u q g args bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:YeU g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcD u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)as(ret& ->).
exact(YhzM u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret Owner Before After Kind Enter Run).
Qed.
Definition YhzO {F}(e:state 64 F)(msg:word 64):=forall u t g args ret,lreach YAC e(panLang.Call(Some(None,None))g args)u ->g=strlit "jset" \/g=strlit "jdel" ->evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl u msg 32.
Lemma YhzP {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->sok(params(strlit "set_transient_storage"))e ->YhzO e msg.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbP _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y2O _ _ _ _ _ Call))). }
exact(YhzN e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I).
Qed.
Theorem YhzQ {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->sok(params(strlit "set_transient_storage"))e ->evaluate(YAC,e)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl e msg 32.
Proof.
intros M R Before After J Cap Sk Order So Run.
set(a:=(msg+n2w 32)%w).
change(memory t a=memory e a).
pose proof(YhzP e bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&_&Hi&_&TxF&FM&MF&FH&_).
assert(Off:w2n a=w2n msg+32)by(unfold a;rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Past:w2n(YE bs)+52<=w2n a)by(destruct Order;lia).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(destruct Order;change scratchStart with 2952790016;rewrite YGa in Hi;lia).
cbn[YAC Yh guestFn_set_transient_storage body]in Run.
destruct(Yxm YAC e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(QgJ.lookup_body e _ _ _ _ _ _ _ _ C En1 YeVz)as ->.
destruct(YjU(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxm _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Ydb _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb3 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror Past)). }
rewrite<-Same.
destruct(YfhA _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey).
- pose proof(Ydb _ _ _ _ C Ln)as C2.
destruct(Yxm _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yed _ _ _ _ _ _ _ _ Yey D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(Yd8(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&_).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaG(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
pose proof(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest)as Keep.
unfold Yl in Keep;fold a in Keep;rewrite Keep.
destruct(YeTd _ _ _ _ E5)as(_&_&_&Writes).
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Ypo in D.
injection D as<-;injection E as<-;apply YeLJ;[lia|].
change(w2n h+8*4<dimword 64);rewrite YGa in Lim;change(dimword 64)with 18446744073709551616;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem YhzR {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->lreach(Yh guestFn_op_tstore)h p y ->YJ p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yah r ->Yl t msg 32=Yl y msg 32.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow.
destruct(YeW8 h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt M Rh Ev Fr Kb Fit L Here En)as(Rq&Mc&Gc).
pose proof(Ydb _ _ _ _(proj1 M)L)as C.
assert(Quiet:YeU(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret& ->).
pose proof(QzW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeW9)as ->.
exact(YhzQ _ t bs pl rows n bo arr tx log builder msg fence first ret Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run).
Qed.
End QcK9.
Module QQz.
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
Import Q6z Qfa Qbf QbZD Qtq QbO7 QbIn QbIq QbIp QZ QT QU QhH QgH QdX QeY Qb1 QKZ QD2 QKm QaF Qaa Qap QFc Qah Qzs Qyf QaE QaV Qfp QsI QcK7 QQ Qba Qzo Qbc Qac Qay QJ QgY Qab Qaj QYn Qfz Qgz QN QJ8 SiteTracker QG Qao Qkh Qaz Qbz QfP Qad.
Import QP3 QcK9 QaJ.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
  Lemma YhzS {F} main(start a out:state 64 F)ev rec op addr name body: (exists n,Ygr(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->FLOOKUP Yi name=Some([], (body,One)) ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yfq ev rec addr -> (forall h y r,reached main start body h ->Yj h=Yj a ->evaluate(body,h)=(r,y) ->Yah r ->cellP y ev rec addr(memory a addr)) ->evaluate(Yz,a)=(None,out) ->memory out addr=memory a addr.
Proof.
intros Route Lookup Site Fetch M Fe Gap Low Hand Body Call.
set(en:=Ya2 a(n2w op)).
pose proof(Yjn main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,Yj y=Yj x ->cellP x ev rec addr(memory a addr) ->cellP y ev rec addr(memory a addr)).
{ intros x y SF St;exact(cellP_data x y ev rec addr _(f_equal(@Yx _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main start en z op _ _ ret Route Lookup(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main start en z op _ _ exn Route Lookup(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(((Ez&Cz&Bz&Sz) &_) &_&Same).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ypr entry u ev rec err v[strlit "ev"]eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(_&Keep).
rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same.
Qed.
Lemma YZu {F} main(start a out:state 64 F)ev rec op addr:List.In op YDf ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yfq ev rec addr -> (forall h y r,reached main start(Yh(YuP op))h ->Yj h=Yj a ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r ->cellP y ev rec addr(memory a addr)) ->evaluate(Yz,a)=(None,out) ->memory out addr=memory a addr.
Proof.
intro Byte;exact(YhzS main start a out ev rec op addr _ _(YIc op Byte)(YIb op Byte)).
Qed.
Theorem YhzT {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->scratchStart<=w2n rec ->YaE h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->w2n kb+32<=w2n bs ->Yna ev rec addr ->cellP h ev rec addr(memory h addr) -> (w2n rec<=w2n addr \/addr=(msg+n2w 32)%w) ->cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp&_&_&_&_&_&_&BT&TF&FM&Top&FitM&_).
assert(Off:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(LowWord:w2n(msg+n2w 32)%w+8<=scratchStart)by(pose proof R as(p&_&_&_&_&_&Lim&_&_&_&Size&End&_);change(w2n p<=scratchStart)in Lim;lia).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(Y1j(Yh guestFn_op_tstore)h P Move YLJ _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YLJ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytz;intros x b ls rt o z At Current En Body Flow.
exact(YD9 _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Y8 _ _ _ _ At)) (Yb3 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(Yxe guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(YKu x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))as Stack.
destruct Mode as[A|Eq];[exact(YOS x z ev rec addr _ Fr Gap A Current Stack High)|subst addr].
assert(Away:w2n kb+32<=w2n(msg+n2w 32)%w)by lia.
exact(Y1d z ev rec _ _ LowWord Stack(eq_trans(Words(msg+n2w 32)%w(or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(YfhC h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Lo Addr)). }
pose proof(YKu x z ev rec Fr Gap(Yfh8 x z args b ls rt o(Ydb _ _ _ _(proj1 M)At)En Body)High(proj1 Current))as Stack.
destruct Mode as[A|Eq];[exact(YOS x z ev rec addr _ Fr Gap A Current Stack High)|subst addr].
exact(Y1d z ev rec _ _ LowWord Stack(eq_trans(YhzR h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow)(proj2(proj2 Current)))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhzU input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YaE s ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) -> (addr=(ev+n2w 112)%w \/addr=(msg+n2w 32)%w) ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&_&_&Lim&BFit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Ykt input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YcS s ev rec St)as Low.
assert(Cells:Yna ev rec addr/\Yfq ev rec addr/\cellP s ev rec addr(memory s addr)).
{ destruct Mode as[->| ->];[exact(Yhyh s ev rec Fr Gap St)|].
apply YYo;[exact Fr|exact Gap|exact St|].
change(w2n Yy)with scratchStart in Lim;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Cells as(Clear&Hand&Live).
refine(YZu _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycu s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:YaE h ev rec)by exact(YeG s h ev rec(f_equal(@Yx _)E)St).
rewrite<-(f_equal(@memory _ _)E:memory h=memory s).
refine(YhzT h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yx _)E)Live).
- destruct Mode as[->|Same];[left|now right].
pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YhzV input ctxt s0 k(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YaE s ev rec ->YH ev ->w2n rec+104<=w2n ev ->YhzE s ev rec ->Yl t ev 112=Yl s ev 112.
Proof.
intros D start Site Fetch Run St Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&Before&After&J&Cap).
exact(YhzU input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first _ D Site Fetch Run St Fr Gap R Before After J Cap(or_introl eq_refl)).
Qed.
End QQz.
Module QcKA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QbIr QT Qag QhH Qb1 QaF Qap QbD Qah Qa6 Qzs Qyf Qj7 QcJy QdJ QQ Qac Qdf QJ Qab Qaj QY QN Q1C QG Qaz Qbz Qs4 QQz QYn QeY QZ QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")YdE Yz=true.
Proof. vm_compute;reflexivity. Qed.
Definition storage_read_frames(s:S)(ev rec:word 64):=forall h,reached Yz s(Yh guestFn_op_sload)h ->Yj h=Yj s ->forall bs pl rows n bo arr tx log builder msg fence first a b,Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev.
Theorem YhzW input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YaE s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->storage_read_frames s ev rec ->qbb s ev rec t/\Yl t ev 112=Yl s ev 112.
Proof.
intros D start Site Fetch Run St Buf Fr Gap L Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Handler:forall h z r,reached Yz s(Yh guestFn_op_sload)h ->Yj h=Yj s ->evaluate(Yh guestFn_op_sload,h)=(r,z) ->Yah r ->qbb s ev rec z/\Yl z ev 112=Yl s ev 112).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:qbb s ev rec h)by exact(Yho s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf)).
pose proof(Ynt s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
assert(All:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u A;pose proof(reached_trans _ _ _ _ _ _ At A)as R.
destruct(Ykt input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(KeyH:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key. }
pose proof(Yhyr h z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mh Rh(proj1(proj1(proj1(proj1 Live))))Fr Gap KeyH ltac:(change sourceBase with 2701131776 in Lo;lia)Space All Order(Frames h At E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh) (conj(conj(proj1(proj1 Live))(fun addr _=>eq_refl))(proj2 Live))Body Flow)as(((Stack&Obs) &Bz) &Slot).
split;[|unfold Yl;rewrite<-(f_equal memory E:memory h=memory s);exact Slot].
refine(conj(conj Stack _)Bz).
intros addr W;rewrite(Obs addr W);exact(proj2(proj1 Live)addr W).
}
split.
- refine(Yhz0 s t ev rec 84 ltac:(cbn;tauto)Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh I z r Body Good;exact(proj1(Handler h z r At E Body Good)).
- destruct(Yhyh s ev rec Fr Gap St)as(_&Hand&_).
refine(YZu Yz s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap(YcS s ev rec St)Hand _ Run).
intros h z r At E Body Good.
destruct(Handler h z r At E Body Good)as(((Stack&Obs) &Bz) &Slot).
destruct(Yhyh z ev rec Fr Gap Stack)as(_&_&Cells).
unfold Yl in Slot;now rewrite<-Slot.
Qed.
End QcKA.
Module QcKB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QbNX QbIy QbIz QT QBS QcK4 QcK5 Qaw QeY Qb1 QaF Qah QcKA QQ Qai Qaf QJ QaU QY QN QG Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhzX lower(s:S)(ev rec:word 64):=forall h,reached Yz s(Yh guestFn_op_sload)h ->Yj h=Yj s ->YfvJ h lower.
Theorem YhzY input ctxt s0 k(s t:S)ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaE s ev rec ->YhzX lower s ev rec ->storage_read_frames s ev rec.
Proof.
intros D start U P Sys Run Time Live Cache h Body E bs pl rows n bo arr tx log builder msg fence first a b L.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs0&Ts&_).
rewrite(Yvm s h _(YN _ _(proj1 M)_ _ Sys)Body)in Bs0.
assert(EndTime:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(YfvK start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P(Cache h Body E))as Writers.
pose proof(YfhW start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ EndTime(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>YfhZ input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec Live)(Yhz7 input ctxt s0 k s x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec Live)Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yhz9 input ctxt s0 k s _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
exact Frames.
Qed.
End QcKB.
Module Qsm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QT QhH Qb1 QaF Qap Qah Qzs Qyf QdJ QQ Qac QJ Qab Qaj QN QG QcK3 QcKB QBS QbNa Qov Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Y5I(start s:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first a b,Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b/\ YPa start(Yj s)bs pl rows n bo arr tx log builder msg fence first.
Theorem YhzZ input ctxt s0 k(s t:S)ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaE s ev rec ->YH ev ->Y5I start s ev rec ->YhzX lower s ev rec.
Proof.
intros D start U P Site Run Time St Fr(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&L&Head)h At E.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Ynt s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Ykt input ctxt s0 k s _ _ D Site At)as(block&B&Sk).
rewrite(Yvm s h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(TimeS:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
refine(Yhz3 input ctxt s0 k s h lower D M Site At TimeS U P _).
refine(Yfve start h bs pl rows n bo arr tx log builder msg fence first Mh Order _).
refine(YgEg start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Mh Rh _ Fr _ ltac:(change sourceBase with 2701131776 in Lo;lia)Space Sk Order _).
- rewrite G;exact(proj1(proj1 St)).
- rewrite G;exact Key.
- rewrite E;exact Head.
Qed.
End Qsm.
Module QcKC.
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
Import QaD Qb2 QZ QT QEW QU Qeu FirstDirectRows QwW QFl Qaa Qap QQ Qba Qhl Qax QaC Qab Qbv Qs2 QaJ Qavh QN Qau Qat Qaz Qbz QIJ QaT Qae QaA.
Import QC5.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Definition Yhza(bs msg ptr:word 64):=ptr=(msg+n2w 32)%w \/ (88<=w2n ptr/\w2n ptr+8<=w2n bs).
Lemma Yhzb {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o spec tab key value ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In spec(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall ptr,Yhza bs msg ptr ->memory t ptr=memory s ptr.
Proof.
intros R Member Field M T K V Run ptr Protect.
destruct(YeEc s bs pl rows n bo arr tx log builder msg fence first o spec tab R Member Field)as(hp&row&Hp&Hi&Address&Ready&Apart&Bounds).
subst tab.
pose proof R as(h&_&_&_&H&_&_&_&_&FM&Top&Fit&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct Protect as[->|[Low High]].
2:{ assert(Older:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;do 5 right;auto. }
destruct(Bounds _ _ Older)as(Lb&Sz&HiB).
refine(Ylk s t hp row key value ret Ready Hp Hi M T K V Run(n2w 88)_ ptr Lb Sz HiB(proj1(YfV _ _)Apart _ _ Older)_).
unfold YD;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(Lo&Size&End).
assert(Cell:YD fence(w2n first-w2n fence)(msg+n2w 32)%w).
{ unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exact(Ylk s t hp row key value ret Ready Hp Hi M T K V Run fence _ _ Lo Size End(proj1(YfV _ _)Apart _ _ Own)Cell).
Qed.
Lemma Yhzc {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev v:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Ybi c ev msg ->Yaj bs tx ->Yak c bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->forall ptr,Yhza bs msg ptr ->memory t ptr=memory c ptr.
Proof.
intros M Fr Ev Sk Links Order Rx Run ptr Protect.
pose proof(proj1 M)as C.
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
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbP _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeXK x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Rx as(h&_&_&_&_&_&Hy&BsTx&TxF&FM&MF&FH&_).
pose proof Fr as(EvLo&EvHi&_);change scratchEnd with 2965299200 in EvHi.
change(w2n h<=scratchStart)in Hy.
destruct Order as(KL&KH).
assert(Lw:w2n(YE bs)+52<=w2n(ev+n2w 176)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Lm:forall i,i<=176 ->w2n(YE bs)+52<=w2n(msg+n2w i)%w)by(intros i I;rewrite Yq by(pose proof(w2n_lt first);lia);lia).
assert(Link:load_table(memory x1)ev 176=load_table(memory x1)msg 160).
{ change(memory x1)with(memory z1);unfold load_table;rewrite !U1 by(right;first[exact Lw|apply Lm;lia]);exact(proj2 Links). }
assert(Field:Yl e msg 160=Word tab)by exact(Y82 x1 _ _ tab Slot Link).
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)by exact(YgW z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Final:Yj(YcX c u1(strlit "k"))=Yj u2).
{ change(Yj u1=Yj u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
pose proof(Yhzb e u2 bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)tab _ _ v2 Re warm160 Field Me T K V Run2 ptr Protect)as Keep.
unfold Yl in*;rewrite(f_equal memory Final:memory(YcX c u1(strlit "k"))=memory u2),Keep.
destruct Protect as[->|[Lo Hi]].
- exact(U1 _(or_intror(Lm 32 ltac:(lia)))).
- apply U1;left;lia.
Qed.
Lemma Yhzd {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev v:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Ybi c ev msg ->Yaj bs tx ->Yak c bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Yl t msg 32=Yl c msg 32.
Proof.
intros M Fr Ev Sk Links Order Rx Run.
exact(Yhzc c t bs pl rows n bo arr tx log builder msg fence first ev v M Fr Ev Sk Links Order Rx Run _(or_introl eq_refl)).
Qed.
End QcKC.
Module QcKD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QD4 Qju QI5 QbUv QbaM QbUy QbUz QT Qa4 Qx5 FirstDirectRows QwW Qap QgJ QdG QdJ QQ Qba Qbe Qac Qaq QJ Qab Qaj QcKC QaJ QN SiteTracker Qaz Qbz Qad.
Import Q8D Qbhh.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem Yhze {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first -> (forall u site args,lreach opcode h site u ->YJ site(strlit "warm_storage_key")args ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\ YbV u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ exists c d,Ydk u bs pl rows n bo arr tx log builder msg fence first ev c d) /\ (forall x site args,lreach opcode h site x ->YJ site(strlit "get_storage_original")args -> (forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\ YbV x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ (forall addr,Yhw h bs addr ->Yhw x bs addr) /\site=Yqv/\Ygc h x tx msg).
Proof.
intros M Links Ev Fr Kb K88 KB Order All Ch.
set(P:=fun u:state 64 F=>(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\ FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\Ygc h u tx msg/\ YbV u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ forall addr,Yhw h bs addr ->Yhw u bs addr).
assert(Move:forall u z,Yj z=Yj u ->P u ->P z).
{ intros u z Eq(Sl&E&R&Cu&K).
split;[rewrite(f_equal(@memory 64 _)Eq:memory z=memory u);exact Sl|].
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(YhC h u z tx msg R(YgX u z tx msg Eq))|].
split;[exact(YcV u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(Yiy u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(split;[intros;reflexivity|exact(conj Ev(conj(YgX h h tx msg eq_refl)(conj Ch(fun addr A=>A))))]).
set(Q:=fun u:state 64 F=>P u/\exists c d,Ydk u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,Yj z=Yj u ->Q u ->Q z).
{ intros u z Eq(Prior&c&d&L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(Ynt u z bs pl rows n bo arr tx log builder msg fence first ev c d(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(PrefixSlab:forall(u z:state 64 F), (forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) -> ((forall ptr,~YgIn ev ptr ->memory z ptr=memory u ptr) \/Yeh u z(w2n kb)32 \/Yeh u z(w2n(YE bs))52) ->forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory z ptr=memory h ptr).
{ intros u z Prior[S|[W|W]]ptr L H;rewrite<-(Prior ptr L H).
- apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
assert(Buff:forall q u f argv bdy ls rt z v,lreach opcode h q u ->YJ q f argv ->prefix_call f=true ->QJ.entry_call u f argv bdy ls rt ->evaluate(bdy,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->P z/\(forall c d,Ydk u bs pl rows n bo arr tx log builder msg fence first ev c d ->exists c' d',Ydk z bs pl rows n bo arr tx log builder msg fence first ev c' d')).
{ intros q u f argv bdy ls rt z v Visit Call Allowed En Run(Sl&E&R&Cu&K).
destruct(YHi h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Allowed En Run E(All q u Visit))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(YgmY u z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cu Gl D B)as(Rz&_&_&Kz&Cz).
- destruct Eff as[S|W0];[left|now right].
intros ptr High;apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);lia.
- split.
+split;[exact(PrefixSlab u z Sl Eff)|].
exact(conj(eq_trans(f_equal(fun gs=>FLOOKUP gs(strlit "ev"))Gl)E) (conj(YhC h u z tx msg R Rz)(conj Cz(fun addr A=>Kz addr(K addr A))))).
+intros c d Lu.
assert(Tables:Yak z bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cz as(_&_&_&top&o&f' &w&Lay&_);exists top,o,f',w;exact Lay. }
exact(YgIo u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Calls:YlE opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ(Yj u)u eq_refl Pre)as(Pu&c&d&Lu).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as(Pz&Lz).
exact(MoveQ z(Yj z)eq_refl(conj Pz(Lz c d Lu))). }
split.
{ intros u site args At Here.
pose proof(YgIg h u Q site args(proj1 M)(MoveQ h(Yj h)eq_refl Qh)Calls At Here)as Ready.
destruct(MoveQ(Yj u)u eq_refl Ready)as((_&E&_&Cu&_) &L).
exact(conj E(conj Cu L)). }
assert(Whole:YlE opcode h P YXv).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
pose proof(Move(Yj u)u eq_refl Pre)as Pu.
unfold YXv in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- exact(Move z(Yj z)eq_refl(proj1(Buff q u f argv bdy ls rt z v Visit Call Prefix En Run Pu))).
- apply bool_decide_spec in Warm;subst f.
destruct Pu as(Sl&E&R&Cu&K).
pose proof(YgIg h u Q q argv(proj1 M)(MoveQ h(Yj h)eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ(Yj u)u eq_refl Ready)as(_&c&d&Rm& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Visit))as Mu.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yxg)as ->.
set(en:=set_locals ls(dec_clock u))in*.
destruct(YgmW en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb Mu Fr E(All q u Visit) (Yi5 u en fl ev c d eq_refl Car)L Order(YcV u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Run)as(Rz&_&_&Kz&Cz).
apply(Move z(Yj z)eq_refl).
split.
{ intros ptr Lo Hi;assert(LowPtr:88<=w2n ptr)by lia;rewrite<-(Sl ptr Lo Hi).
exact(Yhzc en z bs pl rows n bo arr tx log builder msg fence first ev v Mu Fr E(All q u Visit)L Order(YgW u en _ _ _ _ _ _ _ _ _ _ _ _ Rm eq_refl eq_refl eq_refl eq_refl)Run ptr(or_intror(conj LowPtr Hi))). }
split;[exact(eq_trans(YbU(strlit "ev")_(YbM _ 8)_ ProofBatch0097.QbaM.warm_ev en z _(proj1 Mu)Run)E)|].
refine(conj(YhC h u z tx msg R(YhC u en z tx msg(YgX u en tx msg eq_refl)Rz)) (conj Cz _)).
intros addr A;exact(Kz addr(Yiy u en bs addr eq_refl(K addr A))). }
intros x site args At Here.
destruct(YgIi h x P site args(proj1 M)(Move h(Yj h)eq_refl Initial)Whole At Here)as(End&Shape).
destruct(Move(Yj x)x eq_refl End)as(Sl&_&Rx&Cx&Kx).
exact(conj Sl(conj Cx(conj Kx(conj Shape Rx)))).
Qed.
Theorem Yhzf {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first -> (forall x site args,lreach opcode h site x ->YJ site(strlit "get_storage_original")args -> (forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\ YbV x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ (forall addr,Yhw h bs addr ->Yhw x bs addr) /\site=Yqv/\Ygc h x tx msg).
Proof.
intros M Links Ev Fr Kb K88 KB Order All Ch.
exact(proj2(Yhze h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 KB Order All Ch)).
Qed.
End QcKD.
Module QcKE.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import panLang.
Import Qag QaF QaW Qa6 Qlh Qbd Qaf QJ QbR QN QG Qhr Qaxc QZl.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Lemma Yhzg input ctxt s0 k sys ws kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->FLOOKUP(globals sys)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals sys)YeE=Some(ValWord kb) ->Ya1 start ws/\w2n kb+128<=w2n ws.
Proof.
intros D start Root Ws Key.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _ C _ _ Visit)as Cs.
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)_ st _ sys Cs(proj2 ws_pointer_after_init)From))in Ws.
split.
2:{ destruct(YfYv input ctxt s0 k st D Visit)as(key&world&Named&Other&Room).
rewrite(proj2(Yaf _ _(proj1(proj2(proj2 evm_startup_checks)))Yev st _ sys Cs eq_refl From))in Key.
rewrite Named in Key;injection Key as<-;rewrite Other in Ws;injection Ws as<-;exact Room. }
destruct(Y7S input ctxt s0 k st D Visit)as(hp&other&bs&item&_&_&_&_&_&Work& (Name&_) &_).
rewrite Ws in Name;injection Name as<-;exact Work.
Qed.
End QcKE.
Module Qd3.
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
Import Qml QcD Qju Qhe QZ QaF Qzs QbR QcKE QaR Qat QG QayT Qau Qba Qaz QJ.
Open Scope N_scope.
Local Opaque evaluate guestAst.
  Definition YuW(bs tx msg:word 64)item:=forall c k,YV item c k -> (w2n c+k<=w2n bs \/w2n(YE bs)+64<=w2n c) /\ YU tx 72 c k/\YU msg 176 c k.
  Definition Yj1 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=exists ws item,YuW bs tx msg item/\Ycm s ws bs/\Yay s ws item/\ Y7 s bs tx msg fence first(YnU ws item bs pl rows n bo arr tx log builder fence first).
Theorem Yje input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Yj1 s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->Yaj bs tx/\ exists ws item,w2n ws<=w2n bs/\Ya1 start ws/\ w2n kb+128<=w2n ws/\YuW bs tx msg item/\Ycm s ws bs/\ YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first/\ (forall b len,YoH ws item b len ->YU b len bs 80).
Proof.
intros D start Site(ws&item&Loc&Placed&Cache&Group)Kb.
pose proof Group as(hp&o&f&w&H&Al&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof Cache as(top&_&_&_&_&Name& (_&Tab) &_&Room&Ready).
destruct(Yhzg input ctxt s0 k s ws kb D Site Name Kb)as(Work&PW).
destruct(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(KeyLo&KeyHi).
assert(WS:w2n ws+40<=w2n bs).
{ pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child&Slot&End&_).
unfold Yl in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
lia. }
assert(Band:forall b len,YoH ws item b len ->w2n ws<=w2n b/\(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b)).
{ intros b len[(-> & ->)|Seg];[lia|].
pose proof(ready_segments_above s top item Ready b len Seg).
split;[lia|exact(proj1(Loc b len Seg))]. }
split;[exact(conj KeyLo KeyHi)|].
assert(Low:w2n ws<=w2n bs)by lia.
exists ws,item;refine(conj Low(conj Work(conj PW(conj Loc(conj Placed _))))).
split.
- refine(YRo s ws item kb bs pl rows n bo arr tx log builder msg fence first Cache _ _ Group).
+intros b len R;specialize(Band b len R);unfold YU;lia.
+intros b len R;specialize(Band b len R);unfold YU;lia.
- intros b len R;specialize(Band b len R);unfold YU;lia.
Qed.
End Qd3.
Module QcKF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD QbhV QD4 Qju Qbhh QbZ QbUv QbaM QbUy QbUz QbOC QT Qa4 Qx5 QwW Qap QgJ QdG QdJ QQ Qba Qac Qaq Qab QcKD QkM QN SiteTracker Qaz Qbz Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem Yhzh {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->forall x site args ls,lreach opcode h site x ->YJ site(strlit "get_storage_original")args ->Ycb h(set_locals ls(dec_clock x))bs tx msg fence first.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache x site args ls Lex Here.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\ Ycb h u bs tx msg fence first).
assert(Move:forall u z,Yj z=Yj u ->P u ->P z).
{ intros u z E(Name&R);split.
- rewrite(f_equal(@globals 64 _)E:globals z=globals u);exact Name.
- exact(Yfr h u z bs tx msg fence first R(Ya0 u z bs tx msg fence first E)). }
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
refine(Yfr h u z bs tx msg fence first Ru _).
refine(YKm u z kb bs pl rows n bo arr tx log builder msg fence first(Ru _(proj1 Links))Low Fit Order G D B _).
intros ptr Small A Z;destruct Eff as[S|[Early|Key]].
+apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);change scratchStart with(w2n Yy)in H;lia.
+exact(Early ptr A).
+exact(Key ptr Z).
- apply bool_decide_spec in Warm;subst f.
destruct(proj1(Yhze h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb Low Fit Order All Cache)u q argv Visit Call)as(_&Cu&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Visit))as Mu.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yxg)as ->.
set(en:=set_locals ls0(dec_clock u))in*.
split;[exact(eq_trans(YbU(strlit "ev")_(YbM _ 8)_ ProofBatch0097.QbaM.warm_ev en z _(proj1 Mu)Run)E)|].
destruct(proj1(YgmV en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb Mu Fr E(All q u Visit) (Yi5 u en fl ev c d eq_refl Car)L Order(YcV u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Run))as(e&t&top&rv&G&D&B&W&Me&Slot&Tr&H&Q&T&K&V&Body&Exit).
pose proof(YKm u e kb bs pl rows n bo arr tx log builder msg fence first(Ru _(proj1 Links))Low Fit Order G D B(fun ptr _ _ Z=>W ptr Z))as PreE.
refine(Yfr h u z bs tx msg fence first Ru _).
refine(Yfr u e z bs tx msg fence first PreE _).
refine(Yfr e t z bs tx msg fence first _(Ya0 t z bs tx msg fence first Exit)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 e bs tx msg fence first base X(PreE _(Ru _(proj1 Links)))RX)as Tables.
apply(Yen t bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(Yfx7 e t bs tx msg fence first d top _ _ rv Ow BsR TxR MsgR Me Tables(or_intror Slot)Tr H(or_intror Q)T K V Body)). }
destruct(YgIi h x P site args(proj1 M)(Move h(Yj h)eq_refl(conj Ev(fun _ A=>A)))Whole Lex Here)as(End&_).
exact(proj2(Move(Yj x) (set_locals ls(dec_clock x))eq_refl End)).
Qed.
End QcKF.
Module QcKG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfZ QbZ Qbag QbUf QFa QbUO QZ QU Qvo QaE QKe QHX QQ Qab QaxY QLU QaxM QGH Qat Qaxk QaxX QH6 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem Yhzi {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret:let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items in mapped s ->R s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->evaluate(YeJ5,s)=(Some(panSem.Return ret),t) ->exists en fin hp outer registry count,(YHa s ->YHa en) /\Yj en=Yj s/\mapped en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YHr en tx prior log kb address lo items hp outer registry count/\ evaluate(YrQ,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros R M Rs Before After Addr Key Table Run.
pose proof Rs as(reg& (count&Count&Cap& (hp&outer&registry&Eq&Grow&Id&Live&Ptr&Keys&Inner) &Targets&_&_&_&Cover) &Low).
subst address.
pose proof Live as(_&_&_&_&_&_&_&_& (Row&_) &Owned).
destruct(YeJ6 s t hp outer registry target ret M Row Owned Table Addr Run)as(en&fin&Frame&Exit&Loc&Body&Choice).
exists en,fin,hp,outer,registry,count;split.
{ intros Width value Read;apply Width;rewrite Loc in Read by discriminate;exact Read. }
split;[exact Frame|].
split;[change(mapped(Yj en));now rewrite Frame|].
split;[exact(Yc2 s en bs pl rows n bo arr tx prior log kb(Yo outer)builder msg fence first lo items Before After Frame Rs)|].
split;[unfold Ya;rewrite Loc by discriminate;exact Addr|].
split;[unfold Ya;rewrite Loc by discriminate;exact Key|].
split;[unfold Ya;rewrite Loc by discriminate;exact Table|].
split;[|exact(conj Body Exit)].
unfold YHr.
assert(J:Yuc s log(w2n count)(Yx1 s tx(Yo outer)registry)).
{ intros i I;destruct(Targets i I)as(tab&key&old&A&B&C&T).
exists tab,key,old;refine(conj A(conj B(conj C _))).
destruct T as[T|[T|T]];[now left|right;now left|right;right;exact(proj2(Eq tab)T)]. }
refine(conj _(conj Grow(conj eq_refl(conj _(conj _(conj _(conj _(conj _(conj _(conj _ Choice)))))))))).
- rewrite(f_equal(@globals 64 _)Frame:globals en=globals s);exact Count.
- exact(YeJl s en tx hp log kb outer registry Frame Live).
- change(Yuc(Yj en)log(w2n count)(Yx1(Yj en)tx(Yo outer)registry));rewrite Frame;exact J.
- change(Yzi(Yj en)log(w2n count)outer registry);rewrite Frame;exact Ptr.
- change(Ymi(Yj en)log(w2n count)hp outer);rewrite Frame;exact Keys.
- change(Y0b(Yj en)tx log(w2n count)hp registry);rewrite Frame;exact Inner.
- intros p H;exact(Low p(proj1(Eq p)H)).
- intros p H;exact(Cover p(proj1(Eq p)H)).
Qed.
Theorem Yhzj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret:mapped s ->YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (Yci s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeJ5,s)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl s msg 32.
Proof.
intros M R B L A Addr Key Table Pos Run.
destruct(Yhzi s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
assert(Keep:Yl fin msg 32=Yl en msg 32).
{ refine(proj1(proj2(YgUi en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret Me Re Selected B L A Ad K T _ Update))).
destruct Pos as[Created|Pos];[left|now right].
exact(Yca s en bs tx msg fence first target(Ya0 s en bs tx msg fence first Entry)Created). }
unfold Yl in*;rewrite(f_equal memory Exit:memory t=memory fin),Keep,(f_equal memory Entry:memory en=memory s);reflexivity.
Qed.
End QcKG.
Module QcKH.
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
Import QfZ Qbaf QbZ Qc8w QZ QU Qvo QaE QQ QcF QcKG QaR Qau Qat QaxX QaT QbE Qa0 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem Yhzk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X:mapped s ->YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (Yci s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeJ5,s)=(Some(panSem.Return ret),t) ->Y7 s bs tx msg fence first X -> (forall q,List.In q items ->Yau X q) ->forall base len watch,X base len ->w2n msg+176<=w2n base ->YD base len watch ->memory t watch=memory s watch.
Proof.
intros M R B A Addr Key Table Pos Run RX Away base len watch Own High Cell.
destruct(Yhzi s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
refine(YhZI en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X(Ya0 s en bs tx msg fence first Entry X RX)Away Me Re Selected Ad K T _ Update base len watch Own _ Cell).
2:{ destruct RX as(_&_&_&_&_&_&_&_&TF&FM&_);right;lia. }
intro Miss.
destruct Selected as(_&_&_&Live&_).
pose proof Live as(_&Slot&_&_&H&_&_&_& (Ro&_) &_).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YgUg en bs tx msg fence first hp outer target(Yca s en bs tx msg fence first target(Ya0 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya0 s en bs tx msg fence first Entry X RX)as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_).
set(active:=(old++fresh)++warm)in*.
assert(Width:Yaw outer=20).
{ destruct(Ybv _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yo outer=Yo q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yl en tx 32=Word(Yo q))in Sq;congruence).
rewrite(Yba en hp top outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End QcKH.
Module QcKI.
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
Import QfZ Qc8u QGR QbZ QFa QbUO QT QU FirstDirectRows Qan Qvo Qah QaE QQ QbF QtJ Qnz QbA4 Qac Qai QJ Qec Qab QcKH QY QaJ QaR QN Qau Qat QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Definition Yhzl {F}(s:state 64 F)msg watch:=exists bs pl rows n bo arr tx log builder fence first target kb X base len,Y7 s bs tx msg fence first X/\X base len/\w2n msg+176<=w2n base/\YD base len watch/\ Yak s bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs/\w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ Ya s(strlit "addr")target/\Ya s(strlit "key")kb/\ ((Yci s bs tx msg fence first target/\Yb0 s bs tx) \/ (account_key_phase true s tx target/\Yfv s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))) /\ forall account after v,reached body s(Yh guestFn_get_account_optional)account ->Yj account=Yj s ->Ya account(strlit "addr")target ->evaluate(Yh guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->exists prior address lo items,(forall q,List.In q items ->Yau X q) /\ YbN after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Theorem Yhzm input ctxt s0 k lower s t msg watch ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yhzl s msg watch ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->memory t watch=memory s watch.
Proof.
intros D start Visit U P(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&target&kb&X&base&len&RT&Own&High&Cell&Tables&Sponge&B&L&Addr&Key&Route&Post)Run Time.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgHo s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
destruct(Post account after v At Entry Arg Read)as(prior&address&lo&items&Away&Ra).
pose proof(YgW s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
assert(Both:Ymb account after bs tx msg fence first(fun _ _=>True) /\ (Yci en bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Yca s account bs tx msg fence first target(Ya0 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YlJ account bs tx msg fence first target Ca(Yek s account bs tx Entry Ix))as(Kp&Kb).
pose proof(YhZF(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Kp Kb Arg Ta)as Pass.
split;[exact Pass|left].
apply(Yca after en bs tx msg fence first target(Ya0 after en bs tx msg fence first Frame)).
exact(Yca account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split;[|right;exact Pos].
exact(YhZE(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target(account_key_phase_frame true s account tx target Entry Phase) (Yi7 s account bs target Entry Block)Arg Ta). }
destruct Both as(Pass&Pos).
destruct(Pass X(Ya0 s account _ _ _ _ _ Entry X RT))as(RaX&Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
pose proof(Yc2 after en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Frame Ra)as Re.
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory account=memory s), <-(Keep base len watch Own I High Cell),<-(f_equal(@memory _ _)Frame:memory en=memory after).
exact(Yhzk en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X Me Re B L Ad K Ox Pos Tail(Ya0 after en _ _ _ _ _ Frame X RaX)Away base len watch Own High Cell).
Qed.
End QcKI.
Module QcKJ.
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
Import QaD QZ QT Q9Y QU Qaa QaE QiN QQ Qac QJ Qab Qb3h Qm5 QlH Qs2 Qb0k QaJ QaR QN Qau Qat QaT Qae QbE Qa0 Qad Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Definition packet_word {F}(s:state 64 F)bs tx msg fence first addr:=exists owns b len,Y7 s bs tx msg fence first owns/\ owns b len/\w2n msg+176<=w2n b/\YD b len addr.
  Definition journal_word {F}(s:state 64 F)bs tx log msg fence first addr:=exists owns b len,Y7 s bs tx msg fence first owns/\ owns b len/\(w2n msg+176<=w2n b \/ (w2n(YE bs)+64<=w2n b/\YU log YP b len)) /\ YD b len addr.
Lemma packet_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop addr:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->YUo s t hp stop log ->journal_word s bs tx log msg fence first addr ->journal_word t bs tx log msg fence first addr/\memory t addr=memory s addr.
Proof.
intros R Hp Ht Al Span Before After Bs Ts Dom Byte W(owns&b&len&Rt&O&L&Cell).
pose proof(YrV s bs tx msg fence first owns _ Rt R)as Both.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
split.
- exists(fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k),b,len;split.
+exact(YZm s t bs tx msg fence first hp stop _ log Both Hp Ht Al Span Before After(or_intror Reg)Bs Ts Dom Byte(fun a K A=>W a(or_introl K)A)).
+exact(conj(or_introl O)(conj L Cell)).
- destruct Rt as(h&_&_&_&H&_&_&_&Gap&Fm&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj2(proj2(Bounds b len O)))as End.
unfold YD in Cell;apply W;[left;lia|].
destruct L as[L|(_& [A|A])];lia.
Qed.
Lemma packet_table_update {F}(s t:state 64 F)bs tx log msg fence first spec tab ret addr:journal_word s bs tx log msg fence first addr ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->memory t addr=memory s addr.
Proof.
intros(owns&base&len&R&Own&Above&Cell)Member Field M T Body.
pose proof R as(hp&old&fresh&warm&Hp&_&Hi&_&_&_&_&_&_&_&_&Tx&_&Group&_&Bounds).
destruct(Ybv s tx tx_rows fresh spec Tx Member)as(pre&row&post&Rows&Binding).
pose proof Binding as((_&Actual) &_&_).
rewrite Field in Actual;injection Actual as Address;subst tab.
assert(Found:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
destruct(proj1 Group row Found)as(Ready&Apart).
destruct(Bounds _ _ Own)as(Lo&Size&End).
destruct Body as[(key&value&K&V&Run)|Run].
- exact(Ylk s t hp row key value ret Ready Hp Hi M T K V Run base _ _ Lo Size End(proj1(YfV _ _)Apart _ _ Own)Cell).
- apply(Ywu s t row hp ret Ready(proj1 M)T Run).
intros(x&k&Seg&C);pose proof(Apart _ _ x k Own Seg);unfold YD,YU in*;lia.
Qed.
Lemma packet_jset {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value addr(Map:mapped start) (Layout:Yak s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ))) (Member:List.In spec tx_rows) (Field:Yl s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Value Visit Run Item.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YEM root start s t hp log tab key value ret Ms Ptr Hi ltac:(pose proof(w2n_lt tx);lia)J Cap Tab Key Value Visit Run)as(en&last&v&stop&count&At&Eval&End&_&Te&Ke&V&Al&Span&_&Names&Domain&Byte&Frame).
assert(Stop:Yn en stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp stop addr Tables Ptr Stop Al Span Before After ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)Domain Byte Frame Item)as(Next&Keep).
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
assert(Slot:Yl en tx(record_offset spec)=Word tab).
{ rewrite<-Field;unfold Yl;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yj t)addr=memory s addr);rewrite End.
exact(eq_trans(packet_table_update en last bs tx log msg fence first spec tab v addr Next Member Slot(path_mapped _ _ _ _ Map At)Te(or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval))))))Keep).
Qed.
Lemma packet_jdel {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret addr(Map:mapped start) (Layout:Yak s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ))) (Member:List.In spec tx_rows) (Field:Yl s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Visit Run Item.
destruct(YebS root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(en&last&v&Seen&Eval&End&Live&Table&Key&Old&_&hp&top&Ptr&Stop&Al&Span&Bs&Ts&Dom&Byte&Frame)].
- exact(f_equal(fun z=>fst z addr)Early).
- change(memory(Yj t)addr=memory s addr);rewrite End.
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp top addr Layout Ptr Stop Al Span Before After Bs Ts Dom Byte Frame Item)as(Next&Keep).
exact(eq_trans(packet_table_update en last bs tx log msg fence first spec tab v addr Next Member(eq_trans(Old _(transaction_field_fits spec Member))Field) (path_mapped _ _ _ _ Map Seen)Table(or_intror Eval))Keep).
Qed.
End QcKJ.
Module QcKK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qa9 Qap Qhl.
Import QaD Qbf QbFk Qbm QZ QT QU Qjy FirstDirectRows Qb9v QCJ QwW Qaa QgJ QQ Qkm Qk2 Qaq QJ Qaj Qpl Qs2 QjJ Qbh QaJ QN Qau Qat QsA QzW SiteTracker QaT Qae QgM QbE Qad.
Import QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Definition Yhzn {F}(s:state 64 F)(watch:word 64):=exists hp bs q,Yn s hp/\w2n hp<=w2n Yy/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ Yl s bs 72=Word(Yo q) /\table_stride q=24/\ (exists base len,88<=w2n base/\24<=len/\w2n base+len<=w2n hp/\ YD base len watch/\ YoY base len(Yo q) (array_keys(table_arrays_at q)) (array_nodes(table_arrays_at q)) (array_order(table_arrays_at q)) (Yde(table_arrays_at q)) (table_stride q)) /\ Ybl s hp q.
Definition Yhzo {F}(s:state 64 F)bs tx msg fence first addr:=exists owns base len,Y7 s bs tx msg fence first owns/\ owns bs 80/\owns base len/\YD base len addr.
Lemma Yhzp {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yhzo s bs tx msg fence first(msg+n2w 32)%w.
Proof.
intros R;pose proof R as(hp&_&_&_&_&_&_&_&_&FM&MF&FH&_).
exists(YS bs pl rows n bo arr tx log builder fence first),fence,(w2n first-w2n fence).
split;[exact R|split;[left;left;left;auto|split;[right;auto|]]].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Yhzq {F}(s t:state 64 F)bs tx msg fence first tab key value ret addr:Yhzo s bs tx msg fence first addr ->Yl s tx 24=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yhzn t addr/\memory t addr=memory s addr.
Proof.
intros(owns&firstB&sizeB& (hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds) &Block&Region&AtAddr)Slot M T K V Run.
destruct(Ybv _ _ _ _ YaL Bl ltac:(apply in_or_app;right;now left))as(xs&q&ys&Eq& (_&Field) &_&Str).
destruct(Ybv _ _ _ _(Build_record_table 24 52 56 32)Tx ltac:(right;right;now left))as(us&r&vs&Er& (_&Cell) &_).
change(Yl s tx 24=Word(Yo r))in Cell;rewrite Cell in Slot;injection Slot as<-.
change(Yl s bs 72=Word(Yo q))in Field.
assert(Iq:List.In q old)by(rewrite Eq;apply in_elt).
assert(Ir:List.In r fresh)by(rewrite Er;apply in_elt).
assert(Ne:Yo r<>Yo q).
{ intros E;rewrite Er,!map_app in ND;cbn[map]in ND.
rewrite<-!app_assoc in ND.
rewrite app_assoc in ND.
apply(List.NoDup_remove_2 _ _ _ ND).
rewrite E;apply in_or_app;left;apply in_or_app;left;apply in_map;exact Iq. }
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now right).
destruct(Items r R)as(Ready&Apart).
destruct(Items q Q)as((Low&Width&Wide&Rep) &Clear).
destruct(YqA s t hp ret M H Al Lim Run)as(Keys&stop&P&_&Grow&Cap).
pose proof(Ylk s t hp r key value ret Ready H Lim M T K V Run)as Keep.
destruct(Bounds _ _ Region)as(LoB&SzB&EndB).
split.
2:{ exact(Keep firstB sizeB addr LoB SzB EndB(proj1(YfV _ _)Apart _ _ Region)AtAddr). }
exists stop,bs,q;split;[exact P|split;[exact Cap|]].
split;[rewrite(Keys _(or_introl eq_refl:List.In(strlit "bs")Yx7));exact Bs|].
split.
- destruct(Bounds _ _ Block)as(A&B&C).
unfold Yl in*;rewrite(Keep bs 80 _ A B C(proj1(YfV _ _)Apart bs 80 Block));[exact Field|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Str|split].
{ exists firstB,sizeB;split;[exact LoB|split;[exact SzB|split;[lia|exact(conj AtAddr(proj1(YfV _ _)Clear _ _ Region))]]]. }
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Ymt s t hp stop _ _ _ 3 _ Rep Grow Width Str D B _).
intros base len cell Seg C.
destruct(YcE s hp _ _ _ _ Rep Low Wide base len Seg)as(L&Len&Top).
exact(Keep base len cell L Len Top(proj1(YfV _ _)(Pairs r q R Q Ne)base len Seg)C).
Qed.
Local Example receipt_mark_shapes:sget(Qk2.params(strlit "htab_set"))(strlit "key")=Some One/\ sget(Qk2.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yhzr {F} {watch:word 64}(s t:state 64 F):Yhzn s watch ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yhzn t watch.
Proof.
intros(hp&bs&q&H&L&B&G&Str&Region&Low&Width&Wide&Rep)Mem Gl D End.
exists hp,bs,q;unfold Yn,Yl in*;rewrite Mem,Gl.
split;[exact H|split;[exact L|split;[exact B|split;[exact G|split;[exact Str|split;[exact Region|]]]]]].
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Ymt s t hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str D End _).
intros;now rewrite Mem.
Qed.
Lemma Yhzs {F}(x z:state 64 F)bs tx msg fence first addr:mapped x ->Yhzo x bs tx msg fence first addr ->evaluate(Yf43,x)=(None,z) ->Yhzn z addr/\memory z addr=memory x addr.
Proof.
intros M R Run.
pose proof R as(owns&base&len&RT&Block&Region&Cell).
pose proof RT as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(call_none _ _ x z Run)as(b&ls&rt&v&y&En&Body& ->).
destruct(YeWC x _(strlit "ts")tx 24 _ b ls rt(proj1 M)(or_introl eq_refl)Ts En)as(tab&T&Slot).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QwW.YeXI)as ->.
pose proof(QzW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 receipt_mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 receipt_mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
set(en:=set_locals ls(dec_clock x)).
assert(Re:Yhzo en bs tx msg fence first addr).
{ exists owns,base,len;exact(conj(Ya0 x en bs tx msg fence first eq_refl owns RT) (conj Block(conj Region Cell))). }
destruct(Yhzq en y bs tx msg fence first tab key value v addr Re Slot M T K V Body)as(State&Keep).
split;[exact(Yhzr y(set_locals(locals x)y)State eq_refl eq_refl eq_refl eq_refl)|exact Keep].
Qed.
Lemma Yhzt {F} {watch:word 64}(x z:state 64 F)v:mapped x ->Yhzn x watch ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return v),z) ->memory z watch=memory x watch.
Proof.
intros M(hp&bs&q&H&L&Bs&Cell&Str& (base&len&Lo&Sz&Top&Own&Clear) &Ready)Run.
cbn[Yh guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Mark&End).
rewrite(proj1(YeXJ _ _ _ _ End)).
destruct(call_none _ _ x mid Mark)as(b&ls&rt&rv&y&En&Body& ->).
destruct(YeWC x _(strlit "bs")bs 72 _ b ls rt(proj1 M)(or_introl eq_refl)Bs En)as(tab&T&Slot).
rewrite Cell in Slot;injection Slot as<-.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QwW.YeXI)as ->.
pose proof(QzW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 receipt_mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 receipt_mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
destruct Ready as(Low&Width&Wide&Rep).
assert(R:Ybl(set_locals ls(dec_clock x))hp q).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Ymt x(set_locals ls(dec_clock x))hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str eq_refl eq_refl _).
intros;reflexivity. }
exact(Ylk(set_locals ls(dec_clock x))y hp q key value rv R H L M T K V Body base len _ Lo Sz Top Clear Own).
Qed.
Lemma Yhzu {F} {watch:word 64}(x y:state 64 F)p:code x=Yi ->Yhzn x watch ->YmY(arithmetic_reader 8)p=true ->evaluate(p,x)=(None,y) ->code y=Yi/\Yhzn y watch.
Proof.
intros C Ready Check Run.
pose proof(YgH _(Yb3 8)p Check x y None C Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
exact(Yhzr x y Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.
Lemma Yhzv {F} {watch:word 64}(x y:state 64 F)dst args:code x=Yi ->Yhzn x watch ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "stor_lookup")args,x)=(None,y) ->code y=Yi/\Yhzn y watch.
Proof.
intros C Ready Run.
destruct(YqI _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&A&L&E& ->).
rewrite C in L.
pose proof(Yb3 8(strlit "stor_lookup")ltac:(vm_compute;reflexivity)vs pc ls sh L(set_locals ls(dec_clock x))u _ C E)as Eq.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
exact(Yhzr x(set_var dst v(set_locals(locals x)u))Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.
Lemma Yhzw {F}(u y:state 64 F)addr p args:code u=Yi ->Yhzn u addr ->lreach YDz u p y ->YJ p(strlit "record_pre_state_read")args ->Yhzn y addr.
Proof.
intros Cu U L Here;cbn[YDz Ygf Yh guestFn_get_storage body]in L.
apply Yfy in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Body2&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
destruct(FirstDirectRows.reader_entry u z2(strlit "stor_lookup")_ _ _ _ _ Cu ltac:(vm_compute;reflexivity)En2 Body2)as(Me&Gl&D&B&C).
set(x2:=set_var(strlit "v")v2(set_locals(locals u)z2))in L.
pose proof(Yhzr u x2 U Me Gl D B)as U2.
change(code x2=Yi)in C.
do 3(apply YdW in L;destruct L as[[E0 _]|[L|(next&Run&L)]]; [rewrite E0 in Here;contradiction|exfalso;eapply Yjh;[|exact L|exact Here];vm_compute;reflexivity|match type of Run with evaluate(panLang.Call _ _ _,_)=_=>destruct(Yhzv _ _ _ _ C U2 Run)as(C' &U') |evaluate(?prog,_)=_=>destruct(Yhzu _ _ prog C U2 ltac:(vm_compute;reflexivity)Run)as(C' &U')end;clear C U2 Run;rename C' into C,U' into U2;clear x2;rename next into x2]).
destruct(YeWE _ _ _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity))as(-> &_).
exact U2.
Qed.
End QcKK.
Module QcKL.
Import QaD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qwr SiteTracker Qaq QdF Qf2 Qaz Qbz Qba Qk2 QJ QT QQ QaJ QaT QN.
Import QbhV QbZ QcKJ Qau Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import QwW.
Import ListNotations.
Import QbFi Qac Qeu QgJ FirstDirectRows Qap Qas.
Import Qaj QbCY Qdx Qbf.
Import QcKK QbFk QZ QEW Qab Qaa.
Definition Yhzx {F}(s:state 64 F)(watch:word 64):=forall site x args b ls rt z v,lreach Ygf s site x ->YJ site(strlit "ws_get_storage")args ->QJ.entry_call x(strlit "ws_get_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z watch=memory x watch.
Definition Yhzy {F}(s:state 64 F)(msg:word 64):=Yhzx s(msg+n2w 32)%w.
Lemma storage_suffix_word {F}(s mid last:state 64 F)watch ret:mapped s ->Yhzn mid watch ->Yhzx s watch ->lreach Ygf s YDz mid ->evaluate(YDz,mid)=(Some(panSem.Return ret),last) ->memory last watch=memory mid watch.
Proof.
intros M State World Reach Run.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Reach))as Mm.
set(P:=fun x:state 64 F=>memory x watch=memory mid watch).
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y D _ _ H;unfold P;rewrite(f_equal fst D:memory y=memory x);exact H. }
refine(YfIB YDz mid P Same YfZC _ Mm storage_read_checked _ last eq_refl Run Logic.I).
intros site f args Allowed Here x b ls rt r z At H En Body Flow.
assert(Full:lreach Ygf s site x).
{ clear -Reach At;induction At;[exact Reach|eapply lrs;eassumption]. }
pose proof(Ydb _ _ _ _(proj1 M)Full)as C.
unfold YfZC in Allowed.
assert(Cases:arithmetic_reader 8 f=true \/YfZB f).
{ apply orb_true_iff in Allowed as[A|A];[apply orb_true_iff in A as[A|A];[now left|right;left]|right;right];now apply bool_decide_spec in A. }
unfold P in H|-*;rewrite<-H.
destruct Cases as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- assert(Quiet:YeU f=true)by(destruct Writer as[->| ->];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Writer as[->| ->];[|exact(World site x args b ls rt z v Full Here En Body)].
pose proof(Yhzw mid x watch site args(proj1 Mm)State At Here)as Q.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Full))as Mx.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Fn)as ->.
exact(Yhzt(set_locals ls(dec_clock x))z v Mx(Yhzr x(set_locals ls(dec_clock x))Q eq_refl eq_refl eq_refl eq_refl)Body).
Qed.
Theorem storage_read_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first watch ret:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n(YE bs)+52<=w2n watch -> (forall x,Yak x bs pl rows n bo arr tx log builder msg fence first ->globals x=globals s ->memaddrs x=memaddrs s ->be x=be s ->Yeh s x(w2n(YE bs))52 ->Yhzo x bs tx msg fence first watch) ->Yhzx s watch ->evaluate(Ygf,s)=(Some(panSem.Return ret),t) ->memory t watch=memory s watch.
Proof.
intros M R Sk Order Above Arm World Run.
pose proof R as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt hp);lia).
cbn[Ygf Yh guestFn_get_storage body]in Run.
destruct(Yxm _ s s t _ _ _ _ _ ret(lr0 _ _)Run)as(b&ls&rt&v&z&last&En&Body&L&Post& ->).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En YCn)as ->.
pose proof(YgW s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(YIL(set_locals ls(dec_clock s))z bs pl rows n bo arr tx log builder msg fence first v(proj1 M)Sk Order Rc Body)as Rz.
destruct(YjU(set_locals ls(dec_clock s))z _ v(proj1 M)Sk Fit Body)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in*.
pose proof(YgW z x _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl)as Rx.
assert(Mx:mapped x)by exact(YI _ _ _ _ Body M).
destruct(seq_call_ret _ _ _ _ _ _ Post)as(mid&Mark&End).
destruct(Yhzs x mid bs tx msg fence first watch Mx(Arm x Rx G D B Words)Mark)as(State&Keep).
refine(eq_trans(storage_suffix_word s mid last watch ret M State World(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))End)(eq_trans Keep _)).
exact(Words watch(or_intror Above)).
Qed.
Theorem Yhzz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->Yhzy s msg ->evaluate(Ygf,s)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl s msg 32.
Proof.
intros M R Sk Order World Run.
pose proof R as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
refine(storage_read_word s t bs pl rows n bo arr tx log builder msg fence first(msg+n2w 32)%w ret M R Sk Order _ _ World Run).
- rewrite Yq by(pose proof(w2n_lt hp);lia);destruct Order;lia.
- intros x Rx _ _ _ _;exact(Yhzp x _ _ _ _ _ _ _ _ _ _ _ _ Rx).
Qed.
Theorem Yi00 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first watch ret:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->216<=w2n bs ->packet_word s bs tx msg fence first watch ->Yhzx s watch ->evaluate(Ygf,s)=(Some(panSem.Return ret),t) ->memory t watch=memory s watch.
Proof.
intros M R Sk Order Floor(owns&base&len&RT&Own&High&Cell)World Run.
refine(storage_read_word s t bs pl rows n bo arr tx log builder msg fence first watch ret M R Sk Order _ _ World Run).
- destruct R as(hp&_&_&_&_&_&_&_&TF&FM&_).
destruct Order;unfold YD in Cell;lia.
- intros x Rx G D B W.
pose proof(YKm s x(n2w 88)bs pl rows n bo arr tx log builder msg fence first R(N.le_refl 88)Floor Order G D B(fun p _ _ H=>W p H)owns RT)as RTx.
set(base_regions:=YS bs pl rows n bo arr tx log builder fence first).
exists(fun p n=>base_regions p n \/owns p n),base,len.
split;[exact(Yi6 x bs tx msg fence first base_regions owns Rx RTx)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
Qed.
End QcKL.
Module QcKM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qael QasT QT Qag QayZ QcK3 Qaw Qan QaF Qah QaQ QAl QQ Qc1 Qac Qai Q6S Qaf QgV QJ QbR Qs2 QY QkH QN Qau Qat QG QasN QasS QasV QbIZ QasM QasR QdC Qn1 Qae Qad Qcr Qjp Qef.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Abbreviation body:=Ycy.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Example suffix_keeps_nibble:keeps_key YaF YsS body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi01 input ctxt s0 k sys s entry t rv nib cap a lower regions:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s cap ->w2n cap<=w2n Yy ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n YG<=w2n a ->w2n nib+64<=w2n a -> (exists b n,regions b n/\YD b n a/\88<=w2n b/\24<=n/\w2n b+n<=w2n cap) ->YFT s regions ->reached body s YuV entry ->evaluate(YuV,entry)=(Some(panSem.Return rv),t) ->lower<=clock(snd(evaluate(body,s))) ->memory t a=memory entry a.
Proof.
intros D start Sys At U P H Hi Nib Floor Low(b&n&Region&Cell&BL&Size&Top)Sites Enter Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(YN _ _(proj1 M)_ _ Root)as C;pose proof Cell as[Lo End].
refine(YdJJ body s(Yjx a(memory entry a))Ye5V 14 YuV C _ ltac:(vm_compute;reflexivity)entry t rv Enter Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory entry a);change(memory en a=memory entry a)in Earlier;rewrite<-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(Yxt _ _ _ _ Here)as Time.
unfold Ye5V in Q;apply existsb_exists in Q;destruct Q as(fn&In&Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ye5U s en C Here)as(cache&tab&key&value&Origin&Read&T&K&V).
destruct(Sites cache en tab Origin Read Here T)as(hp&row&Ptr& <- &Ready&Sep).
destruct(Yqf YbkB body s en setter(w2n cap)setter_floor_checked C storage_suffix_tracks_floor(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(h&Bound&Grow&Limit).
rewrite Ptr in Bound;injection Bound as<-.
exact(Ylk en z hp row key value val Ready Ptr Limit(path_mapped _ _ _ _ M All)T K V Done b n a BL Size ltac:(lia) (proj1(YfV _ _)Sep b n Region)Cell).
- lookup_merge_table_body Look(Yh guestFn_decode_account_from_leaf).
exact(Ye5D start s en z cap a lower val M Base Root U P(YXh _ _ _ k D)H Hi ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(Ye5C en z nib a val(YN _ _ C _ _ Here)K Low Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(Ye5M start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_decode_witness_to_mpt).
exact(Ye5A start s en z cap a lower val M Base Root U P H Hi ltac:(lia)ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(Ye5B start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
Theorem Yi02 input ctxt s0 k sys s hp ws item lower X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s hp ->w2n hp<=w2n Yy ->Ya1 start ws ->YbY s hp ws item ->Yau X item ->lower<=clock(snd(evaluate(Ycy,s))) ->YFT s X.
Proof.
intros D start Sys At U Pair H Limit Work Ready Apart Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YeMm start s X lower M(Yaa _ _ _ D)U Pair Root Cut(path_mapped _ _ _ _ M Root)_).
intros cache Path.
destruct(Yhz2 input ctxt s0 k sys s cache hp lower ws item D Sys At U Pair Work H Limit Ready Cut Path)as(h&P&C).
exists ws,(Yo item);split;[pose proof(proj1 Work);change(w2n YG)with 2701132496 in*;unfold sourceBase;lia|].
exists h,item;auto.
Qed.
End QcKM.
Module QcKN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbNa QbFk QO1 Qca QCJ Qan QaF Qaa QgJ Qai Q6S Qaf Qaq QJ QaU QbR QcKL QcKM QY QN Qau Qat SiteTracker QG QbIZ Qae Qad Qcr.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import list.
Import ListNotations.
Local Opaque evaluate.
Local Example world_unique:List.filter world_mark(subs Ygf)=[Ycy].
Proof. vm_compute;reflexivity. Qed.
Definition Yi03(msg b:word 64)(n:N):=b=msg/\n=176.
Definition Yi04 {F}(start s:state 64 F)(msg:word 64):=exists ws item hp,Ya1 start ws/\ Yn s hp/\w2n hp<=w2n Yy/\YbY s hp ws item/\ w2n ws<=w2n msg/\w2n msg+176<=w2n hp/\Yau(Yi03 msg)item.
Import QbFi QbJ2.
Definition Yi05(base:word 64)(len:N)(b:word 64)(n:N):=b=base/\n=len.
Definition watched_cache {F}(start s:state 64 F)base len watch:=YD base len watch/\24<=len/\ exists ws item hp,Ya1 start ws/\ Yn s hp/\w2n hp<=w2n Yy/\YbY s hp ws item/\ w2n ws<=w2n base/\w2n base+len<=w2n hp/\Yau(Yi05 base len)item.
Lemma Yi06 {F}(start x:state 64 F)msg:Yi04 start x msg ->watched_cache start x msg 176(msg+n2w 32)%w.
Proof.
intros R;split;[|split;[lia|exact R]].
destruct R as(ws&item&hp&_&_&_&_&_&Top&_).
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ycy x ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->watched_cache start x base len watch ->QJ.entry_call x(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")]b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache En Run.
pose proof(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Sys Here))as C.
assert(Fn:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YuV,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached Ycy x YuV(set_locals ls(dec_clock x))).
{
eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact En]. }
destruct Cache as(Cell&Size&ws&item&hp&Work&H&Hi&Ready&Lo&Top&Apart).
pose proof Work as(Floor&_&_&nib&K&Nk).
pose proof(Y22 input ctxt s0 k sys _ _ D Sys Here)as Key.
assert(Time:lower<=clock(snd(evaluate(Ycy,x))))by exact(N.le_trans _ _ _ Cut(YaP _ _ _ _ Here)).
pose proof(w2n_lt hp)as Bound.
pose proof Cell as[A B].
refine(Yi01 input ctxt s0 k sys x(set_locals ls(dec_clock x))z v nib hp watch lower(Yi05 base len)D Sys Here U P H Hi(eq_trans Key K)ltac:(lia)ltac:(lia)_ _ Enter Run Time).
- exists base,len;change(w2n YG)with 2701132496 in Floor.
split;[split;reflexivity|];split;[exact Cell|];split;[lia|exact(conj Size Top)].
- exact(Yi02 input ctxt s0 k sys x hp ws item lower _ D Sys Here U P H Hi Work Ready Apart Time).
Qed.
Theorem dispatch_cache_suffix input ctxt s0 k lower sys x base len watch t val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ycy x ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->watched_cache start x base len watch ->evaluate(Ycy,x)=(Some(panSem.Return val),t) ->memory t watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache Run.
change(evaluate(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage") [Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))),x)=(Some(panSem.Return val),t))in Run.
destruct(Yxm _ x x t _ _ _ _ _ val(lr0 _ _)Run)as(b&ls&rt&v&z&last&En&Body&_&End& ->).
change(memory last watch=memory x watch).
rewrite(proj2(ret_var _ _ _ _ End)).
exact(dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v D Sys Here U P Cut Cache En Body).
Qed.
Theorem dispatch_world_word input ctxt s0 k lower sys s base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ygf s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) -> (forall x,lreach Ygf s Ycy x ->watched_cache start x base len watch) ->Yhzx s watch.
Proof.
intros D start Sys At U P Cut Cache p x args b ls rt z v L Call En Run.
assert(Site:p=Ycy).
{ assert(In:List.In p(List.filter world_mark(subs Ygf))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ L)|].
unfold world_mark;destruct p;cbn[YJ YNX]in Call|-*;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity. }
rewrite world_unique in In;destruct In as[<-|[]];reflexivity. }
subst p.
pose proof(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ L))as Here.
destruct Call as(_&Eq);subst args.
exact(dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v D Sys Here U P Cut(Cache x L)En Run).
Qed.
Theorem Yi07 input ctxt s0 k lower sys s msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ygf s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) -> (forall x,lreach Ygf s Ycy x ->Yi04 start x msg) ->Yhzy s msg.
Proof.
intros D start Sys At U P Cut Cache.
exact(dispatch_world_word input ctxt s0 k lower sys s msg 176(msg+n2w 32)%w D Sys At U P Cut(fun x L=>Yi06 _ _ _(Cache x L))).
Qed.
End QcKN.
Module QcKO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qqp QT Qav Qdc Qe3 Qfd Q6S Qaq QJ QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import list.
Import QbUF QbFk Qju Q1K QcKL QcKN QaF Qai QG QbR Qat Qba Qbz Qaz QZ QQ Qah Qac QY SiteTracker.
Import ListNotations.
Theorem Yi08 {F}(s en:state 64 F)hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->reached Ygf s Ycy en ->exists top,Yn en top/\w2n hp<=w2n top<=w2n Yy.
Proof.
intros C H Lim At.
assert(Check:excludes_site Ynb Yno Ygf=true)by(vm_compute;reflexivity).
refine(Yom Ygf s(w2n hp)C _ YgHY YgHZ ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))_ _ At eq_refl).
intros p u args R Here.
pose proof(YaR _ _(proj1 permanent_sponge_checks)_ _ _ _ C Check R)as Absent.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.
Import Qau QaR Qaa.
Import lemmas.
Theorem current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ygf c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya1 start ws ->w2n ws<=w2n base ->Yau(Yi05 base len)item ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->YD base len watch ->24<=len ->(forall hp,Yn c hp ->w2n base+len<=w2n hp) ->Yhzx c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Cell SizeB Fit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&Key&_&hp&o&f&w&R&_).
refine(dispatch_world_word input ctxt s0 k lower sys c base len watch D Sys At U P Cut _).
intros y Inside.
destruct(YfZQ c y ws item bs pl rows n bo arr tx log builder msg fence first Ycy[Var Local(strlit "addr");Var Local(strlit "key")]M Key(YfZS c ws item kb bs pl rows n bo arr tx log builder msg fence first Cache)Sk Order Inside(conj eq_refl eq_refl))as(last&Heap&_&Limit&_&Ready).
destruct R as(H&_&Lim&_&_&_&Size&First&_).
destruct(Yi08 c y hp(proj1 M)H Lim(Y8 _ _ _ _ Inside))as(top&Ptr&Grow&Max).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
specialize(Fit hp H).
split;[exact Cell|split;[exact SizeB|]].
exists ws,item,top;refine(conj Work(conj Ptr(conj Max(conj Ready(conj Low(conj _ Sep))))));lia.
Qed.
Theorem Yi09 input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ygf c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya1 start ws ->w2n ws<=w2n msg ->Yau(Yi03 msg)item ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->Yl t msg 32=Yl c msg 32.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&Key&_&hp&o&f&w&R&_).
refine(Yhzz c t bs pl rows n bo arr tx log builder msg fence first v M(ex_intro _ hp(ex_intro _ o(ex_intro _ f(ex_intro _ w R))))Sk Order _ Run).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb msg 176(msg+n2w 32)%w D Sys At U P Cut Work Low Sep Cache Sk Order _ ltac:(lia)_).
- destruct R as(_&_&_&_&_&_&Size&First&_).
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h H;destruct R as(Ptr&_&_&_&_&_&Size&First&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;lia.
Qed.
Theorem Yi0A input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ygf c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya1 start ws ->w2n ws<=w2n base ->Yau(Yi05 base len)item ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->216<=w2n bs ->Y7 c bs tx msg fence first X ->X base len ->w2n msg+176<=w2n base ->YD base len watch ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&_&_&hp&o&f&w&R&_).
refine(Yi00 c t bs pl rows n bo arr tx log builder msg fence first watch v M(ex_intro _ hp(ex_intro _ o(ex_intro _ f(ex_intro _ w R))))Sk Order Floor _ _ Run).
- exists X,base,len;exact(conj RT(conj Own(conj High Cell))).
- destruct RT as(top&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Own)as(_&Size&End).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb base len watch D Sys At U P Cut Work Low Sep Cache Sk Order Cell Size _).
intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact End.
Qed.
End QcKO.
Module QcKP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD QD4 Qju QbTc Qbm QZ QT QU QaF Qaa Qah QQ Qac Qai QJ QbR QcKK QcKN QY QaJ QN Qau Qat QG Qae QbE Q8D Qbhf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import SourceSemantics.
Import QbZ Qcw.
Lemma Yi0B {F}(s:state 64 F)bs tx msg fence first watch:Yhzo s bs tx msg fence first watch ->Yhzn s watch.
Proof.
intros(X&base&len&RT&_&Own&Cell).
destruct RT as(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds).
destruct(Ybv _ _ _ _ YaL Bl ltac:(apply in_or_app;right;now left))as(xs&q&ys&Eq& (_&Field) &_&Str).
assert(Q:List.In q((old++fresh)++warm)).
{ apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt. }
destruct(Items q Q)as(Ready&Clear).
exists hp,bs,q;refine(conj H(conj Lim(conj Bs(conj Field(conj Str(conj _ Ready)))))).
destruct(Bounds _ _ Own)as(A&B&C).
exists base,len;exact(conj A(conj B(conj C(conj Cell(proj1(YfV _ _)Clear _ _ Own))))).
Qed.
Theorem original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_get_storage_original)c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya1 start ws ->w2n ws<=w2n base ->Yau(Yi05 base len)item ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhzo c bs tx msg fence first watch ->YD base len watch ->24<=len ->(forall hp,Yn c hp ->w2n base+len<=w2n hp) ->Yhw c bs addr ->Ya c(strlit "addr")addr ->evaluate(Yh guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Own Cell Width Fit Key Addr Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(Y3O _ c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- now rewrite(f_equal(@memory 64 _)Frame:memory t=memory c).
- pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(YcV c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as Cm.
pose proof(Y6l mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value Cm(Yiy c mark bs addr Entry Key)Mk K Write)as Ck.
destruct Cm as(_&_&_&hm&o&f&w&R&_).
assert(OwnM:Yhzo mark bs tx msg fence first watch).
{ destruct Own as(X&b&n0&RT&Block&Region&Part).
exists X,b,n0;exact(conj(Ya0 c mark _ _ _ _ _ Entry X RT)(conj Block(conj Region Part))). }
pose proof(Yhzt mark marked value Mk(Yi0B mark bs tx msg fence first watch OwnM)Write)as Keep.
pose proof R as(Ptr&_&Max&_).
assert(Hc:Yn c hm).
{ unfold Yn in Ptr;rewrite(f_equal(@globals 64 _)Entry:globals mark=globals c)in Ptr;exact Ptr. }
specialize(Fit hm Hc).
destruct(Yie(Yh guestFn_record_pre_state_read)mark marked(w2n hm)value(proj1 Mk)eq_refl eq_refl eq_refl(ex_intro _ hm(conj Ptr(conj(N.le_refl _)Max)))Write)as(mid&Hp&Span).
destruct(YcV marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as((hp&H&_&Lim&_&WC) &_&_&top&_&_&_& (H1&_&_&_&_&_&Size&End&_) &_).
unfold Yn in H,H1;rewrite H in H1;injection H1 as<-.
assert(EqTop:hp=mid).
{ unfold Yn in H;rewrite(f_equal(@globals 64 _)Next:globals before=globals marked)in H.
rewrite H in Hp;now injection Hp. }
assert(Cb:watched_cache start before base len watch).
{ subst mid;split;[exact Cell|split;[exact Width|]]. exists ws,item,hp;refine(conj Work(conj H(conj Lim(conj WC(conj Low(conj _ Sep))))));lia. }
pose proof(dispatch_cache_suffix input ctxt s0 k lower sys before base len watch done_ v D Sys(reached_trans _ _ _ _ _ _ At AtWitness)U P Cut Cb Read)as Last.
rewrite(f_equal memory Exit:memory t=memory done_),Last, (f_equal memory Next:memory before=memory marked),Keep,(f_equal memory Entry:memory mark=memory c);reflexivity.
Qed.
Theorem Yi0C input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_get_storage_original)c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya1 start ws ->w2n ws<=w2n msg ->Yau(Yi03 msg)item ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhw c bs addr ->Ya c(strlit "addr")addr ->evaluate(Yh guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->Yl t msg 32=Yl c msg 32.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Key Addr Run.
pose proof Cache as(Live&Kg&Kg2&hp&o&f&w&R&Ap).
assert(Rt:Yak c bs pl rows n bo arr tx log builder msg fence first).
{ exists hp,o,f,w;exact R. }
refine(original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb msg 176(msg+n2w 32)%w D Sys At U P Cut Work Low Sep Cache(Yhzp c _ _ _ _ _ _ _ _ _ _ _ _ Rt)_ ltac:(lia)_ Key Addr Run).
- destruct R as(_&_&_&_&_&_&Size&First&_).
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h H;destruct R as(Ptr&_&_&_&_&_&Size&First&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;lia.
Qed.
Import QaR.
Theorem original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb X base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_get_storage_original)c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya1 start ws ->w2n ws<=w2n base ->Yau(Yi05 base len)item ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Y7 c bs tx msg fence first X ->X base len ->YD base len watch ->Yhw c bs addr ->Ya c(strlit "addr")addr ->evaluate(Yh guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache RT Own Cell Key Addr Run.
pose proof Cache as(_&_&_&hp&o&f&w&R&_).
pose proof RT as(top&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Own)as(_&Size&End).
refine(original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb base len watch D Sys At U P Cut Work Low Sep Cache _ Cell Size _ Key Addr Run).
- set(Y:=YS bs pl rows n bo arr tx log builder fence first).
assert(B:Y7 c bs tx msg fence first Y)by(exists hp,o,f,w;exact R).
exists(fun p n=>Y p n \/X p n),base,len.
split;[exact(Yi6 c bs tx msg fence first Y X B RT)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact End.
Qed.
End QcKP.
Module QcKQ.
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
Import Qbf QBV Qgu QT Q2L Qaa Qap QaO QaK Qcf Qbo QpI QbOP Qj7 Qs4 QAB QQ Qac Qaq Qaj Qfz QN SiteTracker.
Import Qkh QYn QV1 Q3r Qak QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yi0D f:=bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
Definition refund96(p:prog 64):bool:=match p with panLang.Store a e=>YwN[96]a e|_=>false end.
Lemma store_checked:Yjk refund96(YC3 Yi0D)(Yh guestFn_op_sstore)=true.
Proof. vm_compute;reflexivity. Qed.
Import QP3 Qfp.
Definition Yi0E(ev addr:word 64):=addr=(ev+n2w 112)%w \/w2n addr+8<=scratchStart.
Lemma Yi0F ev addr:YH ev ->Yi0E ev addr ->forall i,i<=192 ->i<>112 ->addr<>(ev+n2w i)%w.
Proof.
intros(Floor&Top&_)W i B Ne Eq;change scratchEnd with 2965299200 in Top.
assert(E:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct W as[->|Low].
- apply(f_equal(@w2n 64))in Eq;rewrite !E in Eq by lia;lia.
- rewrite Eq,E in Low by lia;lia.
Qed.
Lemma Yi0G {F}(x z o:state 64 F)ev rec a e r addr:Yi0E ev addr ->YwN[96]a e=true ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaX r ->qbb o ev rec z/\memory z addr=memory x addr.
Proof.
intros Watch Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
split.
2:{ apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run))).
apply(Yi0F ev addr Fe Watch);cbn in In;intuition lia. }
clear addr Watch.
apply(Yfy7 x z o ev rec Fe Gap(proj2(Ybr _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]]; [rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.
Definition Yi0H {F}(o:state 64 F)ev rec addr(x:state 64 F):=qbb o ev rec x/\memory x addr=memory o addr.
Lemma Yi0I {F}(s t o:state 64 F)ev rec stmt r writers addr:Yi0E ev addr ->Yjk refund96(YC3 writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,writers f=true ->YJ site f args ->Yhc stmt s(Yi0H o ev rec addr)site f args) ->Yi0H o ev rec addr s ->evaluate(stmt,s)=(r,t) ->YaX r ->Yi0H o ev rec addr t.
Proof.
intros Watch Check M Fr Gap W Qs Run Flow.
set(Q:=Yi0H o ev rec addr).
assert(Data:forall x y,Yx y=Yx x ->Q x ->Q y)by(intros x y Eq(B&Ptr);split;[exact(YqP o x y ev rec Eq B)|rewrite(f_equal(@fst _ _)Eq:memory y=memory x);exact Ptr]).
assert(Away:forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w).
{ intros i I;apply(Yi0F ev addr Fr Watch);cbn in I;intuition lia. }
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _;exact(Data x y E)).
assert(Calls:forall site f args,YFY(YC3 writers)f=true ->YJ site f args ->Yhc stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply Ytz;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YC3 in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply Ytz;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
split;[exact(YX5 stmt s o ev rec site f args M Fr Gap Se Here x b ls rt r0 z At Ix En Body Fl)|].
assert(Keep:Yna ev rec addr/\cellP x ev rec addr(memory x addr)).
{ destruct Watch as[->|Low].
- destruct(Yhyh x ev rec Fr Gap(proj1(proj1 Ix)))as(A&_&Bx);exact(conj A Bx).
- destruct(YYo x ev rec addr Fr Gap(proj1(proj1 Ix))Low)as(A&_&Bx);exact(conj A Bx). }
destruct Keep as(Clear&Sx).
exact(eq_trans(proj2(proj2(YD9 _ s ev rec _ _ M Fr Gap Clear site f args Se Here x b ls rt r0 z At Sx En Body Fl)))Ptr).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytz;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply Ytz;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
split;[exact(Yfy9 stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QV1.charge_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
rewrite<-Ptr;exact(YHt(set_locals ls(dec_clock x))z ev _ YbOb r0(proj1 Mx)Ev(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body _ Away).
- apply bool_decide_spec in Cr;subst f;apply Ytz;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
split;[exact(Yfxw stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QV1.YfYI Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
rewrite<-Ptr;exact(YHt(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx)Ev(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body _ Away).
- exact(W site f args Wg Here). }
refine(Yeu5 stmt s Q Data(fun p=>refund96 p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Data x z(YdJ _(Yb3 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold refund96 in Sp;destruct q;try discriminate Sp.
destruct(Yi0G x z o ev rec _ _ r0 addr Watch Sp Fr Gap(proj1 Ix)Body Fl)as(Qz&Ptr).
exact(conj Qz(eq_trans Ptr(proj2 Ix))).
Qed.
Definition Yi0J {F}(o:state 64 F)ev rec(x:state 64 F):=qbb o ev rec x/\Yl x ev 112=Yl o ev 112.
End QcKQ.
Module QcKR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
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
Import Q6z QbVo QbIn Qh0 Qs6 QT QU QbSQ QmM QeY Qb1 QwW QaF Qap QFc QbD QbOQ QgJ QaV QsI Qj7 Qs4 QQ QbF Qf2 Qbc QdF Qaq QJ Qab Qgz QN QJ8 SiteTracker Qaz Qbz QcKQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Lemma sstore_route:exists n,Ygr(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Lemma sstore_fn:FLOOKUP Yi(strlit "op_sstore")=Some([], (Yh guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yi0K {F}(s t:state 64 F)ev rec:eval s Yar=Some(ValWord(n2w 85)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev -> (forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->mapped h ->qbb s ev rec h ->forall u r,evaluate(Yh guestFn_op_sstore,h)=(r,u) ->QaV.Yah r ->qbb s ev rec u) ->evaluate(Yz,s)=(None,t) ->qbb s ev rec t.
Proof.
intros Fetch M Fe Gap Sx Bf WW Call.
pose proof(Yjn _ s s t(n2w 85)(proj1 M)(reached_root Yz s)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w 85))(strlit "op")(n2w 85)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
unshelve epose proof(YgA7 s t ev rec(n2w 85)(fun _=>False)Fetch M Fe Gap _ Call)as Result.
2:{ destruct Result as[Ok|(_&Bad&_)];[exact Ok|contradiction]. }
intros z r Run Fl;left.
assert(Done:forall h t' o,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->evaluate(Yh guestFn_op_sstore,h)=(o,t') ->Yj z=Yj t' ->QaV.Yah o ->YdX s z ev rec/\YjK z ev rec).
{ intros h t' o At En Exec End Flow.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite En;exact M).
pose proof(Yho s s h ev rec En(conj(conj Sx(fun _ _=>eq_refl))Bf))as Init.
destruct(Yho s t' z ev rec End(WW h At En Mh Init t' o Exec Flow))as(B&P).
exact(conj B(conj(proj1(proj1 B))P)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YBO _ s(Ya2 s(n2w 85))z 85 _ _ rv sstore_route sstore_fn(proj1 M)Hop DL Run)as(h&t' &value&At&En&Exec&End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YBN _ s(Ya2 s(n2w 85))z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop DL Run)as(h&t' &At&En&Exec&End).
exact(Done h t' _ At En Exec End eq_refl).
Qed.
Definition Yi0L {F}(s h:state 64 F)ev rec lower:=forall site f args x body ls rt v z,List.In f YgJw ->lreach opcode h site x ->YJ site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z -> (forall k,List.In k QFc.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) /\ (forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr).
Import Qaa.
Definition Yi0M {F}(s h:state 64 F)ev rec lower(watch:word 64):=forall site f args x body ls rt v z,List.In f YgJw ->lreach opcode h site x ->YJ site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->memory z watch=memory x watch.
Theorem Yi0N {F}(s h t:state 64 F)ev rec kb bs lower r watch:Yi0E ev watch ->w2n kb+32<=w2n watch ->w2n(YE bs)+52<=w2n watch ->Yi0M s h ev rec lower watch ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart -> (forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yi0L s h ev rec lower ->Yi0H s ev rec watch h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Yi0H s ev rec watch t.
Proof.
intros Watch KLow SLow Extra M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
refine(Yi0I h t s ev rec _ r Yi0D watch Watch store_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold Yi0D in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W&Ptr)En Body Flow.
pose proof(YcS x ev rec(proj1(proj1 W)))as Floor.
destruct(Yxe guestFn_op_sstore h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
split;[|exact(eq_trans(Words watch(or_intror KLow))Ptr)].
refine(YDV s x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W&Ptr)En Body Flow.
pose proof(YcS x ev rec(proj1(proj1 W)))as Floor.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeU f=true)by(destruct Ch as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
pose proof(All _ _(Y8 _ _ _ _ At))as K.
destruct(YLe(set_locals ls(dec_clock x))z v(YE bs)C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
split;[|exact(eq_trans(Words watch(or_intror SLow))Ptr)].
refine(YDV s x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(In:List.In f YgJw)by(unfold YgJw;cbn[List.map List.In];intuition congruence).
destruct(Frames site f args x b ls rt v z In At Here W En Body ltac:(lia))as(G&Words).
split;[exact(YDV s x z ev rec Fr Gap G Words(proj1 W)(proj2 W))|].
exact(eq_trans(Extra site f args x b ls rt v z In At Here W En Body ltac:(lia))Ptr).
Qed.
Theorem Yi0O {F}(s h t:state 64 F)ev rec kb bs lower r:mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart -> (forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yi0L s h ev rec lower ->Yi0J s ev rec h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Yi0J s ev rec t.
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
pose proof(YcS h ev rec(proj1(proj1(proj1 Live))))as Floor.
assert(High:w2n rec<=w2n(ev+n2w 112)%w).
{ pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yi0N s h t ev rec kb bs lower r(ev+n2w 112)%w(or_introl eq_refl)ltac:(lia)ltac:(lia)_ M Fr Gap Kb Fit Fits All Frames Live Run Good Time).
intros site f args x body ls rt v z In At Here Q En Body Bound.
exact(proj2(Frames site f args x body ls rt v z In At Here Q En Body Bound)_ High).
Qed.
End QcKR.
Module QGr.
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
Import QN QT QQ QaQ Qad QiF Qef QJ Qaf Qnj QG Qha QgV Qae Qkb Qab.
Import alignment.
Import QiP QaT Qdf.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal Qbz.
Import Qbd QQ QaW QaX QG Qae Qad.
Import SourceSemantics.
Import Qah QaT QG Qaw Qdf Qbd QaW.
Import alignment.
Import Qlh QaF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qcd QeA Qaz Qae QH7 QhH.
Theorem Yi0P input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->exists bs kb,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) /\ w2n kb+32<=w2n Yy/\w2n(YE bs)+52<=w2n Yy.
Proof.
intros D start Site.
destruct(Yhm input ctxt s0 k s D Site)as(bs&kb&Lo&Al&Bs&Wk&Space).
exists bs,kb;split;[exact Bs|];split;[exact Wk|].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block&B&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From))in Bs;rewrite B in Bs;injection Bs as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Visit)as(buf&log&stop& (Buf&J&Cap&Pt) &Pre&Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as<-.
destruct(YgPc input ctxt s0 k st D Visit)as(bs2&top&BB&Hp&High).
rewrite B in BB;injection BB as<-.
unfold Yn in Hp;rewrite Pt in Hp;injection Hp as<-.
lia.
Qed.
End QGr.
Module QcKS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qb1 QaF Qap QbD Qah Qyf QQ Qac QJ QN QG Qs4 QQz QYn QeY QZ QaV QcKQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QT QcKR QGr QBS QbF QY Qab.
Definition store_sites lower(s:S)(ev rec:word 64):=forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->Yi0L s h ev rec lower.
Theorem Yi0Q input ctxt s0 k(s t:S)ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaE s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->store_sites lower s ev rec ->Yi0J s ev rec t.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yi0P input ctxt s0 k s D Site)as(bs&kb&Bs&Key&Fit&Fits).
assert(Handler:forall h z r,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->evaluate(Yh guestFn_op_sstore,h)=(r,z) ->Yah r ->Yi0J s ev rec z).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:Yi0J s ev rec h).
{ split;[exact(Yho s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
unfold Yl;rewrite(f_equal memory E:memory h=memory s);reflexivity. }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
refine(Yi0O s h z ev rec kb bs lower r Mh Fr Gap _ Fit Fits _(Frames h At E)Live Body Flow ltac:(lia)).
- rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key.
- intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(Ykt input ctxt s0 k s p u D Site Path)as(b&B&Sk).
rewrite(Yvm s u _(proj1 Ms)Path),Bs in B;injection B as<-;exact Sk.
}
split.
- refine(Yi0K s t ev rec Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh I z r Body Good;exact(proj1(Handler h z r At E Body Good)).
- destruct(Yhyh s ev rec Fr Gap St)as(_&Hand&_).
refine(YhzS Yz s s t ev rec 85 _ _ _ sstore_route sstore_fn(reached_root _ _)Fetch Ms Fr Gap(YcS s ev rec St)Hand _ Run).
intros h z r At E Body Good.
destruct(Handler h z r At E Body Good)as(((Stack&Obs) &Bz) &Slot).
destruct(Yhyh z ev rec Fr Gap Stack)as(_&_&Cells).
unfold Yl in Slot;now rewrite<-Slot.
Qed.
End QcKS.
Module QcKT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbVJ Qbai QbVo Qag Qb9m Qb9v QFc Qj7 QQ QJ QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Import ListNotations.
Definition Yi0R f:=Yf44 f||gallow["get_account_optional";"get_pre_state_account_optional";"get_storage_original";"htab_has";"htab_new";"jset";"set_storage";"warm_storage_key"]f.
Lemma Yi0S:List.forallb Yi0R YgJw=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi0T:List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||List.forallb(Qag.entry_ok k Yi0R)(functions guestAst))QFc.frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi0U {F}(s x z:state 64 F)ev rec f args body ls rt v:mapped x ->List.In f YgJw ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall k,List.In k QFc.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros M In Live En Run k K.
pose proof(proj1(List.forallb_forall _ _)Yi0T k K)as Check.
apply orb_true_iff in Check as[E|Chk].
- apply bool_decide_spec in E;subst k.
destruct(proj1(proj2(proj1(proj1 Live))))as(base&cap&top&_&_&Ptr&_).
assert(W:List.In f YX3)by(exact(or_intror(or_intror In))).
rewrite Ptr;exact(YgUn x z top f args body ls rt v M W Ptr En Run).
- pose proof(proj1(List.forallb_forall _ _)Yi0S f In)as A.
exact(Qag.Yao k Yi0R Chk(body,set_locals ls(dec_clock x))(proj1 M) (Qag.YCw k Yi0R Chk x f args body ls rt(proj1 M)En A)_ _ Run).
Qed.
End QcKT.
Module QcKU.
Import QbZ QbhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbIl QbUv QbUy QbUz QT QD2 Qap QdG QdJ QQ Qba Qaq Qab Qaj Qaj5 QN SiteTracker Qaz Qbz Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem Yi0V {F}(h x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b site args:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->Ycb h x bs tx msg fence first/\ exists c d,Ydk x bs pl rows n bo arr tx log builder msg fence first ev c d.
Proof.
intros M Links Ev Fr Kb Lo Hi Order All At Here.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
set(Q:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\ Ycb h u bs tx msg fence first/\ exists c d,Ydk u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(Move:forall u z,Yj z=Yj u ->Q u ->Q z).
{ intros u z Eq(E&Pass&c&d&L).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[intros X R;exact(Ya0 u z _ _ _ _ _ Eq X(Pass X R))|exists c,d].
exact(Ynt u z bs pl rows n bo arr tx log builder msg fence first ev c d(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L). }
assert(Initial:Q h)by(split;[exact Ev|split;[exact(fun _ R=>R)|now exists a,b]]).
assert(Calls:YlE opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yj u)u eq_refl Pre)as(E&Pass&c&d&Lu).
destruct(YHi h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Allowed En Run E(All q u Visit))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Move z(Yj z)eq_refl);split;[rewrite Gl;exact E|].
split.
{ intros X R.
refine(YKm u z kb bs pl rows n bo arr tx log builder msg fence first(proj1 Lu)Lo Hi Order Gl D B _ X(Pass X R)).
intros addr Low Clear KeyClear.
destruct Eff as[Stack|[Key|Sk]].
- apply Stack;intro Bad;pose proof(Yul ev addr Fr Bad).
change scratchStart with(w2n Yy)in Low;lia.
- exact(Key addr Clear).
- exact(Sk addr KeyClear). }
refine(YgIo u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr Lo Hi Order Lu _ D B Eff).
pose proof(QbIl.rfq_of bs pl rows n bo arr tx log builder msg fence first ev kb Lo Hi u(proj1 Lu))as R.
destruct Eff as[Stack|[Key|Sk]].
- refine(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(YeW2 u z _ _ _ _ _ _ _ _ _ _ _ _ _ R Gl D B _)).
intros addr(Low&_);apply Stack;intro Bad;pose proof(Yul ev addr Fr Bad);change scratchStart with(w2n Yy)in Low;lia.
- exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(YeW2 u z _ _ _ _ _ _ _ _ _ _ _ _ _ R Gl D B(fun addr H=>Key addr(proj2 H)))).
- exact(YdaF u z bs pl rows n bo arr tx log builder msg fence first(proj1 Lu)(proj1 Order)(proj2 Order)Gl D B Sk). }
exact(proj2(Move(Yj x)x eq_refl(YgIg h x Q site args(proj1 M) (Move h(Yj h)eq_refl Initial)Calls At Here))).
Qed.
End QcKU.
Module QoX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QbVo QbFj QT QhH QBS QeY Qb1 FirstDirectRows QwW QaF Qap Qah Qzs Qyf QgJ Qj7 QcKS QdJ QQ Qac Qaq QJ Qab Qaj QY QN SiteTracker QG Qaz Qbz QcKT QcKU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import asm.
Import alignment.
Import QbZ QGR QcJz.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Definition Yxx lower(s:S)(ev rec:word 64):=forall h,reached Yz s opcode h ->Yj h=Yj s ->forall site f args x body ls rt v z,List.In f(List.tl YgJw) ->lreach opcode h site x ->YJ site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr.
Import QcKR QcKC QZ.
Lemma Yi0W input ctxt s0 k(s:S)ev rec bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YaE s ev rec ->YH ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->forall h,reached Yz s opcode h ->Yj h=Yj s ->forall site args x body ls rt v z,lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->qbb s ev rec x ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) -> (Ycb s x bs tx msg fence first/\ Ymb x z bs tx msg fence first(fun _ _=>True)) /\ Yl z msg 32=Yl x msg 32/\(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr).
Proof.
intros D start Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Vis))as Mx.
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(Ynt s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u H;pose proof(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ H))as Path.
destruct(Ykt input ctxt s0 k s q u D Site Path)as(bl&Bh&Sk).
rewrite(Yvm s u _(proj1 Ms)Path),Bs in Bh;injection Bh as<-;exact Sk. }
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
destruct(Yi0V h x bs pl rows n bo arr tx log builder msg fence first ev kb a b site args Mh Rh ltac:(rewrite G;exact(proj1(proj1 Ex)))Fr ltac:(rewrite G;exact Key)ltac:(change sourceBase with 2701131776 in Lo;lia)Space Order All Vis Here)as(Pass&c&d&R&Car&Links).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yxg)as ->.
pose proof(YgW x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
split.
{ split.
- intros X R0;exact(Pass X(Ya0 s h _ _ _ _ _ E X R0)).
- assert(Base:216<=w2n bs)by(change sourceBase with 2701131776 in Lo;lia).
destruct(Ynt x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ev c d eq_refl eq_refl eq_refl(conj R(conj Car Links)))as(_& (fl&Rows) &_).
pose proof(Yhys(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first ev fl c d v Base Mx Fr(proj1(proj1(proj1(proj1 Q)))) (All site x Vis)Rows Links Order R' Run)as Keep.
intros X R0;exact(Keep X(Ya0 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl X R0)). }
split.
- exact(Yhzd(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first ev v Mx Fr(proj1(proj1(proj1(proj1 Q)))) (All site x Vis)Links Order R' Run).
- intros addr Low.
exact(YfZA(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx R' (proj1(proj1(proj1(proj1 Q))))Fr Links(All site x Vis)Order Run addr(N.le_trans _ _ _(YcS x ev rec(proj1(proj1 Q)))Low)).
Qed.
Theorem Yi0X input ctxt s0 k(s:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YaE s ev rec ->YH ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yxx lower s ev rec ->store_sites lower s ev rec.
Proof.
intros D start Site Ex Fr L Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Vis))as Mx.
split;[exact(Yi0U s x z ev rec f args body ls rt v Mx In Q En Run)|].
destruct In as[<-|Other].
2:{ exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time). }
exact(proj2(proj2(Yi0W input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))).
Qed.
Definition Yi0Y {F} lower(s:state 64 F)(ev rec watch:word 64):=forall h,reached Yz s opcode h ->Yj h=Yj s ->forall site f args x body ls rt v z,List.In f(List.tl YgJw) ->lreach opcode h site x ->YJ site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->memory z watch=memory x watch.
Definition Yi0Z {F} lower(s:state 64 F)(ev rec msg:word 64):=Yi0Y lower s ev rec(msg+n2w 32)%w.
Theorem Yi0a input ctxt s0 k(s:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YaE s ev rec ->YH ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yi0Z lower s ev rec msg ->forall h,reached Yz s opcode h ->Yj h=Yj s ->Yi0M s h ev rec lower(msg+n2w 32)%w.
Proof.
intros D start Site Ex Fr L Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
destruct In as[<-|Other].
- exact(proj1(proj2(Yi0W input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))).
- exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time).
Qed.
Import QcKJ.
Theorem Yi0b input ctxt s0 k(s:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first a b watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YaE s ev rec ->YH ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->packet_word s bs tx msg fence first watch ->Yi0Y lower s ev rec watch ->forall h,reached Yz s opcode h ->Yj h=Yj s ->Yi0M s h ev rec lower watch.
Proof.
intros D start Site Ex Fr L WordAt Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
destruct In as[<-|Other].
- destruct(proj1(Yi0W input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))as(Pass&Keep).
destruct WordAt as(X&base&len&RT&Own&High&Cell).
exact(proj2(Keep X(Pass X RT))base len watch Own I High Cell).
- exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time).
Qed.
End QoX.
Module QcKV.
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
Import Qc7 QbYk QfZ QbZ Qbcd Q00 Qec QaT QbYl QI5 QFa QbUO QZ QT QU FirstDirectRows Qan Qvo Qah QaE QS3 QQ QbF QtJ Qnz QbA4 Qac Qai QJ Qab QcKG QY QaJ QQ6 QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Definition Yi0c {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first target kb,Yak s bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs/\w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ Ya s(strlit "addr")target/\Ya s(strlit "key")kb/\ ((Yci s bs tx msg fence first target/\Yb0 s bs tx) \/ (account_key_phase true s tx target/\Yfv s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))) /\ forall account after v,reached body s(Yh guestFn_get_account_optional)account ->Yj account=Yj s ->Ya account(strlit "addr")target ->evaluate(Yh guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->exists prior address lo items,YbN after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Theorem Yi0d input ctxt s0 k lower s t msg ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi0c s msg ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yl t msg 32=Yl s msg 32.
Proof.
intros D start Visit U P(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&target&kb&Tables&Sponge&B&L&Addr&Key&Route&Post)Run Time.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgHo s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
destruct(Post account after v At Entry Arg Read)as(prior&address&lo&items&Ra).
pose proof(YgW s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
assert(Witness:forall x y rv,reached body s after_block_read x ->Yak x bs pl rows n bo arr tx log builder msg fence first ->evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->YIG bs pl rows n bo arr tx log builder msg fence first x y).
{
intros x y rv AtW Rm Wit.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Where)as(bs' &nib&Found&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in Found;injection Found as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Wit)as Tl.
destruct(YyS input ctxt s0 k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)ltac:(lia)Nib Before Wit)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgQc bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YWi input ctxt s0 k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm ltac:(lia)Nib Before Wit)H Dom Be Keep). }
assert(Both:Ygc account after tx msg/\ (Yci en bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Yca s account bs tx msg fence first target(Ya0 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YlJ account bs tx msg fence first target Ca(Yek s account bs tx Entry Ix))as(Kp&Kb).
split.
+refine(proj2(Y8D bs pl rows n bo arr tx log builder msg fence first body s M(fun z=>Ygc account z tx msg)_ _ _ _ account after target v At Ta Kp Kb Arg Read(YgX account account tx msg eq_refl))).
*intros x y _ E I;exact(YhC account x y tx msg I(YgX x y tx msg E)).
*intros x y addr R T Mx _ A Mark I.
exact(YhC account x y tx msg I(YgQZ x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" addr R T(or_introl eq_refl)(or_introl eq_refl)Mx A Mark)).
*intros x y addr rv R T Mx _ _ Mark I.
exact(YhC account x y tx msg I(YgQa x y bs pl rows n bo arr tx log builder msg fence first rv R T Mx Mark)).
*intros x y rv Reach R Body I;destruct(Witness x y rv Reach R Body)as(T&Pass).
exact(conj T(YhC account x y tx msg I Pass)).
+left;refine(Yca after en bs tx msg fence first target(Ya0 after en bs tx msg fence first Frame)_).
refine(Yca account after bs tx msg fence first target _ Ca).
exact(YgZG input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Kp Kb Arg Ta).
- split;[|right;exact Pos].
exact(proj2(YgQf bs pl rows n bo arr tx log builder msg fence first body s M Witness account after target v At Ta(account_key_phase_frame true s account tx target Entry Phase) (Yi7 s account bs target Entry Block)Arg Read)). }
destruct Both as(Pass&Pos).
pose proof(YhC s account after tx msg(YgX s account tx msg Entry)Pass)as Save.
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
pose proof(Yc2 after en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Frame Ra)as Re.
assert(Low:88<=w2n log)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(Yhzj en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret Me Re B Low L Ad K Ox Pos Tail)as Keep.
destruct Save as(Saved&_);unfold Yl in*.
rewrite(f_equal memory Exit:memory t=memory fin),Keep,(f_equal memory Frame:memory en=memory after);exact Saved.
Qed.
End QcKV.
Module QcKW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qju QbVo QbFk Qh0 QT QU QaF Qyf QgJ Qj7 Qba Qai Qaf Qaq QJ QbR Qab QcKO QcKP QcKN QY QN Qat SiteTracker QG QoX.
Import Q8D.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import list.
Import ListNotations.
Import QcKV.
Definition Yi0e {F}(start c:state 64 F)msg(original:bool):=exists ws item kb bs pl rows n bo arr tx log builder fence first,Ya1 start ws/\w2n ws<=w2n msg/\Yau(Yi03 msg)item/\ YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first/\ if original then exists addr,Yhw c bs addr/\Ya c(strlit "addr")addr else Yaj bs tx.
Definition Yi0f {F}(start:state 64 F)lower(s:state 64 F)ev rec msg:=forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->forall site f args x body ls rt v z,List.In f(List.tl YgJw) ->lreach(Yh guestFn_op_sstore)h site x ->YJ site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z -> (f=strlit "get_storage_original" ->Yi0e start(set_locals ls(dec_clock x))msg true) /\ (f=strlit "get_storage" ->Yi0e start(set_locals ls(dec_clock x))msg false) /\ (f=strlit "set_storage" ->Yi0c(set_locals ls(dec_clock x))msg).
Theorem Yi0g input ctxt s0 k lower(s:S)ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,s))) ->Yi0f start lower s ev rec msg ->Yi0Z lower s ev rec msg.
Proof.
intros D start Site U P Cut Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time)as(Old&Current&Write).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Here En)as Enter.
pose proof(reached_trans _ _ _ _ _ _ At Enter)as Visit.
assert(Cs:code s=Yi)by exact(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Site).
pose proof(Ydb _ _ _ _(YN _ _ Cs _ _ At)Lex)as C.
destruct In as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP Yi(strlit "get_storage_original")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_get_storage_original,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Old eq_refl)as(ws&item&kb&bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&Work&Low&Sep&Cache&addr&Key&Addr).
exact(Yi0C input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first addr v ws item kb D Site Visit U P Cut Work Low Sep Cache Key Addr Run).
- assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Ygf,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Current eq_refl)as(ws&item&kb&bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&Work&Low&Sep&Cache&Order).
destruct(Ykt input ctxt s0 k s _ _ D Site Visit)as(b&Hb&Sk).
pose proof Cache as(_&_&_&_&_&_&_& (_&_&_&_&_&_&_&_&Bs&_) &_).
rewrite Bs in Hb;injection Hb as<-.
exact(Yi09 input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first v ws item kb D Site Visit U P Cut Work Low Sep Cache Sk Order Run).
- assert(Fn:FLOOKUP Yi(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(Yh guestFn_set_storage,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
exact(Yi0d input ctxt s0 k lower _ z msg v D(reached_trans _ _ _ _ _ _ Site Visit)U P(Write eq_refl)Run Time).
Qed.
End QcKW.
Module QcKX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qju QbVo QbFk Qh0 QT QU QaF Qyf QgJ Qj7 Qba Qai Qaf Qaq QJ QbR Qab QcKO QcKP QcKN QY QN Qat SiteTracker QG QoX.
Import Q8D.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import list.
Import ListNotations.
Import QcKI QaR Qau.
Definition packet_read_layout {F}(start c:state 64 F)msg watch(original:bool):=exists ws item kb bs pl rows n bo arr tx log builder fence first X base len,Y7 c bs tx msg fence first X/\X base len/\YD base len watch/\ w2n msg+176<=w2n base/\216<=w2n bs/\ Ya1 start ws/\w2n ws<=w2n base/\Yau(Yi05 base len)item/\ YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first/\ if original then exists addr,Yhw c bs addr/\Ya c(strlit "addr")addr else Yaj bs tx.
Definition Yi0h {F}(start:state 64 F)lower(s:state 64 F)ev rec msg watch:=forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->forall site f args x body ls rt v z,List.In f(List.tl YgJw) ->lreach(Yh guestFn_op_sstore)h site x ->YJ site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z -> (f=strlit "get_storage_original" ->packet_read_layout start(set_locals ls(dec_clock x))msg watch true) /\ (f=strlit "get_storage" ->packet_read_layout start(set_locals ls(dec_clock x))msg watch false) /\ (f=strlit "set_storage" ->Yhzl(set_locals ls(dec_clock x))msg watch).
Theorem Yi0i input ctxt s0 k lower(s:S)ev rec msg watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,s))) ->Yi0h start lower s ev rec msg watch ->Yi0Y lower s ev rec watch.
Proof.
intros D start Site U P Cut Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time)as(Old&Current&Write).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Here En)as Enter.
pose proof(reached_trans _ _ _ _ _ _ At Enter)as Visit.
assert(Cs:code s=Yi)by exact(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Site).
pose proof(Ydb _ _ _ _(YN _ _ Cs _ _ At)Lex)as C.
destruct In as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP Yi(strlit "get_storage_original")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_get_storage_original,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Old eq_refl)as(ws&item&kb&bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&X&base&len&RT&Own&Cell&High&Floor&Work&Low&Sep&Cache&addr&Key&Addr).
exact(original_packet_word input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first addr v ws item kb X base len watch D Site Visit U P Cut Work Low Sep Cache RT Own Cell Key Addr Run).
- assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Ygf,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Current eq_refl)as(ws&item&kb&bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&X&base&len&RT&Own&Cell&High&Floor&Work&Low&Sep&Cache&Order).
destruct(Ykt input ctxt s0 k s _ _ D Site Visit)as(b&Hb&Sk).
pose proof Cache as(_&_&_&_&_&_&_& (_&_&_&_&_&_&_&_&Bs&_) &_).
rewrite Bs in Hb;injection Hb as<-.
exact(Yi0A input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch D Site Visit U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run).
- assert(Fn:FLOOKUP Yi(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(Yh guestFn_set_storage,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
exact(Yhzm input ctxt s0 k lower _ z msg watch v D(reached_trans _ _ _ _ _ _ Site Visit)U P(Write eq_refl)Run Time).
Qed.
End QcKX.
Module QcKY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QbVo QT QaF Qj7 Qaq QJ Qab QcKI QcKW QcKX QcKN QaR QN Qau Qat SiteTracker Qae Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import list.
Import ListNotations.
Definition Yi0j {F}(c:state 64 F)msg watch:=exists bs tx fence first X base len,216<=w2n bs/\Y7 c bs tx msg fence first X/\ X base len/\w2n msg+176<=w2n base/\YD base len watch/\ forall hp ws item,YbY c hp ws item ->Yau(Yi05 base len)item.
  Lemma Yi0k {F}(start c:state 64 F)msg original watch:Yi0e start c msg original ->Yi0j c msg watch ->packet_read_layout start c msg watch original.
Proof.
intros(ws&item&kb&bs' &pl&rows&n&bo&arr&tx' &log&builder&f&i&Work&Low&_&Cache&Read) (bs&tx&fence&first&X&base&len&Floor&RT&Own&High&Cell&Gap).
pose proof Cache as((hp&_&_&_&_&Ready) &_&_&top&_&_&_& (P&_&_&_&TF&FM&MF&FH&B&T&_) &_).
pose proof RT as(h&os&fs&ws0&H&A&Max&BL&_&_&_&_&Bs&Ts&Rest).
rewrite Bs in B;injection B as<-.
rewrite Ts in T;injection T as<-.
unfold Yn in H,P;rewrite H in P;injection P as<-.
assert(R:Y7 c bs tx msg f i X).
{ exists h,os,fs,ws0;do 10(split;[assumption|]);exact Rest. }
exists ws,item,kb,bs,pl,rows,n,bo,arr,tx,log,builder,f,i,X,base,len.
assert(Lo:w2n ws<=w2n base)by lia.
exact(conj R(conj Own(conj Cell(conj High(conj Floor(conj Work(conj Lo(conj(Gap hp ws item Ready)(conj Cache Read))))))))).
Qed.
Definition Yi0l {F}(s:state 64 F)lower ev rec msg watch:=forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->forall site f args x body ls rt v z,List.In f(List.tl YgJw) ->lreach(Yh guestFn_op_sstore)h site x ->YJ site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z -> (f=strlit "get_storage_original" \/f=strlit "get_storage" ->Yi0j(set_locals ls(dec_clock x))msg watch) /\ (f=strlit "set_storage" ->Yhzl(set_locals ls(dec_clock x))msg watch).
Lemma Yi0m {F}(start s:state 64 F)lower ev rec msg watch:Yi0f start lower s ev rec msg ->Yi0l s lower ev rec msg watch ->Yi0h start lower s ev rec msg watch.
Proof.
intros Tables Sites h At E site f args x b ls rt v z In L Call Q En Run Time.
destruct(Tables h At E site f args x b ls rt v z In L Call Q En Run Time)as(Old&Current&_).
destruct(Sites h At E site f args x b ls rt v z In L Call Q En Run Time)as(Own&Write).
split;[|split;[|exact Write]].
- intro Is;exact(Yi0k _ _ _ _ _(Old Is)(Own(or_introl Is))).
- intro Is;exact(Yi0k _ _ _ _ _(Current Is)(Own(or_intror Is))).
Qed.
End QcKY.
Module QcKZ.
Import QbUv QbUw.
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
Import QgA QcD QD4 QbZ QZ QT QhH QBS QaF Qah Qyf Qj7 QdE QQ Qac Qaq QJ Qab QcF QcKD Qd3 QcKF QcKY QcKI Qey Qmi QgR QY QN Qau Qat SiteTracker QG Qaz Qbz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Import ListNotations.
Definition Yi0n {F}(s:state 64 F) (msg:word 64) (frames:list(word 64*word 64)) :=forall ws item,Yay s ws item ->forall p r,List.In(p,r)frames ->forall base len,YeY s p base len ->forall d size,YV item d size ->w2n msg+176<=w2n d ->YU base len d size.
Theorem Yi0o input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first frames:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->Yj1 s bs pl rows n bo arr tx log builder msg fence first ->Ycx s bs tx msg fence first frames ->Yi0n s msg frames ->forall p r,List.In(p,r)frames ->forall base len,YeY s p base len ->forall watch,YD base len watch ->forall h,reached Yz s opcode h ->Yj h=Yj s ->forall site x args ls,lreach opcode h site x ->YJ site(strlit "get_storage_original")args ->Yi0j(set_locals ls(dec_clock x))msg watch.
Proof.
intros D start Sys(ev&rec&a&b&Fr&_&_&Stack&L)Head(X&RX&Bound)Clear p r I base len Rel watch Cell h At E site x args ls Lex Here.
destruct(Bound p r I base len Rel)as(Own&High).
destruct(Yhm input ctxt s0 k s D Sys)as(block&kb&Low&_&BL&Key&Fit).
pose proof(proj1 L)as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in BL;injection BL as<-.
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb))in Key.
change(2701131776<=w2n kb)in Low.
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Sys Head Key)as(Order&ws&cache&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(YgQ s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St&Lh).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u Visit.
pose proof(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ Visit))as Hit.
destruct(Ykt input ctxt s0 k s q u D Sys Hit)as(bs0&Hb&Sk).
rewrite(Yvm s u _(proj1 Ms)Hit),Bs in Hb;injection Hb as<-;exact Sk. }
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
pose proof(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
pose proof(Yhzh h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Mh Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Ch x site args ls Lex Here X(Ya0 s h bs tx msg fence first E X RX))as Rc.
assert(Min:216<=w2n bs)by lia.
exists bs,tx,fence,first,X,base,len;refine(conj Min(conj Rc(conj Own(conj High(conj Cell _))))).
destruct(Yhzf h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Mh Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Ch x site args Lex Here)as(_&Cx&_).
set(c:=set_locals ls(dec_clock x)).
pose proof(YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)as Cc.
destruct(proj1 Cc)as(top&_&_&_&_&K& (_&Sl) &_&_&B&V&Str&T).
intros hp w q(K' & (_&Sl') &_&_&B' &V' &Str' &T').
change(FLOOKUP(globals c)(strlit "ws")=Some(ValWord w))in K'.
rewrite K in K';injection K' as<-.
assert(Eq:q=cache).
{ refine(Yba c hp top q cache(conj B'(conj V'(conj Str'(YL9 _ _ _ _ _ _ T')))) (conj B(conj V(conj Str(YL9 _ _ _ _ _ _ T))))_).
change(Yl c ws 32=panSem.Word(Yo q))in Sl';congruence. }
subst q;intros u m d size(-> & ->)Hit;destruct(proj2(proj2(Loc d size Hit)))as[Above|Below].
- exact(Clear ws cache(proj1 Cache)p r I base len Rel d size Hit Above).
- right;lia.
Qed.
Definition Yi0p {F}(s:state 64 F)lower ev rec msg watch:=forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->forall site args x body ls rt v z,lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->qbb s ev rec x ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yhzl(set_locals ls(dec_clock x))msg watch.
Lemma Yi0q {F}(s:state 64 F)lower ev rec msg watch: (forall h,reached Yz s opcode h ->Yj h=Yj s ->forall site x args ls,lreach opcode h site x ->YJ site(strlit "get_storage_original")args ->Yi0j(set_locals ls(dec_clock x))msg watch) -> (forall h,reached Yz s opcode h ->Yj h=Yj s ->forall site args x body ls rt v z,lreach opcode h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z -> (forall u ol,lreach opcode h Yqv u ->Yi0j(set_locals ol(dec_clock u))msg watch) ->Yi0j(set_locals ls(dec_clock x))msg watch) ->Yi0p s lower ev rec msg watch ->Yi0l s lower ev rec msg watch.
Proof.
intros Original Current Later h At Eq site f args x body ls rt v z Which Lex Here Frame En Run Low.
destruct Which as[<-|Rest].
- split;[intro;exact(Original h At Eq site x args ls Lex Here)|intro Bad;discriminate Bad].
- destruct Rest as[<-|[<-|[]]].
+split;[|intro Bad;discriminate Bad].
intros _. apply(Current h At Eq site args x body ls rt v z Lex Here En Run Low).
intros u ol Visit;exact(Original h At Eq Yqv u read_args ol Visit(conj eq_refl eq_refl)).
+split;[intros[Bad|Bad];discriminate Bad|].
intros _;exact(Later h At Eq site args x body ls rt v z Lex Here Frame En Run Low).
Qed.
End QcKZ.
Module QcKa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import extra.
Import QZ Que QT Qdz QU Qam QaG Qab QN Qak QaA QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yi0r {F}(s:state 64 F)child w:Ya s(strlit "child")child ->eval s(Cmp asm.Equal(YlN 160)(panLang.Const(n2w 0)))=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->Yl s child 160=panSem.Word(n2w 0).
Proof.
intros Kid Test B;cbn[eval]in Test.
destruct(eval s(YlN 160))as[[[err]| | ]|]eqn:Read;try discriminate Test.
change(Some(ValWord(if asm.word_cmp asm.Equal err(n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
cbn[asm.word_cmp]in Test;destruct(bool_decide(err=n2w 0))eqn:C in Test.
- apply bool_decide_spec in C;subst err.
exact(YlY _ _ _ _(QU.Ybj s _ _(n2w 160)Kid)Read).
- injection Test as<-;discriminate B.
Qed.
Lemma Yi0s {F}(mid ep:state 64 F)child:code mid=Yi ->YF mid child ->Yl mid child 160=panSem.Word(n2w 0) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->Yj ep=Yj mid.
Proof.
intros C Active Flag Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock mid))in*.
cbv[Yh guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(YdO _ _ _ _ _(fun x y v H=>YiM p eq_refl x y _ H)Body)as(m&Choose&End)end.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of Choose with context[eval en ?test]=>change test with(Cmp asm.NotEqual(Ybc(strlit "ev")160)(panLang.Const(n2w 0)))in Choose end.
cbn[eval]in Choose.
destruct(eval en(Ybc(strlit "ev")160))as[[[err]| | ]|]eqn:Read;try discriminate Choose.
pose proof(YlY _ _ _ _(YdQ en _ child 160 Active)Read)as E.
change(Yl mid child 160=panSem.Word err)in E;rewrite Flag in E;injection E as<-.
change(evaluate(panLang.Skip,en)=(None,m))in Choose.
rewrite evaluate_eqn in Choose;injection Choose as<-;reflexivity.
Qed.
End QcKa.
Module QMd.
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
Import QcH QbjW QbjV QbjX QbRb QZ QT QU Qaa Qap Qbk QaG QaV QQ Qzh Qac Qek QJ QaU Qaj QFo QcG QY QaR Qau QlS Qae Qby Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Lemma Yi0t {F}(x:state 64 F)bs tx msg fence first key:YgS x bs tx msg fence first key ->exists wide,Y7 x bs tx msg fence first wide/\Ycg 20 wide key.
Proof.
intros(Al&wide&Tables&Held);exists wide;split;[exact Tables|].
destruct Tables as(hp&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits key 24 Held)as(_&_&Bound);pose proof(w2n_lt hp).
split;[lia|];intros a(j&J& ->);exists key,24;split;[exact Held|].
unfold Qau.YD;rewrite(YoW key 20 j)by lia.
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.div_mod(w2n key+j)8 ltac:(lia)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(lia));lia.
Qed.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop).
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
  Definition Y0r(x:state 64 F):=exists key(wide:word 64->N->Prop),Ya x(strlit "addr")key/\ Y7 x bs tx msg fence first wide/\Ycg 20 wide key.
Definition YGc(root:prog 64):=forall x fin hp len v,reached root entry(Yh guestFn_set_code)x ->Y0r x ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->reg x/\Yav x ->reg fin/\Yav fin.
Definition Yi0u child:=exists pm key,Ya entry(strlit "child")child/\Ya entry(strlit "msg")pm/\ Yl entry pm 32=Word key/\w2n child+280<=w2n(pm+n2w 32)%w/\ YgS entry bs tx msg fence first key.
Theorem Yi0v(last:state 64 F)child r:mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet ->YF entry child ->YH child -> (forall v,r=Some(panSem.Return v) ->Yi0u child) ->YGc(Yh guestFn_create_finish) ->evaluate(Yh guestFn_create_finish,entry)=(r,last) ->Yah r ->lower<=clock last ->reg entry/\Yav entry ->reg last/\Yav last.
Proof.
intros M Owned Room Active ChildPlaced Targets Publish Run Flow Time Init.
set(P:=fun s:state 64 F=>reg s/\Yav s).
assert(P0:P entry)by exact Init.
assert(Heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy).
{ intros s((G&_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I(R&W);split;[exact(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
exact(YtH s t bs tx msg fence first owns h h(proj1 R)Fr W). }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as(pm&key&Ch&Ms&Cell&Above&Held).
destruct(YgqK entry last child pm ret M Active Ch Ms Run)as(len&c&done_&Visit&Narg&Small&_&Msg&_&Fee&Install&Back).
destruct(Heap _ P0)as(hp&H&Al&Cap).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yn c hp)by(unfold Yn;rewrite(proj1 Fee);exact H).
destruct(YgqM c done_ hp len ret Mc Hc Cap Narg Small Install)as(x&y&rv&Site&Code&Len&Limit&Fr&Gl&Body&Close& (m&addr&LocalMsg&Addr&Read) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(YW6 entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(YgqJ entry c x child _ Fee Gl High)as(_&Keep).
unfold Yl in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_&Roof&_);rewrite(Yq child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:Y0r x).
{ destruct(Yi0t entry bs tx msg fence first key Held)as(wide&Tables&Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YHm entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaP _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:reg x).
{ refine(YhJ entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M(proj1 Init)Owned Room Step _ _);rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia) (conj Rx(YtH entry x bs tx msg fence first owns _ _(proj1(proj1 Init))Step(proj2 Init))))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
apply(Move y last(YI _ _ _ _ Body(path_mapped _ _ _ _ M Hit)));[| | |exact Py].
+rewrite<-Back;exact(f_equal(@Yx _)Close).
+rewrite D,<-(f_equal(@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+rewrite B,<-(f_equal(@be _ _)Close:be done_=be y),Bi,(Qbk.reached_byte_order _ _ _ _ Visit);reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yg7I P child ChildPlaced Move Heap Transfer entry last err M(conj P0 Active)Run).
Qed.
End Registration.
Lemma Yi0w {F:Type}(entry:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop)root p y:reached root entry p y ->YGc entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns root ->YGc y lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns p.
Proof.
intros Path All x fin hp len v Hit.
exact(All x fin hp len v(reached_trans _ _ _ _ _ _ Path Hit)).
Qed.
End QMd.
Module QcKb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QF4 Qe0.
Import SiteTracker QFr QeS QtL QZ Qaq QN QT QU.
Import QbS9 Qzp QaG Qab QJ.
Import extra.
Import QbZ QlS QMd QcKa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yi0x {F}(e u:state 64 F)q args rec kind child pm:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 16=panSem.Word kind ->YF e child ->Yl e rec 40=panSem.Word pm ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "create_finish")args ->kind=n2w 2/\Yl e child 160=panSem.Word(n2w 0) /\Yj u=Yj e/\ args=[Var Local(strlit "msg");Var Local(strlit "child")] /\ Ya u(strlit "msg")pm/\Ya u(strlit "child")child.
Proof.
intros Cur Tag Active Field R Here.
destruct(decide(kind=n2w 2))as[Eq|Other].
2:{ exfalso;exact(QbS9.Yg9I e u q args rec kind Cur Tag Other R Here). }
split;[exact Eq|].
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;contradiction. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;unfold YF in Active;rewrite Active in Ev0;injection Ev0 as<-.
lazymatch type of Ev3 with eval ?sn _=Some ?a=>assert(T:a=ValWord pm)by(apply(YGJ sn rec 40 pm a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Field|exact Ev3])end.
subst v3.
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Br in Rb,Pb.
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(k&Test2&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(k=n2w 0)))eqn:Br2 in Ra,Pa.
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
split.
{ lazymatch type of Test2 with eval ?sn _=Some _=>refine(Yi0r sn child k _ Test2 Br2);unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity end. }
adv Pa Ra Here.
destruct(YfQe _ _ _ _ Ra)as[(-> & ->)|(p&s&Step&Sub)].
- split;[reflexivity|split;[exact(eq_sym(proj2 Here))|]].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
- inversion Step;subst;exfalso;pose proof(Ygi _ _ _ _ _ _ Sub Here)as I;vm_compute in I;exact I.
Qed.
Definition Yi0y {F}(e:state 64 F)bs tx msg fence first(child:word 64)rec:=exists kind pm,Yl e rec 16=panSem.Word kind/\Yl e rec 40=panSem.Word pm/\ (kind=n2w 2 ->Yl e child 160=panSem.Word(n2w 0) ->exists key,Yl e pm 32=panSem.Word key/\ w2n child+280<=w2n(pm+n2w 32)%w/\YgS e bs tx msg fence first key).
Theorem Yi0z {F}(e u:state 64 F)q args rec child bs tx msg fence first b ls rt:code u=Yi ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->YF e child ->Yi0y e bs tx msg fence first child rec ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "create_finish")args ->QJ.entry_call u(strlit "create_finish")args b ls rt ->let call:=set_locals ls(dec_clock u)in YF call child/\Yi0u call bs tx msg fence first child.
Proof.
intros C Cur Active(kind&pm&Tag&Field&Held)R Here(vs&V&L&_)call.
destruct(Yi0x e u q args rec kind child pm Cur Tag Active Field R Here)as(Eq&Clean&Frame& -> &Message&Kid).
destruct(Held Eq Clean)as(key&Cell&Above&Own).
cbn[extra.OPT_MMAP eval]in V;rewrite Message,Kid in V;injection V as<-.
assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(Yh guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split;[change(YF(Yj u)child);rewrite Frame;exact Active|].
exists pm,key;split;[reflexivity|split;[reflexivity|]].
split;[change(Yl(Yj u)pm 32=panSem.Word key);rewrite Frame;exact Cell|].
split;[exact Above|].
exact(YmF e call bs tx msg fence first key(Ya0 e call bs tx msg fence first Frame)Own).
Qed.
End QcKb.
Module QcKc.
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
Import QbZ Qup QXj QcE QZ Qdz QfD Qc8 Qaa Qap QbJ QaG Qab QcKa QcKb QN QlS Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition Yi10 {F}(en:state 64 F)bs tx msg fence first:=exists child rec parent,YF en child/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ memory en rec=panSem.Word parent/\YH child/\YH parent/\ Yi0y en bs tx msg fence first child rec.
Definition Yi11 {F}(pre:state 64 F)bs tx msg fence first:=forall child rec parent prev pm rest,YaC pre child rec((parent,prev)::rest) ->Yju pre rec parent prev(n2w 2)pm ->Yl pre child 160=panSem.Word(n2w 0) ->exists key,Yl pre pm 32=panSem.Word key/\ w2n child+280<=w2n(pm+n2w 32)%w/\YgS pre bs tx msg fence first key.
  Lemma Yi12 {F}(start pre a ep en:state 64 F)bs tx msg fence first:code a=Yi ->Yj a=Yj pre ->Yb4 start pre ->Yi11 pre bs tx msg fence first ->evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->Yj en=Yj ep ->Yk4 a ep ->Yi10 en bs tx msg fence first.
Proof.
intros C Same Bank Held Run Test Entry Protected.
pose proof(YpL pre a en(Ynq pre a Same) (YpL a ep en Protected(Ynq ep en Entry)))as Through.
destruct(Y0N start pre ep en Bank Test Entry Through)as(child&rec&parent&prev&kind&pm&rest&Chain&Link&_&Fc&_&_&_&Fp&_&Act&Cur&Par&_&Kind&Message).
exists child,rec,parent;refine(conj Act(conj Cur(conj Par(conj Fc(conj Fp _))))).
exists kind,pm;refine(conj Kind(conj Message _)).
intros Eq Clean;subst kind.
assert(Zero:Yl pre child 160=panSem.Word(n2w 0)).
{ unfold Yl in Clean;rewrite(proj1 Through)in Clean;[exact Clean|].
change(w2n Yy)with scratchStart.
destruct Fc as(Low&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(A:YF a child)by(change(YF(Yj a)child);rewrite Same;exact(proj1 Chain)).
assert(Z:Yl a child 160=panSem.Word(n2w 0))by(change(Yl(Yj a)child 160=panSem.Word(n2w 0));rewrite Same;exact Zero).
pose proof(eq_trans Entry(eq_trans(Yi0s a ep child C A Z Run)Same))as Frame.
destruct(Held child rec parent prev pm rest Chain Link Zero)as(key&Cell&Above&Al&Own).
exists key;split;[exact(eq_trans(f_equal(fun z:state 64 F=>Yl z pm 32)Frame)Cell)|].
split;[exact Above|exact(YmF pre en bs tx msg fence first key(Ya0 pre en bs tx msg fence first Frame)(conj Al Own))].
Qed.
End QcKc.
Module QiV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qlu QfZ QbcD QZ Qgp Qhh Qaa FrameIterationWork Qa3 QbJ QaG Qbp QaP Qbu QcKc Qb0 Qa2 Qih Qs7.
Open Scope N_scope.
Local Opaque evaluate.
Section Targets.
Context {F:Type}(bs tx msg fence first:word 64).
Local Abbreviation S:=(state 64 F).
Definition Yi13(s:S)p r:=Yl s r 16=panSem.Word(n2w 2) ->forall pm,Yl s r 40=panSem.Word pm ->exists key,Yl s pm 32=panSem.Word key/\ w2n(p:word 64)+280<=w2n(pm+n2w 32)%w/\Yci s bs tx msg fence first key.
Definition Yo4(s:S):=forall ev rec tail,YaC s ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->Yi13 s p r.
Lemma Yi14 s:Yo4 s ->Yi11 s bs tx msg fence first.
Proof.
intros Keys child rec parent prev pm rest Chain(_&_&Tag&Field)_.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag pm Field)as(key&Addr&Gap&Al&_&Held).
exists key;exact(conj Addr(conj Gap(conj Al Held))).
Qed.
Lemma Yi15(s:S):Yoy s ->Yo4 s.
Proof.
intros(e&r&E&R&Tag)ev rec tail(A&B&Ch).
rewrite E in A;injection A as<-;rewrite R in B;injection B as<-.
pose proof(YmQ _ e r _ Ch _(spill_root s e r Tag))as Eq.
injection Eq as ->;intros p q[Z|[]]T;injection Z as<- <-.
rewrite Tag in T;discriminate T.
Qed.
Lemma Yi16(s:S)ev rec tail:YaC s ev rec tail -> (forall p r,List.In(p,r)((ev,rec)::tail) ->Yi13 s p r) ->Yo4 s.
Proof.
intros(A&B&Chain)Good e r fs(E&R&Other).
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof(YmQ _ _ _ _ Chain _ Other)as Eq;injection Eq as<-;exact Good.
Qed.
Lemma Yi17(s t:S)ev rec tail root stack:nested_frames root stack((ev,rec)::tail) ->Yeu s t ev rec ->Yfz s t bs tx msg fence first ->forall p r,List.In(p,r)((ev,rec)::tail) ->Yi13 s p r ->Yi13 t p r.
Proof.
intros N Obs Pass p r I Old Tag pm Field.
pose proof(proj1(Yra _ _ _ _ _ N))as Links.
assert(Keep:forall i,List.In i Yayh ->Yl t r i=Yl s r i)by(intros i W;exact(Obs _(Links(p,r)I i W))).
rewrite Keep in Tag,Field by(cbn;tauto).
destruct(Old Tag pm Field)as(key&Cell&Above&Held).
exists key;split;[|exact(conj Above(YTV s t bs tx msg fence first key Pass Held))].
unfold Yl;rewrite Obs;[exact Cell|].
pose proof(YgXZ _ _ _ N ev rec(or_introl eq_refl)).
assert(High:w2n ev+280<=w2n(pm+n2w 32)%w).
{ destruct I as[E|J];[now injection E as<- <-|].
pose proof(proj1(Ymh _ _ _ _ _ N p r J)).
pose proof(YgXZ _ _ _ N p r(or_intror J));lia. }
split;[now right|intro Eq];rewrite Eq in High.
rewrite Yq in High by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma Yi18(s t:S)ev rec tail root stack:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yeu s t ev rec ->Yfz s t bs tx msg fence first ->Yo4 s ->Yo4 t.
Proof.
intros C N A R Obs Pass Old.
pose proof(proj1(Yra _ _ _ _ _ N))as Links.
apply(Yi16 t ev rec tail(conj A(conj R(YqU s t ev rec _ _(proj2(proj2 C))Links Obs)))).
intros p r I;exact(Yi17 s t ev rec tail root stack N Obs Pass p r I(Old ev rec tail C p r I)).
Qed.
Lemma Yi19(s t:S)child top parent prev tail root stack:YaC s child top((parent,prev)::tail) ->nested_frames root stack((parent,prev)::tail) ->YaC t parent prev tail ->Yeu s t parent prev ->Yfz s t bs tx msg fence first ->Yo4 s ->Yo4 t.
Proof.
intros C N Ct Obs Pass Old;apply(Yi16 _ _ _ _ Ct).
intros p r I;exact(Yi17 s t parent prev tail root stack N Obs Pass p r I(Old child top _ C p r(or_intror I))).
Qed.
Lemma Yi1A(s t:S)ev rec tail root stack child top:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YaC t child top((ev,rec)::tail) ->Yeu s t ev rec ->Yfz s t bs tx msg fence first ->Yi13 t child top ->Yo4 s ->Yo4 t.
Proof.
intros C N Ct Obs Pass New Old;apply(Yi16 _ _ _ _ Ct).
intros p r[Eq|I];[injection Eq as<- <-;exact New|].
exact(Yi17 s t ev rec tail root stack N Obs Pass p r I(Old ev rec tail C p r I)).
Qed.
  End Targets.
End QiV.
Module QgQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import FrameIterationWork Qa3 Qbp QaP QaH Qb7 Qay QJ Qab QN Qao Qkd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
  Inductive live_history {F}(Live:state 64 F->Prop)(s:state 64 F):state 64 F ->Prop:= |Yi1B:live_history Live s(Ydf s) |history_next x y:live_history Live s x ->Qbp.driver_prefix s x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Live x ->(Yam Yap y=true ->Live y) ->live_history Live s y.
Theorem Yi1C {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower: (forall x y:state 64 F,Yj y=Yj x ->Live x ->Live y) -> (forall x y:state 64 F,Yj y=Yj x ->Result x ->Result y) ->Live s ->Result s -> (forall x y j,(exists pre,Qbp.driver_prefix s pre/\live_history Live s pre/\Yam Yap pre=true/\x=dec_clock pre) ->reached driver s YR x ->evaluate(YR,x)=(None,y) ->source_work YA YR x=Some j ->lower<=clock y ->Live x ->Result y/\(Yam Yap y=true ->Live y)) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(Yaz YA driver s)as(k&W).
destruct(Yai4 s t rv k Run W)as(fin&j&Trace&End&_);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->Qbp.driver_prefix s u ->live_history Live s u ->reached driver s Yce u ->Result u ->(Yam Yap u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix History At Before More;[exact Before|].
destruct(Yfo x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YDr _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step(dec_clock x)y j' (ex_intro _ x(conj Prefix(conj History(conj On eq_refl))))Inside Iter Cost ltac:(lia) (Lf x(dec_clock x)eq_refl(More On)))as(R&L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|exact(history_next Live s x y History Prefix On Iter(More On)L)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter(or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace(prefix_entry s) (Yi1B Live s) (Yaxn s));[exact(Rf s(Ydf s)eq_refl R0)|intros _;exact(Lf s(Ydf s)eq_refl L0)].
Qed.
End QgQ.
Module Qlj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfL QU QaF FrameIterationWork QQ QaH Qac Qb4 QJ QFo QcG QkS QN Qae Qby Qcp QtD.
Import Qbp Qb7 QaP Qa3 Qt4 QbS QaC Qct Qaf Qab Qap QgQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Definition Yd4(Live:state 64 F->Prop) (s a:state 64 F)lower:=exists pre,Qbp.driver_prefix s pre/\Yam Yap pre=true/\ lower+1<=clock pre/\Yj a=Yj pre/\live_history Live s pre.
Definition Y0s(s:state 64 F)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Yd4 L s a lower ->L a ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd4 L s a lower ->L a ->L b).
Lemma Yi1D a out hp:mapped a ->owns packet bytes ->w2n msg+176<=w2n packet ->memaddrs out=memaddrs a ->be out=be a ->Yn a hp -> (forall k,List.In k Yjt ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) -> (forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->G a ->G out.
Proof.
intros Ma Owned Room Dom Byte H Keys Words(Reg&Links).
pose proof(proj1 Reg)as(h&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as<-.
assert(Frame:table_heap_frame a out hp hp).
{ constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words]. }
split.
+refine(YhJ a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(YtH a out bs tx msg fence first owns hp hp(proj1 Reg)Frame Links).
Qed.
Theorem Yi1E(s t:state 64 F)rv lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->Y0s s lower ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros M Owned Room Init(Finish&Other)Run Time.
assert(Gf:forall x y,Yj y=Yj x ->G x ->G y).
{ intros x y E(R&W);split;[exact(YgR x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y E W). }
assert(Lf:forall x y,Yj y=Yj x ->L x ->L y).
{ intros x y E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya9(Yj y)ev rec);now rewrite E]]]]. }
apply(Yi1C L G s t rv lower Lf Gf Init(proj1 Init));[|exact Run|exact Time].
intros x y j(pre&Prefix&History&On0& ->)At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(Yfo _ On0)as(w&_&_&Pos);lia. }
destruct(YbN6 driver s(dec_clock pre)y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
- assert(Origin:Yd4 L s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
destruct(Finish _ _ Site Done End Cut Origin(Lf _ _ Frame Before))as(Z& [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact Z]].
+intro On;destruct(Yfo _ On)as(w&Guard&Pos&_).
pose proof(YcJ(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybp(YaZ(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YVI a out Body)as(op&Fetch).
assert(Origin:Yd4 L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
assert(Next:L out).
{ destruct(classic(Ye6 a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Cut Origin La)].
destruct La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YH0 a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
split;[exact(Yi1D a out hp Ma Owned Room Dom Byte Ptr K W Ga)|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Driver.
End Qlj.
Module QcKd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QuE Qlu QbeA QCi QXZ QfZ QbgF QyV QbZ Qbdr QcE QZ Qgp Qhh QbJ QaG Qbu Qhb QJ Qab QiV Qa2 Qih.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Yi1F {F}(s t:state 64 F)bs tx msg fence first:Yj t=Yj s ->Yo4 bs tx msg fence first s ->Yo4 bs tx msg fence first t.
Proof.
intros Frame Keep ev rec tail(A&B&Ch)p r I Tag pm Field.
pose proof(f_equal(@memory _ _)Frame:memory t=memory s)as Mem.
rewrite(f_equal(@globals _ _)Frame:globals t=globals s)in A,B.
pose proof(Yhj t s _ _ _(eq_sym Mem)Ch)as Sp.
unfold Yl in Tag,Field;rewrite Mem in Tag,Field.
destruct(Keep ev rec tail(conj A(conj B Sp))p r I Tag pm Field)as(key&Cell&Gap&Held).
exists key;split;[unfold Yl;now rewrite Mem|].
exact(conj Gap(Yca s t bs tx msg fence first key(Ya0 s t bs tx msg fence first Frame)Held)).
Qed.
Section Switch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs tx msg fence first:word 64).
Local Abbreviation Keys:=(Yo4 bs tx msg fence first).
Lemma Yi1G(start s t:S)child top parent prev tail:Yb4 start s ->YaC s child top((parent,prev)::tail) ->YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->Yeu s t parent prev ->Yfz s t bs tx msg fence first ->Keys s ->Keys t.
Proof.
intros(ev&r&fs&root&stack&Ex&N&Spill&_)Chain.
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(YmQ _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
intros Act Cur Obs Pass Old.
refine(Yi19 bs tx msg fence first s t child top parent prev tail root stack0 Chain Sub _ Obs Pass Old).
split;[exact Act|split;[exact Cur|]].
inversion Ch as[|? ? a b k m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(rest&L);injection L as<- <- <-.
exact(YqU s t parent prev _ _ More(proj1(Yra _ _ _ _ _ Sub))Obs).
Qed.
End Switch.
End QcKd.
Module QcKe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import QcE Qj5 FrameIterationWork Qa3 Qbp QaP QaH Qay QJ QiV QN Qao.
Import QgQ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition Yi1H {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x ->Yb4 start y/\Yo4 bs tx msg fence first y.
Definition Yi1I {F}(start head:state 64 F)cut bs tx msg fence first(Live I:state 64 F->Prop) :=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x ->I x ->I y.
End QcKe.
Module QcKf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QKN QbR8 Qoy BBPc QcE Qaw QmM QeY Qb1 FrameIterationWork Qa3 QbS Qah Qcj Qbp QaP QQ QaH Qbu Qzh Qac Qhb Qai Qcc Qay Qb4 QDv QJ QcKe QiV QcKd QY QN QG Qao QbRB Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem Yi1J {F}(start s t:state 64 F)bs tx msg fence first hp j:mapped s ->Yb4 start s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some j ->Yo4 bs tx msg fence first s ->Yo4 bs tx msg fence first t \/YfEW s t j.
Proof.
intros M(ev&rec&tail&root&stack&Live&Nest&Spill&_)H Max Run W Old.
destruct(Ym9 s t j(proj1 M)Run W)as[Finish|(pc&u&b&k&Pc&Fetch&Call&Grade&End&Cost)].
{ right;now left. }
destruct(YrB(w2n b))eqn:Cb;[left|right;right;exists pc,b;auto].
set(en:=Ybp(YaZ s)pc)in*.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
pose proof(YeG s en ev rec eq_refl Live)as Entry.
destruct(Ye2F en u ev rec hp(w2n b)Cb Fetch M Fr Low Gap H Max Entry Call)as(Next&Obs).
destruct(YH0 en u ev rec hp b(or_introl(YfLF b Cb))Fetch M Fr Low Gap(proj1 Entry)H Max Call)as(_&Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Be&_).
pose proof(proj1 Next)as(Et&Ct&_).
pose proof(proj1 Entry)as(E&C&_).
refine(Yi1F u t bs tx msg fence first End _).
refine(Yi18 bs tx msg fence first en u ev rec tail root stack(conj E(conj C(Yhj s en ev rec _ eq_refl Spill)))Nest Et Ct Obs _(Yi1F s en bs tx msg fence first eq_refl Old)).
intros owns R;exists owns;split;[|auto].
pose proof R as(h&os&fs&ws&Ptr&Al&_).
assert(He:Yn en hp)by exact H.
unfold Yn in Ptr,He;rewrite He in Ptr;injection Ptr as<-.
refine(YHm en u bs tx msg fence first hp hp owns R H _ Al(conj(N.le_refl _)Max)_ _ D Be Keep).
- unfold Yn;rewrite Keys;[exact He|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
Qed.
Definition Yi1K {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x ->YfEW(dec_clock x)y j ->Yb4 start y/\Yo4 bs tx msg fence first y.
Theorem Yi1L input ctxt s0 k lower head bs tx msg fence first Inv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Yi1K start head lower bs tx msg fence first Inv ->Yi1H start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(classic(YfEW(dec_clock x)y j))as[Rest|Placed].
{ exact(Other x y j Past On Run Next Lx Ly Cut W Bank Keys Rest). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
split.
- refine(Yg5M input ctxt s0 k lower head x y j D U P At Past On Run Cut Bank W _ _).
+intros pc u op a Pc Site Body End Fetch _ Miss Live.
assert(Check:YrB(w2n op)=true).
{ destruct(YrB _)eqn:E;[reflexivity|exfalso;apply Placed;right;exists pc,op;auto]. }
assert(Ex:w2n op=231 \/w2n op=232).
{ apply(Yg5P op Check);intros[Test|Range];apply Miss;[left;left;exact Test|right;exact Range]. }
unfold w2w in Fetch;destruct Ex as[E|E];rewrite E in Fetch.
*exact(Yg5Z false a u(path_mapped _ _ _ _ M Site)Fetch Body Live).
*exact(Yg5Z true a u(path_mapped _ _ _ _ M Site)Fetch Body Live).
+intros[[[Cases _]_]_];exfalso;apply Placed.
destruct Cases as[[Cl|[Cases _]]_];[now left|].
destruct Cases as[Done|(pc&b&Pc&Fetch&Bad&_)];[now left|right;exists pc,b;auto].
- pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(Yme start x Yce lower M(Yaa _ _ _ D)U P eq_refl Visit ltac:(lia))as(hp&fp&sp& (H&_) &_&Max&_).
destruct(Yi1J start(dec_clock x)y bs tx msg fence first hp j(path_mapped _ _ _ _ M Visit)(Yg5H start x Bank)H Max Run W(Yi1F x(dec_clock x)bs tx msg fence first eq_refl Keys))as[End|Fail].
+exact End.
+contradiction.
Qed.
End QcKf.
Module QcKg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlE QbRC BBPc QbSg QcE QJA QOs QmM QeY Qb1 QaF Qcm FrameIterationWork Qa3 Qap QbS QaG QbD Qah Qcj QbRA QVL Qbp QaP QQ QaH Qbu QkJ Qb7 Qac Qhb Qai Qay Qb4 QDv QJ QcKf QiV QcKd Q6B QY QN QG Qao.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Lemma Yi1M input ctxt s0 k a u ev rec(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->w2n op=86 \/w2n op=87 \/w2n op=53 ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yad a ev ->evaluate(Yz,a)=(None,u) ->YdX a u ev rec/\Yad u ev.
Proof.
intros D start Site Fetch Byte M Fr Gap Live Buf Run.
assert(Entry:YIh a)by(exists ev,rec;exact(conj Fr(conj Gap(conj(proj1 Live)Buf)))).
assert(Both:YdX a u ev rec/\YIh u).
{ pose proof Fetch as F0;unfold w2w in Fetch.
destruct Byte as[Eq|[Eq|Eq]];rewrite Eq in Fetch.
- exact(conj(YfKC false a u ev rec Fetch M Fr Gap Live Run) (Yg5W false a u M Fetch Run Entry)).
- exact(conj(YfKC true a u ev rec Fetch M Fr Gap Live Run) (Yg5W true a u M Fetch Run Entry)).
- exact(conj(YfLC input ctxt s0 k a u ev rec D Site Fetch M Fr Gap Live Run) (Yg5h input ctxt s0 k a u op D Site F0 ltac:(rewrite Eq;right;now left)M Run Entry)). }
destruct Both as(B&p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact(conj B Out).
Qed.
Definition Yi1N {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x ->YfX6(dec_clock x)y j ->Yb4 start y/\Yo4 bs tx msg fence first y.
Theorem Yi1O input ctxt s0 k lower head bs tx msg fence first Inv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Yi1N start head lower bs tx msg fence first Inv ->Yi1K start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.
intros Bad.
destruct(classic(YfX6(dec_clock x)y j))as[Rest|Small].
{ exact(Other x y j Past On Run Next Lx Ly Cut W Bank Keys Rest). }
assert(NC:~YbS(dec_clock x)y j)by(intro H;apply Small;now left).
destruct Bad as[C|(pc&b&Pc&Fetch&Check)];[contradiction|].
assert(Byte:w2n b=86 \/w2n b=87 \/w2n b=53).
{ destruct(classic(w2n b=86 \/w2n b=87 \/w2n b=53))as[Yes|N];[exact Yes|exfalso];apply Small;right;exists pc,b;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
split.
- refine(YgAu input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
exact(Yi1M input ctxt s0 k _ u ev rec b D Site Fetch Byte Ma Fr Gap Live Buf Call).
- pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qb7.Yfo x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(Yg5L _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(q&u&Q&Site&Call& ->)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(Yaz YA Ybo mid)as(j' &J').
apply(YCC(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeG x a ev rec eq_refl Live)as Entry.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(Yi1M input ctxt s0 k a u ev rec b D Site Fetch Byte Ma Fr Gap Entry Buf Call)as((End&Obs) &_).
pose proof(proj1 End)as(Et&Ct&_);pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi1F u(Yku(dec_clock x)u pc)bs tx msg fence first eq_refl _).
refine(Yi18 bs tx msg fence first a u ev rec tail root stack(conj E(conj Cur(Yhj x a ev rec _ eq_refl Spill)))Nest Et Ct Obs _(Yi1F x a bs tx msg fence first eq_refl Keys)).
assert(Pr:Ye6 a b).
{ left;right;right;right;destruct Byte as[J|[J|J]];[right;left;exists false|right;left;exists true|left];exact J. }
intros owns R;exists owns;split;[|auto].
exact(proj1(YfLE a u ev rec b bs tx msg fence first owns Pr Fetch Ma Fr(YcS a ev rec Entry)Gap(proj1 Entry)Call R)).
Qed.
End QcKg.
Module QcKh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRC QMI QAx QMC Qlu QbSg Qf3 QcE QOs QmM QeY Qb1 QaF Qcm FrameIterationWork Qa3 Qap QbS Qam QaG Qah Qcj Qbp QaP QQ QaH Qbu Qb7 Qac Qhb Qai Qay QlP QJ Qab QcKg QiV QcKd QY QN QG Qao QVr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition Yi1P(b:word 8):=Ylf b \/w2n b=64 \/w2n b=92.
Lemma Yi1Q input ctxt s0 k lower head x y j pc(b:word 8)bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x -> ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->Yi1P b -> (forall a u,Yj a=Yj x ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) ->Yfz a u bs tx msg fence first) ->Yb4 start y/\Yo4 bs tx msg fence first y.
Proof.
intros D start U P At Past On Run Cut W Bank Keys NC Pc Fetch Ar Pass.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Member:List.In(w2n b)YfTF).
{ destruct Ar as[[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]]|[->| ->]];unfold YfTF;cbn[List.In];tauto. }
assert(Watch:forall u ev rec,let a:=Ybp(YaZ(dec_clock x))pc in reached QG.entry_call start Yz a ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->evaluate(Yz,a)=(None,u) ->YdX a u ev rec).
{ intros u ev rec a Caller M0 Fr Gap L Call.
destruct Member as[B|[B|Arith]].
- change(eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
exact(YfSw input ctxt s0 k _ u ev rec D Caller Fetch M0 Fr Gap L Call).
- change(eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
exact(YfLC input ctxt s0 k _ u ev rec D Caller Fetch M0 Fr Gap L Call).
- assert(C:Y1V(w2w b)=true)by(exact(proj1(forallb_forall _ _)arithmetic_bank_bytes(w2n b)Arith)).
exact(YWI input ctxt s0 k _ u ev rec(w2w b)D Caller C Fetch M0 Fr Gap L Call). }
split.
- refine(YgAu input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
pose proof(Watch u ev rec Site Ma Fr Gap Live Call)as B.
split;[exact B|].
destruct(Yg5h input ctxt s0 k _ u b D Site Fetch Member Ma Call(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 Live)Buf))))))as(p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact Out.
- pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qb7.Yfo x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(Yk6 _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
destruct(Ym9 _ _ _(proj1 Mi)Run W)as[Finish|(q&u&byte&cost&Q&_&Call&_&End&_)];[contradiction|].
rewrite Pc in Q;injection Q as<-.
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeG x a ev rec eq_refl Live)as Entry.
pose proof(YcS a ev rec Entry)as Small.
destruct(Watch u ev rec Site Mi Fr Gap Entry Call)as((Et&More) &Obs).
pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi1F u y bs tx msg fence first End _).
refine(Yi18 bs tx msg fence first a u ev rec tail root stack(conj E(conj Cur(Yhj x a ev rec _ eq_refl Spill)))Nest(proj1 Et)(proj1(proj2 Et))Obs _(Yi1F x a bs tx msg fence first eq_refl Keys)).
exact(Pass a u eq_refl Site Fetch Call).
Qed.
Import HostMemory.
Definition Yi1R {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x -> (YbS(dec_clock x)y j \/exists pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) /\ YrB(w2n b)=false/\w2n b<>86/\w2n b<>87/\w2n b<>53/\~Yi1P b) ->Yb4 start y/\Yo4 bs tx msg fence first y.
Theorem Yi1S input ctxt s0 k lower head bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head -> (forall x a u(b:word 8),Live x ->Yi1P b ->Yj a=Yj x ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) ->Yfz a u bs tx msg fence first) ->Yi1R start head lower bs tx msg fence first Live ->Yi1N start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Pass Other x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbS(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc&b&Pc&Fetch&Bad&J&Ji&Data)];[contradiction|].
destruct(classic(Yi1P b))as[Ar|Not].
- exact(Yi1Q input ctxt s0 k lower head x y j pc b bs tx msg fence first D U P At Past On Run Cut W Bank Keys NC Pc Fetch Ar(fun a u=>Pass x a u b Lx Ar)).
- apply Other;right;exists pc,b;tauto.
Qed.
End QcKh.
Module QcKi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbEY BBCopy QbSg QfY QbZ QcE QbRG Qaw QmM QeY Qb1 Qan QaF Qcm FrameIterationWork Qa3 Qap QbS Qam QaG QbD Qah Qcj QbRI Qmq Qbp QaP QQ QbRH QaH QVn QWY QHV Qbu Qb7 QbRF Qac Qhb Qai Qcc Qay QlP QJ QcKh QiV QcKd QY QaR QN QG Qao Qku Qae Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Lemma Yi1T input ctxt s0 k a u v ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->Ynd a v ->eval a Yar=Some(ValWord(n2w v)) ->evaluate(Yz,a)=(None,u) ->mapped a ->YZ a ->YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YdX a u ev rec/\Yad u ev.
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
Lemma Yi1U input ctxt s0 k lower head x y j pc(b:word 8)bs tx msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x -> ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->Ynd(Ybp(YaZ(dec_clock x))pc)(w2n b) ->w2n YG<=w2n bs ->Y7 x bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yb4 start y/\Yo4 bs tx msg fence first y.
Proof.
intros D start U P At Past On Run Cut W Bank Keys NC Pc Fetch Test Sponge R Prefix.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
split.
- refine(YgAu input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
exact(Yi1T input ctxt s0 k _ u(w2n b)ev rec D M Site Test Fetch Call Ma Arena Live Buf Fr Gap).
- pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qb7.Yfo x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(Yk6 _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
destruct(Ym9 _ _ _(proj1 Mi)Run W)as[Finish|(q&u&byte&cost&Q&_&Call&_&End&_)];[contradiction|].
rewrite Pc in Q;injection Q as<-.
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeG x a ev rec eq_refl Live)as Entry.
pose proof(YcS a ev rec Entry)as Small.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Arena:YZ a)by exact(Yme start x Yce lower M(Yaa _ _ _ D)U P eq_refl Visit ltac:(lia)).
destruct(proj1(Yi1T input ctxt s0 k a u(w2n b)ev rec D M Site Test Fetch Call Mi Arena Entry Buf Fr Gap))as((Et&More) &Obs).
pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi1F u y bs tx msg fence first End _).
refine(Yi18 bs tx msg fence first a u ev rec tail root stack(conj E(conj Cur(Yhj x a ev rec _ eq_refl Spill)))Nest(proj1 Et)(proj1(proj2 Et))Obs _(Yi1F x a bs tx msg fence first eq_refl Keys)).
pose proof(Ya0 x a bs tx msg fence first eq_refl owns R)as Ra.
pose proof Ra as(hp&old&fresh&warm&Hp&Al&Max&_).
destruct(YgEV input ctxt s0 k a u(w2n b)ev rec hp D Site Test(YVU start a M(Yaa guestAst _ s0 D)Site)Mi Arena Entry Buf Fetch Fr Small Gap Hp Max Call)as(_&Ks&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
intros extra T;exists extra;split;[|auto].
refine(YfSu a u bs tx msg fence first extra owns(w2n bs)T Ra Prefix(N.le_refl _)_ _ _ Dom Be _).
+apply Ks;cbn;tauto.
+apply Ks;cbn;tauto.
+apply Ks;cbn;tauto.
+intros h H addr Low Bound;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;apply Keep;lia.
Qed.
Import HostMemory.
Definition Yi1V {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x -> (YbS(dec_clock x)y j \/exists pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) /\ YrB(w2n b)=false/\w2n b<>86/\w2n b<>87/\w2n b<>53/\~Yi1P b/\ ~Ynd(Ybp(YaZ(dec_clock x))pc)(w2n b)) ->Yb4 start y/\Yo4 bs tx msg fence first y.
Theorem Yi1W input ctxt s0 k lower head bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop) (owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) -> (forall x,Live x ->Y7 x bs tx msg fence first owns) ->Yi1V start head lower bs tx msg fence first Live ->Yi1R start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Sponge Prefix Tables Other x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbS(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc&b&Pc&Fetch&Bad&J&Ji&Data&Ar)];[contradiction|].
destruct(classic(Ynd(Ybp(YaZ(dec_clock x))pc)(w2n b)))as[Test|Not].
- exact(Yi1U input ctxt s0 k lower head x y j pc b bs tx msg fence first owns D U P At Past On Run Cut W Bank Keys NC Pc Fetch Test Sponge(Tables x Lx)Prefix).
- apply Other;right;exists pc,b;tauto.
Qed.
End QcKi.
Module Q1F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlE Qfa BBPc QbSg QfY QM7 Qf3 QcE QmM QeY Qb1 QaF Qcm FrameIterationWork Qa3 Qap QbS Qam QaG QbD Qah Qcj Qbp QaP QQ QaH Qbu QkJ Qb7 Qfx Qac Qhb Qai Qay QDb Qb4 QDv QJ QiV QcKd QcKi QY QN QbRD Q8y Qf4 QG Qao Qw4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Lemma payment_rejected {F}(a u:state 64 F)ev rec(b:word 8):Ytg a b \/Ys1 a b ->eval a Yar=Some(ValWord(w2w b)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yad a ev ->evaluate(Yz,a)=(None,u) ->YdX a u ev rec/\Yad u ev.
Proof.
intros[Early|Short]Fetch M Fr Gap L Buf Call.
- exact(conj(Yfet a u ev rec b Early Fetch M Fr Gap L Call) (Yfeu a u ev rec b Early Fetch M Fr Gap L Buf Call)).
- pose proof Short as(other&Active&Test).
pose proof(proj1(proj1 L))as Ev;unfold YF in Active,Ev;rewrite Ev in Active;injection Active as<-.
pose proof(Yg2l a u ev rec b M Fr Gap L Test Fetch Call)as B.
split;[exact B|].
destruct(Yg5k a u b M Short Fetch Call(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact Out.
Qed.
Lemma Yi1X(b:word 8):YrB(w2n b)=false ->w2n b<>86 ->w2n b<>87 ->w2n b<>53 ->~YerW b.
Proof.
intros Bad J Ji Data.
unfold YrB,YdCE,YdBU in Bad.
repeat rewrite orb_false_iff in Bad.
repeat rewrite N.eqb_neq in Bad.
destruct Bad as((Ex&Sw) &NotSwap&Push&Effect).
intros[C|[P|[S|[D|[([] &Jump)|([] &X)]]]]].
- change(Yyl YcN 3(w2w b)=false)in Effect;congruence.
- apply andb_false_iff in Push;destruct Push as[H|H];apply N.leb_gt in H;lia.
- apply andb_false_iff in NotSwap;destruct NotSwap as[H|H];apply N.leb_gt in H;lia.
- contradiction.
- exact(Ji Jump).
- exact(J Jump).
- exact(Sw X).
- exact(Ex X).
Qed.
Import HostMemory.
Definition Yi1Y {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x -> (YbS(dec_clock x)y j \/exists pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) /\ let a:=Ybp(YaZ(dec_clock x))pc in ~Ye6 a b/\YgEX a(w2n b) /\~Ynd a(w2n b) /\ reached driver head Yz a/\ exists u,evaluate(Yz,a)=(None,u) /\y=Yku(dec_clock x)u pc) ->Yb4 start y/\Yo4 bs tx msg fence first y.
Theorem Yi1Z input ctxt s0 k lower head bs tx msg fence first Inv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Yi1Y start head lower bs tx msg fence first Inv ->Yi1V start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.
intros Cases;specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbS(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc&b&Pc&Fetch&Bad&J&Ji&Data&Ar&Read)];[contradiction|].
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yck head x Past)as Visit.
destruct(Qb7.Yfo x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Inside))as Mi.
destruct(Yg5L _ head(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(q&u&Q&Site&Call&End)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(Yaz YA Ybo mid)as(j' &J').
apply(YCC(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
destruct(classic(Ytg a b \/Ys1 a b))as[Reject|OK].
2:{ assert(No:~Ye6 a b)by(intros[Price|R];[exact(Yi1X b Bad J Ji Data Price)|contradiction]).
pose proof(YgBh a b(fun H=>Ar(or_introl H)) (fun H=>Ar(or_intror(or_introl H))) (fun H=>Ar(or_intror(or_intror H)))No)as K.
apply Other;right;exists pc,b.
exact(conj Pc(conj Fetch(conj No(conj(YgEY a _ Read K)(conj Read(conj Site(ex_intro _ u(conj Call End)))))))). }
split.
- refine(YgAu input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros v Here E Ma Arena ev rec Live Buf Fr Gap.
exact(payment_rejected a v ev rec b Reject Fetch Ma Fr Gap Live Buf E).
- subst y.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeG x a ev rec eq_refl Live)as Entry.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Site))as Ma.
destruct(payment_rejected a u ev rec b Reject Fetch Ma Fr Gap Entry Buf Call)as((End&Obs) &_).
pose proof(proj1 End)as(Et&Ct&_);pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi1F u(Yku(dec_clock x)u pc)bs tx msg fence first eq_refl _).
refine(Yi18 bs tx msg fence first a u ev rec tail root stack(conj E(conj Cur(Yhj x a ev rec _ eq_refl Spill)))Nest Et Ct Obs _(Yi1F x a bs tx msg fence first eq_refl Keys)).
assert(Pr:Ye6 a b)by(now right).
intros owns R;exists owns;split;[|auto].
exact(proj1(YfLE a u ev rec b bs tx msg fence first owns Pr Fetch Ma Fr(YcS a ev rec Entry)Gap(proj1 Entry)Call R)).
Qed.
End Q1F.
Module Qo1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QfY QeJ QcE QaF Qcm FrameIterationWork Qa3 QbS Qam Qbp QaP QaH QkJ Qay Qb4 QJ Qab Qlj QiV QgQ QN Qao Qa2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition payment_history {F}(Live:state 64 F->Prop)head x:=Live x/\live_history Live head x.
Lemma Yi1a {F}(Live:state 64 F->Prop)head x:live_history Live head x ->live_history(payment_history Live head)head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- refine(history_next _ _ a b IH Past On Run(conj La H)_).
intros More;exact(conj(Lb More)(history_next _ _ a b H Past On Run La Lb)).
Qed.
Definition Yi1b {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x -> (YbS(dec_clock x)y j \/exists pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) /\ let a:=Ybp(YaZ(dec_clock x))pc in ~Ye6 a b/\List.In(w2n b)Yf2/\~Ynd a(w2n b) /\ reached driver head Yz a/\ exists u,evaluate(Yz,a)=(None,u) /\y=Yku(dec_clock x)u pc) ->Yb4 start y/\Yo4 bs tx msg fence first y.
End Qo1.
Module QcKj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbIr QbIm QbIa QbFj QbIb QbFk QbIn QT Qa4 QeY FirstDirectRows QwW Qap QFc QbOQ QgJ QaV QsI Qj7 QdJ QQ Qba Qf2 Qij QdF QJ QN SiteTracker Qaz Qbz Qad.
Import Qac Qs4 Qaa QZ Qbf QbO7 Qdx Qfz Qkh Qaj Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Import ListNotations.
Local Example warm_globals:forallb(fun k=>call_global_check k(enabled(YHB k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Import Qaq QmM QcJy QcKC QcKL QP3.
Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Ygf,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition Yi1c {F}(h:state 64 F)(rec:word 64)bs pl rows n bo arr tx log builder msg fence first ev:=forall site x args b ls rt z v,lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->sinv bs pl rows n bo arr tx log builder msg fence first ev x ->YdX h x ev rec ->Yhzy(set_locals ls(dec_clock x))msg.
Theorem Yi1d {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev ->Yi1c h rec bs pl rows n bo arr tx log builder msg fence first ev ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->qbb h ev rec t/\Yl t msg 32=Yl h msg 32.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames World Live Run Good.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
assert(Off:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Low:w2n(msg+n2w 32)%w+8<=scratchStart)by lia.
set(Q:=fun y:state 64 F=>qbb h ev rec y/\Yl y msg 32=Yl h msg 32).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y _ Eq _ _(B&Ptr);split;[exact(YqP h x y ev rec Eq B)|unfold Yl;rewrite(f_equal(@fst _ _)Eq:memory y=memory x);exact Ptr]).
refine(Y1j(Yh guestFn_op_sload)h Q Move Yhyl _ M Yhym r t(conj Live eq_refl)Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold Yhyl in Ch;apply orb_true_iff in Ch as[Other|Ch].
{ apply orb_true_iff in Other as[Stack|Read].
- apply Ytz;intros x b ls rt o z At(W&Ptr)En Body Flow.
split;[exact(YX5 _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At W En Body Flow)|].
destruct(YYo x ev rec _ Fr Gap(proj1(proj1 W))Low)as(Clear&_&Sx).
exact(eq_trans(proj2(proj2(YD9 _ h ev rec _ _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Sx En Body Flow)))Ptr).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Y8 _ _ _ _ At)) (Yb3 5 f Read vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W). }
unfold Yhyk in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W&Keep)En Body Flow.
pose proof(YcS x ev rec(proj1(proj1 W)))as Floor.
destruct(Yxe guestFn_op_sload h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
split;[|rewrite<-Keep;apply Words;right;lia].
refine(YDV h x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W&Keep)En Body Flow.
pose proof(YcS x ev rec(proj1(proj1 W)))as Floor.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeU f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
pose proof(All _ _(Y8 _ _ _ _ At))as K.
destruct(YLe(set_locals ls(dec_clock x))z v(YE bs)C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
split;[|rewrite<-Keep;apply Words;right;destruct Order;lia].
refine(YDV h x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+destruct(Yfh7 h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(YgW x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Yxg)as ->.
split.
2:{ exact(eq_trans(Yhzd(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first ev v Mx Fr E K Links Order R' Body)Keep). }
refine(YDV h x z ev rec Fr Gap _ _(proj1 W)(proj2 W)).
-- intros k In;exact(YbU k _(@Yoh F k)_(proj1(forallb_forall _ _)warm_globals k In) (set_locals ls(dec_clock x))z _ C Body).
-- intros addr A;exact(YfZA(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx R' E Fr Links K Order Body addr(N.le_trans _ _ _ Floor A)).
*pose proof(Frames site x args b ls rt z v At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(World site x args b ls rt z v At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as Wsite.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YfgB(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
split.
2:{ exact(eq_trans(Yhzz(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first v Mx R' K Order Wsite Body)Keep). }
refine(YDV h x z ev rec Fr Gap _ _(proj1 W)(proj2 W)).
-- exact(YfhG(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YfZE(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v Mx R' K Order(YcS x ev rec(proj1(proj1 W))) (YfgL(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)Mx R' K Order(YcS x ev rec(proj1(proj1 W)))H)Body).
Qed.
End QcKj.
Module QcKk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QgA QZ QT Qag QhH QeY Qb1 Qan QaF Qap QaG QbD Qah Qa6 Qzs Qyf Qj7 Qs4 QcKA QdJ QQ Qac Qdf QJ Qab Qaj QP3 QcKj QQz QY QN QG Qaz Qbz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")YdE Yz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi1e input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YaE s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n bs ->storage_read_frames s ev rec ->(forall h,reached Yz s(Yh guestFn_op_sload)h ->Yj h=Yj s ->Yi1c h rec bs pl rows n bo arr tx log builder msg fence first ev) ->Yl t msg 32=Yl s msg 32.
Proof.
intros D start Site Fetch Run St Buf Fr Gap(e&rr&a&b&_&_&_& (E0&_) &L)Sponge Frames World.
pose proof St as((A0&_) &_).
unfold YF in E0,A0;rewrite A0 in E0;injection E0 as<-.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(YhzI s msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 L)Sponge). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YYo s ev rec _ Fr Gap St Below)as(_&Hand&_).
refine(YZu Yz s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap(YcS s ev rec St)Hand _ Run).
intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:qbb s ev rec h)by exact(Yho s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf)).
pose proof(Ynt s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
assert(All:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u A;pose proof(reached_trans _ _ _ _ _ _ At A)as R.
destruct(Ykt input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(KeyH:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key. }
pose proof(Yi1d h z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mh Rh(proj1(proj1(proj1(proj1 Live))))Fr Gap KeyH ltac:(change sourceBase with 2701131776 in Lo;lia)Space All Order(Frames h At E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh) (World h At E) (conj(conj(proj1(proj1 Live))(fun addr _=>eq_refl))(proj2 Live))Body Flow)as(((Stack&Obs) &Bz) &Slot).
refine(Y1d z ev rec _ _ Below Stack _).
unfold Yl in Slot;rewrite(f_equal memory E:memory h=memory s)in Slot.
exact Slot.
Qed.
End QcKk.
Module QcKl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q1K Qju QbIl QbIm QbUF QbFk QT QhH QBS Qsm Qb1 QaF Qap Qah Qzs Qyf QgJ QdJ QQ Qac Qai Q6S Qaq QJ Qab Qaj QcKj QcKN QY QaJ QN Qat SiteTracker QG Qae Qcr.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Import list.
Import ListNotations.
Local Opaque evaluate.
Definition Yi1f {F}(s:state 64 F)msg:=forall hp ws item,YbY s hp ws item ->w2n ws<=w2n msg/\Yau(Yi03 msg)item.
Theorem Yi1g input ctxt s0 k lower sys ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->YaE sys ev rec ->YH ev ->Y5I start sys ev rec ->Yi1f(Yj sys)msg ->forall h,reached Yz sys(Yh guestFn_op_sload)h ->Yj h=Yj sys ->forall bs pl rows n bo arr tx log builder fence first,Yak h bs pl rows n bo arr tx log builder msg fence first ->Yi1c h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start Site U P Cut St Fr(bs&pl&rows&n&bo&arr&tx&log&builder&other&fence&first&a&b&L&Head)Gap h At E b1 p1 r1 n1 o1 a1 t1 l1 g1 f1 i1 R1 site x args bd ls rt z v Lex Call En Run _ _.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k sys D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Ynt sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Ykt input ctxt s0 k sys _ _ D Site At)as(block&B&Sk).
rewrite(Yvm sys h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals sys)by exact(f_equal(@globals _ _)E).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ydb _ _ _ _(proj1 Mh)Lex)as C.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Ygf,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(Yh guestFn_op_sload)h Ygf(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Y8 _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->]; [eapply called_run|eapply bound_run];exact En. }
refine(Yi07 input ctxt s0 k lower sys _ msg D Site(reached_trans _ _ _ _ _ _ At Enter)U P Cut _).
intros y Inside.
pose proof(reached_trans _ _ _ _ _ _ Enter(Y8 _ _ _ _ Inside))as ToY.
destruct R1 as(h0&_&_&_&Ptr&_&Bound&_&_&_&Size0&First0&_).
destruct(YgHa h y h0(proj1 Mh)Ptr Bound ToY)as(top&Htop&Grow&Max).
destruct(Head kb Key)as(ws&item&Work&_&Prefix).
destruct(proj1 Prefix)as(oldhp&_&_&_&_&Ready0).
destruct(Gap oldhp ws item Ready0)as(Low&Sep).
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
rewrite<-E in Prefix.
pose proof(YfZT(Yj h)h ws item kb bs pl rows n bo arr tx log builder other fence first Prefix ltac:(lia)Space Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YUr h bs pl rows n bo arr tx log builder other fence first ev kb a b Rh ltac:(lia)Space)as Ready.
destruct(QbIl.Yfh6 h bs pl rows n bo arr tx log builder other fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))Kb ltac:(lia)Space Sk Order Ready x site(strlit "get_storage")args Lex Call(or_intror eq_refl))as((_&_& (_&Skx) &_) &Out).
pose proof(proj1(proj2 Input))as Apart.
pose proof(YfZP x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder other fence first(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Layout.
destruct(YfZQ(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder other fence first Ycy[Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter)Apart Layout Skx Order Inside(conj eq_refl eq_refl))as(last&Heap&_&Limit&_&Cache).
unfold Yn in Htop,Heap;rewrite Htop in Heap;injection Heap as<-.
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj Low(conj _ Sep))))));lia.
Qed.
Import QZ Qan QcKB QcKk QbD QgA.
Theorem Yi1h input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YaE s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->Y5I start s ev rec ->Yi1f(Yj s)msg ->Yl t msg 32=Yl s msg 32.
Proof.
intros D start Site Fetch Run St Buf Fr Gap Warm Sponge U P Time Head Apart.
pose proof(YhzZ input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
refine(Yi1e input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first D Site Fetch Run St Buf Fr Gap Warm Sponge(YhzY input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)_).
intros h At E.
refine(Yi1g input ctxt s0 k lower s ev rec msg D Site U P _ St Fr Head Apart h At E bs pl rows n bo arr tx log builder fence first _).
- rewrite Run;exact Time.
- destruct Warm as(e&r&aa&ak&_&_&_&_&L).
exact(proj1(Ynt s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)).
Qed.
End QcKl.
Module QcKm.
Import Q6z.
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
Import QZ QT QU QgH Qb1 QaF Qaa Qap QaV Qfp QQ Qbc Qay QJ Qab Qaj Qgz QN QJ8 Qao QfP.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem Yi1i {F}(s t:state 64 F)ev rec l op name body: (exists n,Ygr(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->FLOOKUP Yi name=Some([], (body,One)) ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall h y o,reached Yz s(body)h ->Yj h=Yj s ->evaluate(body,h)=(o,y) ->Yah o ->placeP y ev rec l) ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Route Fn Fetch M Fr Gap WW Call.
pose proof(Yjn _ s s t(n2w op)(proj1 M)(reached_root Yz s)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Action:forall z r,evaluate(dispatcher,Ya2 s(n2w op))=(r,z) ->Yah r ->placeP z ev rec l).
{ intros z r Run Fl.
assert(Done:forall h t' o,reached Yz s(body)h ->Yj h=Yj s ->evaluate(body,h)=(o,t') ->Yj z=Yj t' ->QaV.Yah o ->placeP z ev rec l).
{ intros h t' o At En Exec End Flow.
exact(placeP_data t' z ev rec l(f_equal(@Yx _)End) (WW h t' o At En Exec Flow)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YBO _ s(Ya2 s(n2w op))z op _ _ rv Route Fn(proj1 M)Hop DL Run)as(h&t' &value&At&En&Exec&End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YBN _ s(Ya2 s(n2w op))z op _ _ exn Route Fn(proj1 M)Hop DL Run)as(h&t' &At&En&Exec&End).
exact(Done h t' _ At En Exec End eq_refl).
}
set(en:=Ya2 s(n2w op)).
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t(n2w op)kk(proj1 M)Fetch Call W)as(z&j&Cost& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeG u t ev rec(f_equal(@Yx _)End)(YdzT entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Theorem Yi1j {F}(s t:state 64 F)ev rec l op:List.In op YDf ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall h y o,reached Yz s(Yh(YuP op))h ->Yj h=Yj s ->evaluate(Yh(YuP op),h)=(o,y) ->Yah o ->placeP y ev rec l) ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Byte.
exact(Yi1i s t ev rec l op(YfZk op) (Yh(YuP op)) (YIc op Byte)(YIb op Byte)).
Qed.
End QcKm.
Module QcKn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qlu QGR QbYz Qc8L QbZE Qc8o QT Qag QhH Qsm QcKB Qgp QeY QdM QaF Qap QbD Qah Qa6 Qzs Qyf QaV Qfp Qj7 Qs4 QcKA QcJy QdJ QQ QbF Qbu QwM Qac Qai Qdf Qaq QJ Qab Qaj QcK2 QP3 QcKm QQz Qey Qmi QY QN Qau SiteTracker QG Qkh Qaz Qbz.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")YdE Yz=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yi1k(s:S)lower bs tx msg fence first ev rec tail:=let sel:=fun b len=>exists p r,List.In(p,r)((ev,rec)::tail) /\YeY s p b len in let Pass:=fun x y=>Ymb x y bs tx msg fence first sel in forall g,reached Yz s(Yh guestFn_op_sload)g ->Yj g=Yj s ->forall x z site args body ls rt v,lreach(Yh guestFn_op_sload)g site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->qbb g ev rec x ->Pass g x ->Yhyv x z bs tx msg fence first sel.
Theorem Yi1l input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->Y5I start s ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yfz s t bs tx msg fence first ->Yi1k s lower bs tx msg fence first ev rec tail ->xinv ev rec tail l t/\Yeu s t ev rec/\ (forall p,YeP s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Head Nest Buf C Move Get.
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YhzZ input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(YhzY input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached Yz s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u R.
destruct(Ykt input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
destruct(YhzW input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site Fetch Run St Buf Fr Gap L Frames)as(((_&Obs) &_) &_).
set(sel:=fun base len=>exists p r,List.In(p,r)((ev,rec)::tail) /\YeY s p base len).
set(I:=fun x:S=>placeP x ev rec l/\ forall p,Yna ev rec p ->w2n rec<=w2n p ->cellP s ev rec p(memory s p) ->cellP x ev rec p(memory s p)).
assert(Handler:forall g y r,reached Yz s(Yh guestFn_op_sload)g ->Yj g=Yj s ->evaluate(Yh guestFn_op_sload,g)=(r,y) ->Yah r ->Yhyv g y bs tx msg fence first sel/\I y).
{ intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(Ynt s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(Yho s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg&_) &Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yh guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(intros p u At;exact(Sk p u(reached_trans _ _ _ _ _ _ Hit At))).
split.
{ refine(Yhyw sel g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)_ Q Act Flow).
intros x z site args body ls rt v Lex Call En Body.
refine(Get g Hit E x z site args body ls rt v Lex Call En Body _).
assert(Enter:reached(Yh guestFn_op_sload)g body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Y8 _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->]; [eapply called_run|eapply bound_run];exact En. }
exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit Enter)Run Body)). }
refine(proj2(Yhyq I g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)_ _ _ _ Q Act Flow)).
- intros x z Eq(B&W);split;[exact(placeP_data x z ev rec l Eq B)|].
intros p Cl Hi Cell;exact(cellP_data x z ev rec p _ Eq(W p Cl Hi Cell)).
- intros site f args Stack Here x body ls rt o z At(Banks&B&W)En Body Good.
split;[exact(YX5 _ g g ev rec site f args Mg Fr Gap Stack Here x body ls rt o z At Banks En Body Good)|].
split;[exact(Y8o _ g ev rec l Mg Fr Gap site f args Stack Here x body ls rt o z At B En Body Good)|].
intros p Cl Hi Cell;exact(YD9 _ g ev rec p _ Mg Fr Gap Cl site f args Stack Here x body ls rt o z At(W p Cl Hi Cell)En Body Good).
- intros x z Banks(B&W)Keys Words.
split;[exact(proj1(YhZ6 x z ev rec l Fr Gap(conj B(proj2 Banks))Keys Words))|].
intros p Cl Hi Cell;exact(YgRv x z ev rec p _ Fr Gap Hi(W p Cl Hi Cell)Keys Words).
- split;[exact(placeP_data s g ev rec l(f_equal(@Yx _)E)(conj St Place))|].
intros p _ _ Cell;exact(cellP_data s g ev rec p _(f_equal(@Yx _)E)Cell). }
pose proof(Yi1j s t ev rec l 84 ltac:(cbn;tauto)Fetch Ms Fr Gap(fun g y r Hit E Act Flow=>proj1(proj2(Handler g y r Hit E Act Flow)))Run)as Post.
pose proof(YcS s ev rec St)as Low.
assert(Keep:forall p,YeP s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YGF s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear&Hand&_&Above&Live).
refine(YZu Yz s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap Low Hand _ Run).
intros g y r Hit E Act Flow;exact(proj2(proj2(Handler g y r Hit E Act Flow))addr Clear Above Live). }
assert(Heap:forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,YeY s p base len ->forall addr,YD base len addr ->memory t addr=memory s addr).
{ intros p rr Member base len Seg addr Cell.
destruct C as(owns&Rt&All).
destruct(All p rr Member base len Seg)as(Own&Floor).
assert(Below:w2n addr+8<=scratchStart).
{ destruct Rt as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as End.
change(w2n top<=scratchStart)in Bound;unfold YD in Cell;lia. }
destruct(YYo s ev rec addr Fr Gap St Below)as(_&Hand&_).
refine(YZu Yz s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap Low Hand _ Run).
intros g y r Hit E Act Flow.
destruct(Handler g y r Hit E Act Flow)as(Pass& (Sy&_) &_).
refine(Y1d y ev rec addr _ Below Sy _).
destruct(Ypf s g bs tx msg fence first sel E owns Rt)as(Rg&Frame).
rewrite(Pass owns Rg base len addr Own(ex_intro _ p(ex_intro _ rr(conj Member Seg)))Floor Cell).
exact(Frame base len addr Own(ex_intro _ p(ex_intro _ rr(conj Member Seg)))Floor Cell). }
pose proof(YhYS s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp X C Move Heap Post Obs Keep)as(New&_).
exact(conj New(conj Obs Keep)).
Qed.
End QcKn.
Module QcKo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q1K Qju QbZ QbIl Qov QbIm QbUF QbFk QT QhH QBS Qb1 FirstDirectRows QaF Qap Qah Qzs Qyf QgJ QdJ QQ Qac Qai Q6S Qaq QJ Qab Qaj QcKl QcK2 QcKn QcKL QcKN Qey Qmi QY QN Qat SiteTracker QG Qae Qcr.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Import list.
Import ListNotations.
Local Opaque evaluate.
Definition Yi1m {F}(s:state 64 F)(frames:list(word 64*word 64)) :=forall hp ws item,YbY(Yj s)hp ws item ->Yau(fun base len=>exists p r,List.In(p,r)frames/\YeY s p base len)item.
Theorem Yi1n input ctxt s0 k lower sys ev rec tail bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->YaE sys ev rec ->YH ev ->Ydk sys bs pl rows n bo arr tx log builder msg fence first ev a b ->YPa start(Yj sys)bs pl rows n bo arr tx log builder msg fence first ->Yi1f(Yj sys)msg ->Ycx sys bs tx msg fence first((ev,rec)::tail) ->Yi1m sys((ev,rec)::tail) ->Yi1k sys lower bs tx msg fence first ev rec tail.
Proof.
intros D start Site U P Cut St Fr L Head Gap(owns&R0&All)Disjoint. unfold Yi1k. intros h At E x z site args bd ls rt v Lex Call En Run _ _ _. unfold Yhyv. intros X RX base len watch Own Pick High Cell.
pose proof Pick as(p&r&Member&Seg).
destruct(All p r Member base len Seg)as(Old&_).
pose proof R0 as(h0&_&_&_&Ptr&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Old)as(_&SizeB&TopB).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k sys D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Ynt sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Ykt input ctxt s0 k sys _ _ D Site At)as(block&B&Sk).
rewrite(Yvm sys h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals sys)by exact(f_equal(@globals _ _)E).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ydb _ _ _ _(proj1 Mh)Lex)as C.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Ygf,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(Yh guestFn_op_sload)h Ygf(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Y8 _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->]; [eapply called_run|eapply bound_run];exact En. }
destruct(Head kb Key)as(ws&item&Work&_&Prefix).
destruct(proj1 Prefix)as(oldhp&_&_&_&_&Ready0).
destruct(Gap oldhp ws item Ready0)as(Low&_).
pose proof(Disjoint oldhp ws item Ready0)as Sep.
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
rewrite<-E in Prefix.
pose proof(YfZT(Yj h)h ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix ltac:(lia)Space Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YUr h bs pl rows n bo arr tx log builder msg fence first ev kb a b Rh ltac:(lia)Space)as Ready.
destruct(QbIl.Yfh6 h bs pl rows n bo arr tx log builder msg fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))Kb ltac:(lia)Space Sk Order Ready x site(strlit "get_storage")args Lex Call(or_intror eq_refl))as((Mx&Rx& (_&Skx) &_) &Out).
pose proof(YgW x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
refine(Yi00(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first watch v Mx Rx' Skx Order ltac:(lia)_ _ Run).
- exists X,base,len;exact(conj(Ya0 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl X RX) (conj Own(conj High Cell))).
- refine(dispatch_world_word input ctxt s0 k lower sys _ base len watch D Site(reached_trans _ _ _ _ _ _ At Enter)U P Cut _).
intros y Inside.
pose proof(reached_trans _ _ _ _ _ _ Enter(Y8 _ _ _ _ Inside))as ToY.
assert(Ph:Yn h h0)by(unfold Yn;rewrite G;exact Ptr).
destruct(YgHa h y h0(proj1 Mh)Ph Bound ToY)as(top&Htop&Grow&Max).
pose proof(proj1(proj2 Input))as Apart.
pose proof(YfZP x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder msg fence first(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Layout.
destruct(YfZQ(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder msg fence first Ycy[Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter)Apart Layout Skx Order Inside(conj eq_refl eq_refl))as(last&Heap&_&Limit&_&Cache).
unfold Yn in Htop,Heap;rewrite Htop in Heap;injection Heap as<-.
split;[exact Cell|];split;[exact SizeB|].
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj _(conj _ _))))));try lia.
intros u m c l(-> & ->)Hit;exact(Sep base len c l Pick Hit).
Qed.
Import Qa3 Qbp QaP QbJ Qd3.
Definition Yi1o {F}(start head:state 64 F)lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 F->Prop):=forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->forall a u,Yj a=Yj x ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->forall ev rec tail,YaC x ev rec tail ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yj1 a bs pl rows n bo arr tx log builder msg fence first/\Yi1m a((ev,rec)::tail).
End QcKo.
Module QcKp.
Import QtJ Qnz QcKI QaR Qat Qau.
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
Import Qjr QbZd QfZ QbaA QbaP QZ Qan Qvo Qap QmG QaE QQ QbF QJ Qec Qab QcKV QaJ SiteTracker Qad QT QU Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst.
  Definition Yi1p {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb watch:=exists X base len prior address lo items,Y7 s bs tx msg fence first X/\X base len/\w2n msg+176<=w2n base/\YD base len watch/\ (forall q,List.In q items ->Yau X q) /\ YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Definition Yi1q {F} lower(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first target kb:=Yak s bs pl rows n bo arr tx log builder msg fence first/\ Yb0 s bs tx/\ (exists prior address lo items,YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items) /\ forall account after v,reached(Yh guestFn_set_storage)s(Yh guestFn_get_account_optional)account ->Yj account=Yj s ->Ya account(strlit "addr")target ->evaluate(Yh guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->lower<=clock after ->forall prior address lo items,YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->YbN after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Theorem Yi1r {F}(h x:state 64 F)ev cm target kb site args p ls rt v z lower bs pl rows n bo arr tx log builder msg fence first:let s:=set_locals ls(dec_clock x)in mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (Ycv bs target \/Yci s bs tx msg fence first target) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yi1q lower s bs pl rows n bo arr tx log builder msg fence first target kb ->Yi0c s msg/\ (forall watch,Yi1p s bs pl rows n bo arr tx log builder msg fence first kb watch ->Yhzl s msg watch).
Proof.
intros s Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Query Run Time(Tables&Ix&Initial&Post).
destruct(YRS h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)as(Body&Addr&Key);subst p.
assert(ModeKey:(Yci s bs tx msg fence first target/\Yb0 s bs tx) \/ (account_key_phase true s tx target/\Yfv s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qf8.Yet s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(Ygo s bs tx target Ix Mode)as(T&Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
split.
- exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,target,kb.
refine(conj Tables(conj Low(conj B(conj L(conj Addr(conj Key(conj ModeKey _))))))).
intros account after rv Reach Same Arg Read.
destruct Initial as(prior&address&lo&items&Rows).
exists prior,address,lo,items.
exact(Post account after rv Reach Same Arg Read(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Reach Run Read))prior address lo items Rows).
- intros watch(X&base&len&prior&address&lo&items&RT&Own&High&CellW&Away&Rows).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,target,kb,X,base,len.
refine(conj RT(conj Own(conj High(conj CellW _)))).
refine(conj Tables(conj Low(conj B(conj L(conj Addr(conj Key(conj ModeKey _))))))).
intros account after rv Reach Same Arg Read.
exists prior,address,lo,items;refine(conj Away _).
exact(Post account after rv Reach Same Arg Read(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Reach Run Read))prior address lo items Rows).
Qed.
End QcKp.
Module QcKq.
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
Import Qjr QbZd QfZ QbUp QbZ Q9M QFa Qh0 QT Qan Qvo QmG QaE Qf8 Qai Qaq QJ Qec QcKp QY SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst.
  Theorem Yi1s input ctxt s0 k lower s bs pl rows n bo arr tx log builder msg fence first target kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_set_storage)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (Ycv bs target \/Yci s bs tx msg fence first target) ->Yb0 s bs tx -> (exists prior address lo items,YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items) ->Yi1q lower s bs pl rows n bo arr tx log builder msg fence first target kb.
Proof.
intros D start Site U P Low B L Query Ix Initial.
pose proof Initial as(p0&a0&l0&i0&Rows).
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
refine(conj Tables(conj Ix(conj Initial _))).
clear Rows.
intros account after v At Entry Arg Run Time prior address lo items Rows.
pose proof(Yc2 s account bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Entry Rows)as Ra.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Hit.
pose proof(Yek s account bs tx Entry Ix)as Ia.
destruct Query as[Sep|Created].
- assert(Mode:Qf8.Yet account bs tx target).
{ destruct Sep as[Early|High];[|now left].
pose proof Ra as(_& (_&_&_&_&_&Ta&_) &_).
exact(transfer_low_key account bs pl rows n bo arr tx log builder msg fence first target Ta Ia Early). }
destruct(Ygo account bs tx target Ia Mode)as(T&Bl).
exact(YgIV input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log kb address builder msg fence first lo items D Hit U P Run Time Low B L target T Bl Arg Ra).
- pose proof(Yca s account bs tx msg fence first target(Ya0 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YlJ account bs tx msg fence first target Ca Ia)as(T&Bl).
exact(YgZL input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log kb address builder msg fence first lo items D Hit U P Run Time Low B L target T Bl Arg Ra).
Qed.
Definition Yi1t {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb:=Yb0 x bs tx/\ exists prior address lo items,YbN x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Theorem Yi1u input ctxt s0 k lower h site x args body ls rt bs pl rows n bo arr tx log builder msg fence first target kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args body ls rt ->body=Yh guestFn_set_storage -> (Ycv bs target \/Yci x bs tx msg fence first target) ->Yi1t x bs pl rows n bo arr tx log builder msg fence first kb ->let en:=set_locals ls(dec_clock x)in(Ycv bs target \/Yci en bs tx msg fence first target) /\ Yi1q lower en bs pl rows n bo arr tx log builder msg fence first target kb.
Proof.
intros D start Site U P Low B L Lex Here En ->Q(Ix&prior&address&lo&items&Rows)en.
assert(Query:Ycv bs target \/Yci en bs tx msg fence first target).
{ destruct Q as[A|A];[now left|right].
exact(Yca x en bs tx msg fence first target(Ya0 x en bs tx msg fence first eq_refl)A). }
split;[exact Query|].
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Here En)as Visit.
refine(Yi1s input ctxt s0 k lower en bs pl rows n bo arr tx log builder msg fence first target kb D(QY.reached_trans _ _ _ _ _ _ Site Visit)U P Low B L Query(Yek x en bs tx eq_refl Ix)_).
exists prior,address,lo,items.
exact(Yc2 x en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L eq_refl Rows).
Qed.
End QcKq.
Module QcKr.
Import Qat.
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
Import QfZ QbZ QT Qvo QmG QaE QJ Qec SiteTracker.
Import Qas QbVG QbhV QbO9 QMm QbO5 Qba Qbe Qaz Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
  Definition row_guard:=word 64 ->list table_instance ->Prop.
Definition Yi1v {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb(Gd:row_guard) :=Yb0 x bs tx/\ exists prior address lo items,Gd address items/\ YbN x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Definition Yi1w(F:Type):= ((state 64 F*word 64) *row_guard)%type.
Definition Yi1x {F}(x:state 64 F)bs tx msg fence first(origin:Yi1w F):=Ycb(fst(fst origin))x bs tx msg fence first/\ (Ycv bs(snd(fst origin)) \/Yci x bs tx msg fence first(snd(fst origin))).
Lemma Yi1y {F}(x y:state 64 F)bs tx msg fence first origin:Ycb x y bs tx msg fence first ->Yi1x x bs tx msg fence first origin ->Yi1x y bs tx msg fence first origin.
Proof.
intros Pass(Before&Key).
split;[exact(Yfr _ _ _ _ _ _ _ _ Before Pass)|].
destruct Key as[Old|New];[now left|right].
exact(Yca x y bs tx msg fence first _ Pass New).
Qed.
Section Step.
Context {F:Type}(bs pl rows:word 64)(n:word 64)(bo arr tx log:word 64) (builder:Qas.builder_region)(msg fence first kb:word 64)(origin:Yi1w F).
Local Abbreviation Input:=(fun x:state 64 F=>Yi1v x bs pl rows n bo arr tx log builder msg fence first kb(snd origin)).
Local Abbreviation Mode:=(fun x:state 64 F=>Yi1x x bs tx msg fence first origin).
Lemma Yi1z(x y:state 64 F):88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x -> ((forall a,w2n a+8<=w2n Yy ->memory y a=memory x a) \/Yeh x y(w2n kb)32 \/Yeh x y(w2n(YE bs))52) ->Input x ->Mode x ->Input y/\Mode y.
Proof.
intros Low Fit Order Gap After G D B W(Ix&prior&address&lo&items&OK&Rows)Query.
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
split.
- split;[exact(YgJ8 x y bs pl rows n bo arr tx log builder msg fence first kb Tables Ix ltac:(lia)Order G D B W)|].
exists prior,address,lo,items;split;[exact OK|].
destruct Order as(Before&_).
destruct W as[Heap|[Early|Key]].
+exact(YzW x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ltac:(lia)After(conj G(conj D(conj B Heap)))Rows).
+exact(Y5j x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items kb Low ltac:(lia)ltac:(lia)After G D B Early Rows).
+exact(YD2 x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before Gap After G D B Key Rows).
- refine(Yi1y x y bs tx msg fence first origin(YKm x y kb bs pl rows n bo arr tx log builder msg fence first Tables Low Fit Order G D B _)Query).
intros a End Away Clear;destruct W as[Heap|[Early|Key]];[exact(Heap a End)|exact(Early a Away)|exact(Key a Clear)].
Qed.
End Step.
End QcKr.
Module QcKs.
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
Import QcD Qhe Qd3 QaJ Qb9a Qcr Qat Qau QbV Qa9.
Open Scope N_scope.
  Lemma Yi20 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:YbY s bs ws item ->sourceBase<=w2n ws ->Ycm s ws bs ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yj1 s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Low Placed(hp&old&fresh&warm&H&A&Cap&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W&Group&ND&Bounds).
pose proof(Yl7 s bs ws item Low C)as Fit.
exists ws,item;split.
{ intros c len Seg;destruct(Fit c len(or_intror Seg))as(_&_&End);unfold YU;lia. }
split;[exact Placed|];split.
{ exists hp;refine(conj H(conj A(conj Cap(conj Low _)))).
exact(Yjd s s bs hp ws item C ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
exists hp,old,fresh,warm.
refine(conj H(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tx(conj W(conj(conj _(proj2 Group))(conj ND _))))))))))))))).
- intros r I;destruct(proj1 Group r I)as(R&Sep);split;[exact R|].
intros b len c k[Old|Cache]Seg;[exact(Sep b len c k Old Seg)|].
pose proof(Yf32 s bs pl rows n bo arr tx log builder fence first hp _ r c k Group I Seg).
specialize(Fit b len Cache);left;lia.
- intros b len[Old|Cache];[exact(Bounds b len Old)|].
specialize(Fit b len Cache);lia.
Qed.
  Lemma Yi21 {F}(s:state 64 F)hp bs tx msg tx' msg' item:YuW bs tx msg item ->YaB s hp item ->w2n hp<=w2n tx' ->w2n tx'+72<=w2n msg' ->YuW bs tx' msg' item.
Proof.
intros Old Ready Floor Gap b len Seg.
split;[exact(proj1(Old b len Seg))|].
pose proof(Ydw s hp item b len Ready Seg);unfold YU;lia.
Qed.
End QcKs.
Module QcKt.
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
Import QZ Qmj QCn.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import ListNotations.
  Definition Yi22 {F}(x:state 64 F)ev(msg:word 64):=forall b len,YcF x ev b len ->w2n msg+176<=w2n b.
Lemma Yi23 {F}(x s:state 64 F)ev msg Q:memory s=memory x ->Yi22 x ev msg ->YjJ s ev Q ->forall l data,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->w2n data<scratchStart ->w2n msg+176<=w2n data.
Proof.
intros E Floor(l&data&count&cap&Slot& (Ptr&_&Size) &_&_&_&_&Bound&_)l' d S D Low.
rewrite Slot in S;injection S as<-;rewrite Ptr in D;injection D as<-.
apply(Floor data(8*cap));right;exists l,cap.
unfold Yl in Slot,Ptr,Size;rewrite E in Slot,Ptr,Size.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
exact(conj Slot(conj Ptr(conj Size(conj Small(conj Low eq_refl))))).
Qed.
End QcKt.
Module QIa.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import SourceSemantics.
Import Parameters.
Import Q8h QT Qil Qap QaH QjF QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcKt QbJ Qb7 Qb0 Qey Qa2 Qmj.
Definition YtB {F}(x:state 64 F)msg:=forall ev rec tail,YaC x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->Yi22 x p msg.
Lemma Yi24 {F}(head:state 64 F)msg:Yoy(Ydf head) ->YJF head ->YtB(Ydf head)msg.
Proof.
intros(e&top&E&R&Tag)Fields ev rec tail(A&C&Ch)p r I.
rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
pose proof(YmQ _ e top _ Ch _(spill_root(Ydf head)e top Tag))as Eq.
injection Eq as ->;destruct I as[Pair|[]];injection Pair as<- <-.
destruct(Fields e top E R)as(l&_&_&Slot&Scr&_&Above).
intros b len Hit;change(YcF head e b len)in Hit.
destruct Hit as[D|(v&cap&Name&Data&_&_&Low&_)].
- exfalso;exact(YfHJ head e b len Scr D).
- rewrite Slot in Name;injection Name as<-;pose proof(Above b Data);lia.
Qed.
End QIa.
Module Qm4.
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
Import Qoa QbOw Qp2 QbSI Q8h QZ Qgp Qhh QdM Qmj Qaa Qap QfB QbJ QaG Qbu Qb7 QwM Qhb Qct Qab Qb0 QN Qa2 Qih Qs7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Definition Yi25 {F}(s:state 64 F)ev:=forall l data,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->Yl s l 16<>panSem.Word(n2w 1).
  Fixpoint packet_order {F}(s:state 64 F)(frames:list(word 64*word 64)):Prop:=match frames with| []=>True| (ev,_)::tail=>Yi25 s ev/\packet_order s tail/\ forall b len,YcF s ev b len ->forall p r,List.In(p,r)tail ->forall a n,YcF s p a n ->w2n a+n<=w2n b end.
Definition Yu7 {F}(s:state 64 F):=forall ev rec tail,YaC s ev rec tail ->packet_order s((ev,rec)::tail).
Lemma Yi26 {F}(head:state 64 F):Yoy(Ydf head) ->YJF head ->Yu7(Ydf head).
Proof.
intros(e&top&E&R&Tag)Fields ev rec tail(A&C&Ch).
rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
pose proof(YmQ _ e top _ Ch _(spill_root(Ydf head)e top Tag))as Eq.
injection Eq as ->.
destruct(Fields e top E R)as(l&_&_&Slot&_&Cap&_).
split;[|split;[exact Logic.I|intros b len Item p r[]]].
intros q d Name _;change(Yl head e 88=panSem.Word q)in Name;rewrite Slot in Name;injection Name as<-.
change(Yl head l 16<>panSem.Word(n2w 1));rewrite Cap;discriminate.
Qed.
Lemma Yi27 {F}(s:state 64 F)ev rec tail l:Yu7 s ->YaC s ev rec tail ->xinv ev rec tail l s ->YXn s ev tail/\Yl s l 16<>panSem.Word(n2w 1).
Proof.
intros Order Chain(_& ((tab&keys&nodes&ord&max&size&stride&_&_&_& (q&data&n&cap&Slot& (Data&_) &_) &_) &_) &_&L).
destruct(Order ev rec tail Chain)as(Big&_&Older).
split.
- intros h d c A B C Small Low p r b len I R;right.
exact(Older d(8*c) (or_intror(ex_intro _ h(ex_intro _ c(conj A(conj B(conj C(conj Small(conj Low eq_refl))))))))p r I b len(or_introl R)).
- rewrite L in Slot;injection Slot as<-;exact(Big l data L Data).
Qed.
Lemma Yi28 {F}(s t:state 64 F)frames:packet_order s frames -> (forall p r,List.In(p,r)frames ->Yi25 s p ->Yi25 t p) -> (forall p r,List.In(p,r)frames ->forall b len,YcF t p b len ->YcF s p b len) ->packet_order t frames.
Proof.
induction frames as[|[e c]tl IH];[intros;exact Logic.I|].
intros(Big&Old&Before)Next Back;split;[exact(Next e c(or_introl eq_refl)Big)|].
split.
- exact(IH Old(fun p r I=>Next p r(or_intror I))(fun p r I=>Back p r(or_intror I))).
- intros b len A p r I a n B;exact(Before b len(Back e c(or_introl eq_refl)b len A)p r I a n(Back p r(or_intror I)a n B)).
Qed.
Lemma Yi29 {F}(s t:state 64 F)ev parent previous:Yp3 s t ev ->YH parent ->w2n ev+280<=w2n previous ->YcG s parent previous ->Yi25 s parent ->Yi25 t parent.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)Big h d Name Data Cap.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yl t p i=Yl s p i).
{ intros p i H Bound;unfold Yl;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in Name by lia;rewrite L in Name;injection Name as<-.
rewrite High in Data,Cap by lia;exact(Big l d L Data Cap).
Qed.
Lemma Yi2A {F}(s t:state 64 F)ev rec tail root stack:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YzI s tail ->Yu7 s ->Ya9 t ev rec ->Yeu s t ev rec -> (Yi25 s ev ->Yi25 t ev) -> (forall b len,YcF t ev b len ->YcF s ev b len \/forall p r,List.In(p,r)tail ->forall a n,YcF s p a n ->w2n a+n<=w2n b) ->Yu7 t.
Proof.
intros Current N Full Old(Et&Ct&_)Obs Big Advance e top rest(E&R&Chain).
pose proof(proj2(proj2 Current))as C.
destruct(YaK _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(YqU s t ev rec _ _ C(proj1(Yra _ _ _ _ _ N))Obs)as Sp.
assert(High:Yp3 s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(YmQ t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
destruct(Old ev rec tail Current)as(Ample&Prior&Before).
assert(Back:forall p r,List.In(p,r)tail ->forall b len,YcF t p b len ->YcF s p b len).
{ intros p r I;destruct(Ymh _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y54 s t ev p r High Fr Above(Full p r I)). }
split;[exact(Big Ample)|];split.
- refine(Yi28 s t tail Prior _ Back).
intros p r I;destruct(Ymh _ _ _ _ _ N p r I)as(Above&Fr).
exact(Yi29 s t ev p r High Fr Above(Full p r I)).
- intros b len Item p r I a n W.
specialize(Back p r I a n W).
destruct(Advance b len Item)as[A|Fresh];[exact(Before b len A p r I a n Back)|exact(Fresh p r I a n Back)].
Qed.
Lemma YEJ {F}(s t:state 64 F):Yj t=Yj s ->Yu7 s ->Yu7 t.
Proof.
intros Eq Old ev rec tail(E&R&Ch).
rewrite(f_equal(@globals 64 _)Eq:globals t=globals s)in E,R.
pose proof(Yhj t s ev rec _(eq_sym(f_equal(@memory 64 _)Eq))Ch)as Chain.
refine(Yi28 s t _(Old ev rec tail(conj E(conj R Chain)))_ _).
- intros p r I Big;change(Yi25(Yj t)p);rewrite Eq;exact Big.
- intros p r I b n A;change(YcF(Yj s)p b n);rewrite<-Eq;exact A.
Qed.
Lemma Yi2B {F}(s t:state 64 F)ev rec:YF s ev ->YF t ev ->YH ev ->YcG s ev rec -> (forall x,YeP s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->Yi25 s ev ->Yi25 t ev.
Proof.
intros A B Fr Full Keep Big.
assert(Unique:forall e,YF t e ->e=ev)by(intros e E;unfold YF in B,E;rewrite B in E;now injection E).
refine(YfzY s t ev rec A Unique _ Fr Full Keep ev B).
intros e E;unfold YF in A,E;rewrite A in E;injection E as<-;exact Big.
Qed.
End Qm4.
