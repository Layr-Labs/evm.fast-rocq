From Candidate Require Import ProofBatch0000 ProofBatch0012 ProofBatch0010 ProofBatch0002 ProofBatch0021 ProofBatch0003 ProofBatch0044 ProofBatch0005 ProofBatch0067 ProofBatch0009 ProofBatch0006 ProofBatch0020 ProofBatch0028 ProofBatch0023 ProofBatch0011 ProofBatch0040 ProofBatch0060 ProofBatch0069 ProofBatch0071 ProofBatch0047 ProofBatch0055 ProofBatch0057 ProofBatch0056 ProofBatch0037 ProofBatch0059 ProofBatch0068 ProofBatch0038 ProofBatch0007 ProofBatch0039 ProofBatch0058 ProofBatch0026 ProofBatch0032 ProofBatch0004 ProofBatch0008 ProofBatch0001 ProofBatch0054 ProofBatch0051 ProofBatch0025 ProofBatch0072 ProofBatch0029 ProofBatch0014 ProofBatch0013 ProofBatch0046 ProofBatch0036 ProofBatch0035 ProofBatch0024 ProofBatch0018 ProofBatch0119 ProofBatch0079 ProofBatch0073 ProofBatch0031 ProofBatch0075 ProofBatch0049 ProofBatch0063 ProofBatch0019 ProofBatch0076 ProofBatch0081 ProofBatch0064 ProofBatch0082 ProofBatch0052 ProofBatch0041 ProofBatch0095 ProofBatch0065 ProofBatch0015 ProofBatch0017 ProofBatch0091 ProofBatch0043 ProofBatch0042 ProofBatch0022 ProofBatch0084 ProofBatch0083 ProofBatch0085 ProofBatch0078 ProofBatch0089 ProofBatch0090 ProofBatch0066 ProofBatch0077 ProofBatch0086 ProofBatch0045 ProofBatch0096 ProofBatch0100 ProofBatch0111 ProofBatch0080 ProofBatch0061 ProofBatch0034 ProofBatch0062 ProofBatch0092 ProofBatch0053 ProofBatch0087 ProofBatch0097 ProofBatch0074 ProofBatch0093 ProofBatch0070 ProofBatch0094 ProofBatch0114 ProofBatch0098 ProofBatch0101 ProofBatch0102 ProofBatch0099.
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
From Stdlib.Sorting Require Permutation.
Module QcJ4.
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
Import QN QT QU Qaa Qbb QfR QaZ QZ Qae Qad QaP Qat QZ0.
Import alignment.
Import Qau QcN Qfk Qa8.
Import QjC Qgl Qor.
Import Qj1.
Import QN QT QU QZ Qaa Qad QQ Qae Qab Qgb Qi7 QJ QaP Qat QwA Q0V QGI Q0c QsK QZ0.
Import SourceSemantics.
Import extra.
Import Qj1 QGI Qi7 Q0V QwA.
Import Qgl.
Import Qh5 Qa6 Qao Qgn QdL Qrl Q6M Q8y QXJ Qg7 QaBb QaT.
Import Qeg QmM Qhl Qgv Qj7 Qh7.
Import Base.
Import Qmk QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QaEJ QaEK QbL Quj.
Import QaM QaH Qfv Qo3 QsC Qsx Qfy.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QCh QdB Qau QBR Qel QAN QkK QQ.
Import QcIz QcIv Qw6.
Import QsK QwA QGI Quj QcJ1 Qsx Qj1 QZ0 Qat.
Import QcJ2 QcJ3.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzW).
Hypothesis Rd:Ypz X s1 hp acc rows R out Q.
Hypothesis Wc:Yz7 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Local Abbreviation arrays:=(sortable s1 R out records zones).
Local Abbreviation clear_of:=(away s1 R out records zones).
  Definition spared(a:word 64):=w2n a+8<=w2n hp/\forall b n,arrays b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a.
Definition encoding(s:state 64 F):=mapped s/\be s=be s1/\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals s)k=FLOOKUP(globals s1)k) /\ (exists h,Yn s h/\w2n hp<=w2n h<=w2n Yy) /\forall a,spared a ->memory s a=memory s1 a.
Lemma YhtY s:encoding s ->memaddrs s=memaddrs s1.
Proof. intros(M&_);rewrite(proj2 M),(proj2 M1);reflexivity. Qed.
Lemma YhtZ(s t:state 64 F):code t=code s ->Yj t=Yj s ->encoding s ->encoding t.
Proof.
intros C E(M&B&G& (h&H&Hh) &K);pose proof(f_equal(@memaddrs _ _)E)as Dm;pose proof(f_equal(@globals _ _)E)as Gl;pose proof(f_equal(@memory _ _)E)as Me;pose proof(f_equal(@be _ _)E)as Bm.
change(memaddrs t=memaddrs s)in Dm;change(globals t=globals s)in Gl;change(memory t=memory s)in Me;change(be t=be s)in Bm.
split;[split;[rewrite C;exact(proj1 M)|rewrite Dm;exact(proj2 M)]|split;[rewrite Bm;exact B|split;[rewrite Gl;exact G|split;[exists h;split;[unfold Yn;rewrite Gl;exact H|exact Hh]|rewrite Me;exact K]]]].
Qed.
Lemma Yhta:encoding s1.
Proof.
pose proof(proj2(proj1 Rd))as(_&_&_&_&_&H&_&L).
split;[exact M1|split;[reflexivity|split;[reflexivity|split;[exists hp;split;[exact H|lia]|reflexivity]]]].
Qed.
Lemma Yhtb c k a:clear_of c k ->w2n c+k<=w2n hp ->YC c k a ->spared a.
Proof. intros A B C;split;[unfold YC in C;lia|intros b n S;specialize(A b n S);unfold YC,YU in*;lia]. Qed.
Lemma kept_region s c k a:encoding s ->clear_of c k ->w2n c+k<=w2n hp ->YC c k a ->memory s a=memory s1 a.
Proof. intros(_&_&_&_&K)A B C;exact(K a(Yhtb c k a A B C)). Qed.
Lemma Yhtc s c k off:encoding s ->clear_of c k ->w2n c+k<=w2n hp ->off+8<=k ->Yl s c off=Yl s1 c off.
Proof.
intros E A B O;refine(kept_region s c k _ E A B _);pose proof(w2n_lt hp).
unfold YC;rewrite Yo by lia;lia.
Qed.
Lemma Yhtd s r c0:encoding s ->YaS s1 hp r ->(forall c k,YV r c k ->clear_of c k) ->YhN s1(Yq r)(n2w(Yau r)*n2w 8)%w c0 ->YaS s hp r/\YpS s(Yq r)c0.
Proof.
intros E Row A Own;pose proof E as(_&B&_).
assert(Same:forall c k a,YV r c k ->YC c k a ->memory s a=memory s1 a)by(intros c k a Seg C;exact(kept_region s c k a E(A c k Seg)(Yjm s1 hp r c k Row Seg)C)).
pose proof(YeU s1 s hp r Row(YhtY s E)B Same)as Rs.
split;[exact Rs|].
exact(Y8h s hp r _ c0 eq_refl Rs(YYJ s1 s hp r _ c0 Row(YhtY s E)Same Own)).
Qed.
  Lemma Yhte s:encoding s ->exists h,Yn s h/\YcW s h acc parts records zones.
Proof.
intros E;pose proof E as(M&B&G& (h&H&Hh) &K);exists h;split;[exact H|].
pose proof Wc as(Cat&_).
refine(Yp8 s1 s hp h acc parts parts records zones Cat M1(YhtY s E)B H(proj1 Hh)(or_introl eq_refl)(G(strlit "bal_accounts")ltac:(discriminate))_).
intros b n P a C;refine(kept_region s b n a E _ _ C).
- exact(Yhsz X Y s1 hp acc rows R out Q parts records zones Rd Wc b n P).
- exact(proj2(proj2(Yn1 s1 hp acc parts records zones Cat b n P))).
Qed.
Lemma Yhtf s:encoding s ->YpS s acc(YF2 rows).
Proof.
intros E;pose proof E as(M&B&_).
pose proof(proj1(proj2 Rd))as(_&Base&AS);pose proof AS as AS0.
destruct(YKC _ _ _ _ _ AS0)as(ks&ns&ord&half&At).
pose proof Wc as(Cat&_);pose proof Cat as(_&_&_&_&Ix&_).
assert(Same:forall c k a,Ytg acc ks ns ord(2*half)24 c k ->YC c k a ->memory s a=memory s1 a).
{ intros c k a Seg C;refine(kept_region s c k a E _ _ C).
- refine(Yhsz X Y s1 hp acc rows R out Q parts records zones Rd Wc c k(or_introl _)).
exact(Yhst s1 hp acc parts _ _ _ ks ns ord half c k Ix At Seg).
- exact(proj1(proj2(proj2(YeLj s1 hp acc _ _ ks ns ord half Base At c k Seg)))). }
assert(Sep:Ywl(Yvn rows R(YyX X Q))acc 24 ks ns ord(2*half)).
{ destruct At as[(_&_&_&_&_&_&_&_&Sep)|(p&x&Sep&_)];exact Sep. }
pose proof(Y9v s1 s hp hp acc _ _ _ _ ks ns ord half At ltac:(lia)(YhtY s E)B Same Sep(fun v H=>H))as At'.
exact(YeLh s hp acc rows R(YyX X Q)(Y48 s hp acc _ _ ks ns ord half At')).
Qed.
Local Abbreviation Yp9:=(Yh guestFn_htab_get).
Lemma Yhtg s t key f v:encoding s ->Ya s(strlit "t")acc ->Ya s(strlit "key")key ->evaluate(Yp9,s)=(Some(panSem.Return(panSem.RStruct[ValWord f;ValWord v])),t) ->Yj t=Yj s/\((f=n2w 0/\v=n2w 0) \/(f=n2w 1/\(exists r,rows v r) /\(exists q,Q v q) /\records v)).
Proof.
intros E T K Run;pose proof E as(M&_).
split;[exact(Ywu s t _(proj1 M)Run)|].
destruct(YLR s t _ Run)as[Miss|(st&val&_&_&Hit)].
{ left;injection Miss as -> ->;split;reflexivity. }
assert(Fv:f=n2w 1)by(injection Hit as ->_;reflexivity);subst f.
right;split;[reflexivity|].
pose proof(YNR s t acc key v _(proj1 M)T K(Yhtf s E)Run)as Own.
split;[exact Own|split].
- destruct Own as(r&Hr);exact(read_total _ _ _ _ _(proj2(proj2 Rd))v r Hr).
- destruct(Yhte s E)as(h&_& (_&_&_&_&Index&_)).
assert(Outer:YpS s acc(Ye3P s parts(fun _ ad=>records ad))).
{ destruct Index as[(ks&ns&ord&half&_&_&Empty&_)|(Owned&Rows)];[left;exact Empty|exact(Ybn5 s acc h 20 24 _ _ Owned Rows)]. }
exact(YNR s t acc key v _(proj1 M)T K Outer Run s(fun b len a _ _=>eq_refl)).
Qed.
Lemma YdzV s t p r key f v:encoding s ->rows p r ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->evaluate(Yp9,s)=(Some(panSem.Return(panSem.RStruct[ValWord f;ValWord v])),t) ->Yj t=Yj s/\((f=n2w 0/\v=n2w 0) \/(f=n2w 1/\R v 24)).
Proof.
intros E Hr T K Run;pose proof E as(M&_).
split;[exact(Ywu s t _(proj1 M)Run)|].
destruct(YLR s t _ Run)as[Miss|(st&val&_&_&Hit)].
{ left;injection Miss as -> ->;split;reflexivity. }
assert(Fv:f=n2w 1)by(injection Hit as ->_;reflexivity);subst f.
right;split;[reflexivity|].
destruct(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_&_& (B32&Row&_&Own) &_).
rewrite<-B32 in Own.
destruct(Yhtd s r _ E Row(fun c k=>Yht2 X Y s1 hp acc rows R out Q parts records zones Rd Wc p r c k Hr)Own)as(_&Outer).
exact(YNR s t(Yq r)key v _(proj1 M)T K Outer Run).
Qed.
End Encoding.
End QcJ4.
Module QcJ5.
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
Import QN QT QU Qa1 QaA Qbb QfR QaP QZ0.
Import alignment.
Import Qau Qa8.
Import QN QT QU QQ Qab Qa1 Qax Qgb Qi7 QJ QaP QZ0 Q3M.
Import SourceSemantics.
Import extra.
Import Qi7.
Import Qh5 QaB Qa6 Qao Qgn QdL Qrl Q6M Q8y QXJ Qg7 QaBb QaT.
Import Qeg QmM Qhl Qgv Qj7 Qh7.
Import Base.
Import Qmk QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbL.
Import QaM QaH Qfv Qo3 QsC Qfy.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Import QcIv Qey QaB Qw6 Qbb Qrl.
  Fixpoint tame_dst(p:prog 64):bool:=match p with|Skip|StoreByte _ _|panLang.Return _|Call None _ _|Call(Some(None,None))_ _=>true|Assign Local k _=>negb(bool_decide(k=strlit "dst")) |Seq a b|If _ a b=>(tame_dst a&&tame_dst b)%bool|Dec k _ _ b|DecCall k _ _ _ b=>(negb(bool_decide(k=strlit "dst"))&&tame_dst b)%bool|_=>false end.
Definition Yhth(known:mlstring->bool)f(args:list(exp 64)):bool:=match args with Var Local d::_=>(bool_decide(d=strlit "dst")&&known f)%bool|_=>false end.
  Fixpoint stores_dst(known:mlstring->bool)(p:prog 64):bool*bool:=match p with|StoreByte(Var Local k)_=>(bool_decide(k=strlit "dst"),true) |Seq a b=>let x:=stores_dst known a in let y:=stores_dst known b in((fst x||fst y)%bool,(snd x&&(fst x||snd y))%bool) |If _ a b=>let x:=stores_dst known a in let y:=stores_dst known b in((fst x&&fst y)%bool,(snd x&&snd y)%bool) |Dec _ _ _ b=>stores_dst known b|DecCall _ _ f args b=>if Yhth known f args then(true,true)else stores_dst known b|Call None f args=>(false,Yhth known f args) |Skip|StoreByte _ _|Assign _ _ _|Call(Some(None,None))_ _=>(false,true) |_=>(false,false)end.
Definition in_domain(w:word 64):=ordinaryDomain(byte_align w).
Local Opaque ordinaryDomain.
Definition Yhti {F}(known:mlstring->bool):=forall f,known f=true ->exists rest body rt,FLOOKUP Yi f=Some((strlit "dst",One)::rest,(body,rt)) /\~List.In(strlit "dst")(List.map fst rest) /\ forall(s t:state 64 F)w v,mapped s ->Ya s(strlit "dst")w ->evaluate(body,s)=(Some(panSem.Return v),t) ->in_domain w.
Lemma Yhtj {A}(k:mlstring)(v:A)(rest:list(mlstring*A)):~List.In k(List.map fst rest) ->FLOOKUP(FEMPTY|++((k,v)::rest))k=Some v.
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
Lemma known_call {F}known(s:state 64 F)f args vs b ls rt w:@Yhti F known ->Yhth known f args=true ->mapped s ->Ya s(strlit "dst")w ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->forall z v,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->in_domain w.
Proof.
intros K B M D Args Look z v Run;destruct args as[|a more];[discriminate B|].
destruct a;try discriminate B;lazymatch type of B with Yhth _ _(Var ?sc _::_)=_=>destruct sc;try discriminate B end.
lazymatch type of B with Yhth _ _(Var _ ?d::_)=_=>rename d into d0 end.
cbn[Yhth]in B;apply Bool.andb_true_iff in B as(Dd&Kf);apply bool_decide_spec in Dd;subst d0.
destruct(K f Kf)as(rest&body&r2&Fn&Away&Sem).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in D;rewrite D in Args;destruct(extra.OPT_MMAP(eval s)more)as[vals|]in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
apply(Sem(set_locals(FEMPTY|++ ((strlit "dst",ValWord w)::list.ZIP(list.MAP fst rest,vals)))(dec_clock s))z w v M);[|exact Run].
unfold Ya;cbn[set_locals locals];apply Yhtj;intros X;exact(Away(zip_names _ _ _ X)).
Qed.
Lemma Yhtk {F}known:@Yhti F known ->forall p,tame_dst p=true ->forall(s t:state 64 F)r w,evaluate(p,s)=(r,t) ->mapped s ->Ya s(strlit "dst")w -> (r=None ->Ya t(strlit "dst")w/\(fst(stores_dst known p)=true ->in_domain w)) /\(forall v,r=Some(panSem.Return v) ->snd(stores_dst known p)=true ->in_domain w).
Proof.
intros K;induction p;try rename s into shp;intros Tame s t r w Run M D;try discriminate Tame.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<- <-;split;[intros _;split;[exact D|discriminate]|discriminate].
- rename m into k;cbn[tame_dst]in Tame;apply Bool.andb_true_iff in Tame as(Nk&Tame);apply Bool.negb_true_iff,not_true_iff_false in Nk.
assert(Ne:k<>strlit "dst")by(intros E;apply Nk;apply bool_decide_spec;exact E);cbn[stores_dst].
split.
+intros ->;destruct(YdW _ _ _ _ _ _ Run)as(v&u&_&Sub& ->).
destruct(IHp Tame _ _ _ w Sub M ltac:(unfold Ya;rewrite YmT by congruence;exact D))as(N&_).
destruct(N eq_refl)as(Du&Hit);split;[apply Ycy;[congruence|exact Du]|exact Hit].
+intros v0 ->;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&_&Sub& ->).
exact(proj2(IHp Tame _ _ _ w Sub M ltac:(unfold Ya;rewrite YmT by congruence;exact D))v0 eq_refl).
-   destruct v;[|discriminate Tame];cbn[tame_dst]in Tame;apply Bool.negb_true_iff,not_true_iff_false in Tame.
assert(Ne:m<>strlit "dst")by(intros E;apply Tame;apply bool_decide_spec;exact E).
split;[intros ->|intros v0 ->].
+destruct(YER _ _ _ _ Run)as(v&_& ->);split;[unfold Ya;rewrite YmT by congruence;exact D|discriminate].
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
*intros v0 ->;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&u&_&_&_&Bad&_);discriminate Bad.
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
+intros ->;destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&Args&Look&Call1&Sub& ->).
destruct(IHp Tame _ _ _ w Sub(YI _ _ _ _ Call1 M)ltac:(unfold Ya;rewrite YmT by congruence;exact D))as(N&_).
destruct(N eq_refl)as(Du&Hit);split;[apply Ycy;[congruence|exact Du]|].
destruct(Yhth _ _ _)eqn:Dc;[intros _;exact(known_call known s _ _ vs b ls rt w K Dc M D Args Look z _ Call1)|exact Hit].
+intros v0 ->;destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&Args&Look&Call1&Sub& ->).
destruct(Yhth _ _ _)eqn:Dc;[intros _;exact(known_call known s _ _ vs b ls rt w K Dc M D Args Look z _ Call1)|].
exact(proj2(IHp Tame _ _ _ w Sub(YI _ _ _ _ Call1 M)ltac:(unfold Ya;rewrite YmT by congruence;exact D))v0 eq_refl).
-   rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;split;[intros ->;destruct(eval s e)in Run;[destruct(_<=? _)in Run|];discriminate Run|cbn[stores_dst snd];discriminate].
Qed.
End QcJ5.
Module QcJ6.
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
Import QN QT QU QaD Qbb QfR Qae Qad QaP QZ0.
Import alignment.
Import Qau Qa8.
Import QN QT QU Qad QQ Qae Qab Qax QaD Qgb Qi7 QJ QaP QZ0.
Import SourceSemantics.
Import extra.
Import QaD.
Import Qh5 Qa6 Qao Qgn QdL QcJ5 QcJ3 Qaj Qak QhJ QJ Qi7 Qrl Qbb Qec Qa7w QaSL Q22 Qa7t Qb1A QfL QsG Q7T QfA Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi ordinaryDomain.
  Definition Yhtl(f:mlstring):=bool_decide(f=strlit "rlp_write_header").
Definition Yhtm(f:mlstring):=bool_decide(f=strlit "rlp_encode_bytes").
Definition nothing_known(f:mlstring):=false.
Lemma Yhtn {F}:@Yhti F nothing_known.
Proof. intros f Bad;discriminate Bad. Qed.
Lemma Yhto {F}g rest body rt known:FLOOKUP Yi g=Some((strlit "dst",One)::rest,(body,rt)) ->~List.In(strlit "dst")(List.map fst rest) -> @Yhti F known ->tame_dst body=true ->snd(stores_dst known body)=true ->@Yhti F(fun f=>bool_decide(f=g)).
Proof.
intros Fn Away K Tame Hit f E;apply bool_decide_spec in E;subst f.
exists rest,body,rt;split;[exact Fn|split;[exact Away|]].
intros s t w v M D Run;exact(proj2(Yhtk known K body Tame s t _ w Run M D)v eq_refl Hit).
Qed.
Lemma YaZV {F}:@Yhti F Yhtl.
Proof.
refine(Yhto(strlit "rlp_write_header")[(strlit "base",One);(strlit "n",One)](Yh guestFn_rlp_write_header)One nothing_known _ _ Yhtn _ _).
2:{ intros[H|[H|H]];[discriminate H|discriminate H|exact H]. }
all:vm_compute;reflexivity.
Qed.
Lemma Yhtp {F}:@Yhti F Yhtm.
Proof.
refine(Yhto(strlit "rlp_encode_bytes")[(strlit "src",One);(strlit "n",One)](Yh guestFn_rlp_encode_bytes)One Yhtl _ _ YaZV _ _).
2:{ intros[H|[H|H]];[discriminate H|discriminate H|exact H]. }
all:vm_compute;reflexivity.
Qed.
Lemma Yhtq {F}known body(s t:state 64 F)w v:@Yhti F known ->tame_dst body=true ->snd(stores_dst known body)=true ->mapped s ->Ya s(strlit "dst")w ->evaluate(body,s)=(Some(panSem.Return v),t) ->w2n w<heapEnd.
Proof.
intros K Tame Hit M D Run;pose proof(proj2(Yhtk known K body Tame s t _ w Run M D)v eq_refl Hit)as Dom.
exact(proj2(Ya24 w Dom)).
Qed.
Definition Yhtr {F}(s t:state 64 F)(d:word 64)(v:panSem.v 64):=exists w,v=ValWord w/\1<=w2n w/\w2n d+w2n w<=heapEnd+31/\w2n d<heapEnd/\globals t=globals s/\ forall a,w2n a+8<=w2n d ->memory t a=memory s a.
Definition near(d:word 64):=w2n d<=heapEnd+4096.
Lemma Yhts:heapEnd=33806089704.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhtt {F}(s t:state 64 F)d ret:near d ->w2n d<heapEnd ->YbEA s t d ret ->Yhtr s t d ret.
Proof.
intros Nr In(n& (N1&N9) & -> &G&K);exists(n2w n);rewrite Yhts in*.
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
split;[reflexivity|split;[lia|split;[lia|split;[exact In|split;[exact G|intros a A;apply K;left;exact A]]]]].
Qed.
Theorem Yhtu {F}(s t:state 64 F)d w ret:mapped s ->Ya s(strlit "dst")d ->Ya s(strlit "w")w ->near d ->evaluate(Yh guestFn_rlp_encode_word,s)=(Some(panSem.Return ret),t) ->Yhtr s t d ret.
Proof.
intros M D W Nr Run;apply(Yhtt s t d ret Nr).
- refine(Yhtq nothing_known(Yh guestFn_rlp_encode_word)s t d ret Yhtn _ _ M D Run);vm_compute;reflexivity.
- refine(YbEI s t d w ret(proj1 M)D W _ Run);unfold near in Nr;rewrite Yhts in Nr;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem Yhtv {F}(s t:state 64 F)d n ret:mapped s ->Ya s(strlit "dst")d ->Ya s(strlit "payload_len")n ->near d ->evaluate(Yh guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->Yhtr s t d ret.
Proof.
intros M D W Nr Run;apply(Yhtt s t d ret Nr).
- refine(Yhtq Yhtl(Yh guestFn_rlp_encode_list_header)s t d ret YaZV _ _ M D Run);vm_compute;reflexivity.
- refine(YeeL s t d n ret(proj1 M)D W _ Run);unfold near in Nr;rewrite Yhts in Nr;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem Yhtw {F}(s t:state 64 F)d n ret:mapped s ->Ya s(strlit "dst")d ->Ya s(strlit "n")n ->near d ->evaluate(Yh guestFn_rlp_encode_bytes,s)=(Some(panSem.Return ret),t) ->Yhtr s t d ret.
Proof.
intros M D W Nr Run.
assert(In:w2n d<heapEnd)by(refine(Yhtq Yhtl(Yh guestFn_rlp_encode_bytes)s t d ret YaZV _ _ M D Run);vm_compute;reflexivity).
destruct(YbHl s t d n ret M D W ltac:(unfold near in Nr;rewrite Yhts in Nr;change(dimword 64)with 18446744073709551616;lia)Run)as(k&K1&End& -> &G&K);unfold YbHi in End;exists(n2w k);rewrite Yhts in*.
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
split;[reflexivity|split;[lia|split;[lia|split;[exact In|split;[exact G|intros a A;apply K;left;exact A]]]]].
Qed.
  Theorem Yhtx {F}(s t:state 64 F)d n ret:mapped s ->Ya s(strlit "dst")d ->Ya s(strlit "n")n ->near d ->evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->w2n d+w2n n<=N.max(w2n d)(heapEnd+31) /\globals t=globals s/\forall a,w2n a+8<=w2n d ->memory t a=memory s a.
Proof.
intros M D W Nr Run;unfold near in Nr.
pose proof(YbHQ s t d n ret M D W ltac:(unfold YX9;rewrite Yhts in*;change(dimword 64)with 18446744073709551616;lia)Run)as End;unfold YX9 in End.
split;[exact End|split;[exact(YOF s t _(proj1 M)Run)|]].
pose proof(YX7 s t d(w2n n)ret D ltac:(rewrite n2w_w2n;exact W)ltac:(rewrite Yhts in*;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Yhts in*;change(dimword 64)with 18446744073709551616;lia)Run)as K.
intros a A;apply K;left;exact A.
Qed.
Lemma Yhty {F}(s t:state 64 F)n ret:mapped s ->Ya s(strlit "payload_len")n ->evaluate(Yh guestFn_rlp_list_header_len,s)=(Some(panSem.Return ret),t) ->exists w,ret=ValWord w/\w2n w<=9.
Proof.
intros M W Run;pose proof(YbHU s t n ret(proj1 M)W Run)as ->;exists(n2w(YkD n));split;[reflexivity|].
assert(B:YkD n<=9)by(unfold YkD;destruct(word_cmp _ _ _);[lia|pose proof(YbHZ 8 n);lia]).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);exact B.
Qed.
  Theorem Yhtz {F}(s t:state 64 F)d x h ret:mapped s ->Ya s(strlit "dst")d ->FLOOKUP(locals s)(strlit "v")=Some x ->near d ->Yn s h ->w2n h<=w2n Yy ->evaluate(Yh guestFn_rlp_put_u256,s)=(Some(panSem.Return ret),t) ->exists w,ret=ValWord w/\1<=w2n w/\w2n d+w2n w<=heapEnd+31/\w2n d<heapEnd/\globals t=globals s/\ forall a,w2n a+8<=w2n d ->w2n a+8<=w2n h ->memory t a=memory s a.
Proof.
intros M D V Nr H Lim Run.
assert(In:w2n d<heapEnd)by(refine(Yhtq Yhtm(Yh guestFn_rlp_put_u256)s t d ret Yhtp _ _ M D Run);vm_compute;reflexivity).
assert(Hl:w2n Yy=2952790016)by(vm_compute;reflexivity).
change(Yh guestFn_rlp_put_u256)with(DecCall(strlit "mark")One(strlit "heap_mark")[](DecCall(strlit "tmp")One(strlit "alloc")[Const(n2w 32)] (DecCall(strlit "n")One(strlit "u256_to_be_min")[Var Local(strlit "v");Var Local(strlit "tmp")] (DecCall(strlit "w")One(strlit "rlp_encode_bytes")[Var Local(strlit "dst");Var Local(strlit "tmp");Var Local(strlit "n")] (Seq(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])(panLang.Return(Var Local(strlit "w"))))))):prog 64)in Run.
destruct(Yce6 s t _ h ret M H Run)as(b&fin&Mb&Lb&MG&Run1&Mt&Gt);clear Run.
pose proof(f_equal fst MG)as Me;pose proof(f_equal snd MG)as Gl;cbn[fst snd Yx]in Me,Gl.
assert(Db:FLOOKUP(locals b)(strlit "dst")=Some(ValWord d) /\FLOOKUP(locals b)(strlit "v")=Some x/\FLOOKUP(locals b)(strlit "mark")=Some(ValWord h)).
{ rewrite Lb,!FLOOKUP_UPDATE;repeat(let E:=fresh in destruct(decide _)as[E|E];[try discriminate E|try(exfalso;apply E;reflexivity)];clear E);auto. }
destruct Db as(Db&Vb&Kb).
destruct(Ybc _ _ _ _ _ _ _ _ Run1)as(vs1&bd&ls&rt&aux&z&u1&Args&Look&Al&Run2&Ef);clear Run1.
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
assert(Ln:FLOOKUP ls(strlit "n")=Some(ValWord(n2w 32))).
{ unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _;reflexivity|discriminate Look]. }
destruct(YdX(set_locals ls(dec_clock b))z(n2w 32)aux(proj1 Mb)Ln Al)as(h' &H' &Grow&Hi& -> &Mz&Gz).
change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord h'))in H';rewrite Gl in H';unfold Yn in H;rewrite H in H';injection H' as<-.
change(memory z=memory b)in Mz;change(globals z=globals b|+(strlit "heap_ptr",ValWord(Yab h(n2w 32))))in Gz.
specialize(Grow Lim);change(w2n(n2w 32:word 64))with 32 in Grow.
pose proof(YI _ _ _ _ Al Mb)as Mz'.
set(sa:=set_var(strlit "tmp")(ValWord h)(set_locals(locals b)z))in*.
assert(Msa:mapped sa)by exact Mz'.
assert(Ta:FLOOKUP(locals sa)(strlit "tmp")=Some(ValWord h) /\FLOOKUP(locals sa)(strlit "dst")=Some(ValWord d) /\FLOOKUP(locals sa)(strlit "v")=Some x/\FLOOKUP(locals sa)(strlit "mark")=Some(ValWord h)).
{ unfold sa;looks;exact(conj eq_refl(conj Db(conj Vb Kb))). }
destruct Ta as(Ta&Da&Va&Ka).
assert(Ma:memory sa=memory s)by exact(eq_trans Mz Me).
assert(Ga:globals sa=globals s|+(strlit "heap_ptr",ValWord(Yab h(n2w 32))))by(rewrite<-Gl;exact Gz).
clearbody sa.
destruct(Ybc _ _ _ _ _ _ _ _ Run2)as(vs2&bd2&ls2&rt2&nn&z2&u2&Args2&Look2&Sc&Run3&Ef2);clear Run2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Va,Ta in Args2;injection Args2 as<-.
assert(Fs:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Msa)Fs Look2)as ->.
assert(Lo:FLOOKUP ls2(strlit "out")=Some(ValWord h)).
{ unfold lookup_code in Look2;rewrite(proj1 Msa),Fs in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- _;reflexivity|discriminate Look2]. }
destruct(YbEf(set_locals ls2(dec_clock sa))z2 h nn(proj1 Msa)Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Sc)as(len& -> &Len&Gs&Ks).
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
destruct(Ybc _ _ _ _ _ _ _ _ Run3)as(vs3&bd3&ls3&rt3&rr&z3&u3&Args3&Look3&By&Run4&Ef3);clear Run3.
cbn[extra.OPT_MMAP eval]in Args3;rewrite Dd,Tb,Nb in Args3;injection Args3 as<-.
assert(Fb:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Msb)Fb Look3)as ->.
assert(L3:FLOOKUP ls3(strlit "dst")=Some(ValWord d) /\FLOOKUP ls3(strlit "n")=Some(ValWord len)).
{ unfold lookup_code in Look3;rewrite(proj1 Msb),Fb in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- _;split;reflexivity|discriminate Look3]. }
destruct(Yhtw(set_locals ls3(dec_clock sb))z3 d len rr Msb(proj1 L3)(proj2 L3)Nr By)as(w& -> &W1&End&_&G3&K3).
change(globals z3=globals sb)in G3.
pose proof(YI _ _ _ _ By Msb)as Mz3.
set(sc:=set_var(strlit "w")(ValWord w)(set_locals(locals sb)z3))in*.
assert(Kc:FLOOKUP(locals sc)(strlit "mark")=Some(ValWord h) /\FLOOKUP(locals sc)(strlit "w")=Some(ValWord w))by(unfold sc;looks;exact(conj Kb2 eq_refl)).
lazymatch type of Run4 with evaluate(Seq ?a ?b,_)=_=>destruct(YaE a b _ _ _ eq_refl Run4)as(y3&Rel&Last)end;clear Run4.
destruct(call_none _ _ _ _ Rel)as(bd4&ls4&rt4&rv4&z4& (vs4&Args4&Look4&_) &Body4& ->).
cbn[extra.OPT_MMAP eval]in Args4;rewrite(proj1 Kc)in Args4;injection Args4 as<-.
assert(Fr:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mz3)Fr Look4)as ->.
assert(Lm:FLOOKUP ls4(strlit "m")=Some(ValWord h)).
{ unfold lookup_code in Look4;change(code sc)with(code z3)in Look4;rewrite(proj1 Mz3),Fr in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- _;reflexivity|discriminate Look4]. }
destruct(YhtV(set_locals ls4(dec_clock sc))z4 h _ Lm Body4)as(Mr&Gr).
change(memory z4=memory z3)in Mr;change(globals z4=globals z3|+(strlit "heap_ptr",ValWord h))in Gr.
pose proof(Quj.YeLg _ _ _ _ Last)as Er;cbn[eval]in Er.
change(FLOOKUP(locals sc)(strlit "w")=Some ret)in Er;rewrite(proj2 Kc)in Er;injection Er as<-.
pose proof(Yke _ _ _ _ Last)as Fl;pose proof(f_equal(@globals _ _)Fl)as Gw;pose proof(f_equal(@memory _ _)Fl)as Mw.
change(globals u3=globals z4)in Gw;change(memory u3=memory z4)in Mw.
exists w;split;[reflexivity|split;[exact W1|split;[exact End|split;[exact In|split]]]].
- rewrite Gt,Ef,Ef2,Ef3;change(globals u3=globals s);rewrite Gw,Gr,G3,Gb,Ga;exact(YhtW(globals s)s _ h eq_refl H).
- intros a A Ah;rewrite Mt,Ef,Ef2,Ef3;change(memory u3 a=memory s a);rewrite Mw,Mr,(K3 a A);exact(Keepb a Ah).
Qed.
End QcJ6.
Module QcJ7.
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
Import QN QT Qa1 Qbb QfR QZ Qae Qad QaP QZ0.
Import alignment.
Import Qau Qa8.
Import QN QT QZ Qad QQ Qae Qab Qa1 Qax Qgb Qi7 QJ QaP QZ0.
Import SourceSemantics.
Import extra.
Import Qi7.
Import Qh5 QaB Qa6 Qao Qgn QdL Qrl Q6M Q8y QXJ Qg7 QaBb QaT.
Import Qeg QmM Qhl Qgv Qj7 Qh7.
Import Base.
Import Qmk QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbL Quj.
Import QaM QaH Qfv Qo3 QsC Qfy.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdB Qau QBR QAN QQ.
Import QcIz QcIv Qey QaB Qw6 QzO QcIy.
Import Quj QZ0.
Import QcJ3 QcJ4 QhJ QnA QdO Qax.
  Inductive cls:=Hi(k:N)|Dst|Acct|Stor|Reads|Lst(w:N)|Dat(x:mlstring)(w:N)|Cnt(x:mlstring)(w:N)|Step(x:mlstring)|Got|GotAcct|Keys(w:N)|Under(x:mlstring)|Mark|Small.
Definition env:=list(mlstring*cls).
Definition mentions(c:cls):=match c with Dat x _|Cnt x _|Step x|Under x=>Some x|_=>None end.
Definition clean x c:=match mentions c with Some y=>negb(bool_decide(y=x))|None=>true end.
Definition drop x(E:env):env:=List.filter(fun yc=>negb(bool_decide(fst yc=x))&&clean x(snd yc))%bool E.
Definition high c:=match c with Hi k=>Some k|Dst=>Some 64|_=>None end.
Definition Yhu0(c d:cls):bool:=match c,d with|Hi a,Hi b=>a<=?b|Dst,Dst|Acct,Acct|Stor,Stor|Reads,Reads|Got,Got|GotAcct,GotAcct|Mark,Mark|Small,Small=>true|Lst a,Lst b|Keys a,Keys b=>a=?b|Dat x a,Dat y b|Cnt x a,Cnt y b=>bool_decide(x=y)&&(a=?b) |Step x,Step y|Under x,Under y=>bool_decide(x=y)|_,_=>false end.
Definition withinb(I E:env):bool:=forallb(fun xd=>existsb(fun yc=>bool_decide(fst yc=fst xd)&&Yhu0(snd yc)(snd xd))E)I.
Fixpoint seek x(E:env):option cls:=match E with[]=>None|(y,c)::E=>if bool_decide(y=x)then Some c else seek x E end.
Lemma Yhu1 x E c:seek x E=Some c ->List.In(x,c)E.
Proof.
induction E as[|[y d]E IH];cbn[seek];[discriminate|].
destruct(bool_decide(y=x))eqn:B;[apply bool_decide_spec in B;subst y;intros[= ->];left;reflexivity|intros H;right;exact(IH H)].
Qed.
Definition unkeyed(E:env):env:=List.filter(fun yc=>match snd yc with Keys _=>false|_=>true end)E.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzW).
Hypothesis Rd:Ypz X s1 hp acc rows R out Q.
Hypothesis Wc:Yz7 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Definition account p:=records p/\(exists r,rows p r) /\exists q,Q p q.
Definition Y8b w l:=(exists ad kind,records ad/\Yl s1 ad(Yvg kind)=Word l/\w=Yuu kind) \/(R l 24/\w=40).
Definition den(L:fmap decname(panSem.v 64))(h:word 64)(c:cls)(v:panSem.v 64):Prop:=match c with|Hi k=>exists d,v=ValWord d/\w2n hp<=w2n d<=heapEnd+k|Dst=>v=ValWord d0/\w2n hp<=w2n d0<=heapEnd+64|Acct=>exists d,v=ValWord d/\(d=n2w 0 \/account d) |Stor=>exists p r,rows p r/\v=ValWord(Yq r) |Reads=>exists p q,Q p q/\v=ValWord(Yq q) |Lst w=>exists l,v=ValWord l/\(l=n2w 0 \/Y8b w l) |Dat x w=>exists l b,FLOOKUP L x=Some(ValWord l) /\Y8b w l/\v=ValWord b/\Yl s1 l 0=Word b|Cnt x w=>exists l b,FLOOKUP L x=Some(ValWord l) /\Y8b w l/\v=ValWord b/\Yl s1 l 8=Word b|Step x=>exists d w,FLOOKUP L x=Some(ValWord d) /\v=ValWord w/\w2n hp<=w2n d/\w2n d+w2n w<=heapEnd+31|Got=>exists f l,v=panSem.RStruct[ValWord f;ValWord l] /\(l=n2w 0 \/R l 24) |GotAcct=>exists f l,v=panSem.RStruct[ValWord f;ValWord l] /\(l=n2w 0 \/account l) |Keys w=>exists o n,v=panSem.RStruct[ValWord o;ValWord n] /\w2n hp<=w2n o/\w2n o+w2n n*w<=w2n h|Under x=>exists o n k,FLOOKUP L x=Some(panSem.RStruct[ValWord o;ValWord n]) /\v=ValWord k/\w2n k<=w2n n|Mark=>exists m,v=ValWord m/\w2n hp<=w2n m<=w2n Yy|Small=>exists w,v=ValWord w/\w2n w<=9 end.
Definition holds(E:env)L h:=forall x c,List.In(x,c)E ->exists v,FLOOKUP L x=Some v/\den L h c v.
Lemma Yhu2 L L' h h' c v:(forall y,mentions c=Some y ->FLOOKUP L' y=FLOOKUP L y) ->w2n h<=w2n h' ->den L h c v ->den L' h' c v.
Proof.
intros Same Le;destruct c;cbn[den];try(intros D;exact D).
- intros(l&b&Lx&Rest);exists l,b;rewrite(Same _ eq_refl);exact(conj Lx Rest).
- intros(l&b&Lx&Rest);exists l,b;rewrite(Same _ eq_refl);exact(conj Lx Rest).
- intros(l&b&Lx&Rest);exists l,b;rewrite(Same _ eq_refl);exact(conj Lx Rest).
- intros(o&n&V&A&B);exists o,n;split;[exact V|lia].
- intros(o&n&k&Lx&Rest);exists o,n,k;rewrite(Same _ eq_refl);exact(conj Lx Rest).
Qed.
Lemma Yhu3 E x L L' h h':(forall y,y<>x ->FLOOKUP L' y=FLOOKUP L y) ->w2n h<=w2n h' ->holds E L h ->holds(drop x E)L' h'.
Proof.
intros Same Le H y c In;unfold drop in In;apply List.filter_In in In as(In&Ok);apply Bool.andb_true_iff in Ok as(Ne&Cl);cbn[fst snd]in Ne,Cl.
apply Bool.negb_true_iff,not_true_iff_false in Ne.
destruct(H y c In)as(v&Lv&D);exists v;split.
- rewrite Same;[exact Lv|intros ->;apply Ne;apply bool_decide_spec;reflexivity].
- refine(Yhu2 L L' h h' c v _ Le D);intros z Mz;apply Same;intros ->;unfold clean in Cl;rewrite Mz in Cl.
apply Bool.negb_true_iff,not_true_iff_false in Cl;apply Cl;apply bool_decide_spec;reflexivity.
Qed.
Lemma Yhu4 E L h h':w2n h<=w2n h' ->holds E L h ->holds E L h'.
Proof. intros Le H y c In;destruct(H y c In)as(v&Lv&D);exists v;split;[exact Lv|exact(Yhu2 L L h h' c v(fun _ _=>eq_refl)Le D)]. Qed.
Lemma holds_cons E L h x c v:FLOOKUP L x=Some v ->den L h c v ->holds E L h ->holds((x,c)::E)L h.
Proof. intros Lv D H y d[Hd|In];[injection Hd as<- <-;exists v;exact(conj Lv D)|exact(H y d In)]. Qed.
Definition sem(E:env)(s:state 64 F):=enc s/\exists h,Yn s h/\holds E(locals s)h.
Lemma Yhu5 E s t:code t=code s ->Yj t=Yj s ->locals t=locals s ->sem E s ->sem E t.
Proof.
intros C Fr L(En&h&H&Ho);split;[exact(YhtZ s1 hp R out records zones s t C Fr En)|].
exists h;split;[unfold Yn in*;rewrite(f_equal(@globals _ _)Fr:globals t=globals s);exact H|rewrite L;exact Ho].
Qed.
Definition triple(E:env)(p:prog 64)(E':env)(V:panSem.v 64->Prop):=forall s t r,sem E s ->evaluate(p,s)=(r,t) -> (r=None ->sem E' t) /\forall v,r=Some(panSem.Return v) ->enc t/\V v.
Lemma Yhu6 E s x v c:sem E s ->clean x c=true ->(forall h,Yn s h ->den(locals s)h c v) ->sem((x,c)::drop x E)(set_var x v s).
Proof.
intros(En&h&H&Ho)Cl D;split;[exact(YhtZ s1 hp R out records zones s(set_var x v s)eq_refl eq_refl En)|exists h;split;[exact H|]].
assert(O:forall y,y<>x ->FLOOKUP(locals(set_var x v s))y=FLOOKUP(locals s)y)by(intros y Ne;rewrite look;destruct(decide _);congruence).
apply(holds_cons _ _ _ _ _ v);[rewrite look;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)]| |exact(Yhu3 E x _ _ h h O ltac:(lia)Ho)].
refine(Yhu2 _ _ h h c v _ ltac:(lia)(D h H));intros y My;apply O;intros ->;unfold clean in Cl;rewrite My in Cl.
apply Bool.negb_true_iff,not_true_iff_false in Cl;apply Cl;apply bool_decide_spec;reflexivity.
Qed.
Lemma Yhu7 E s x v:sem E s ->sem(drop x E)(set_var x v s).
Proof.
intros(En&h&H&Ho);split;[exact(YhtZ s1 hp R out records zones s(set_var x v s)eq_refl eq_refl En)|exists h;split;[exact H|]].
refine(Yhu3 E x _ _ h h _ ltac:(lia)Ho);intros y Ne;rewrite look;destruct(decide _);congruence.
Qed.
Lemma Yhu8 E s u x:sem E u ->sem(drop x E)(YcU s u x).
Proof.
intros(En&h&H&Ho);split;[exact(YhtZ s1 hp R out records zones u(YcU s u x)eq_refl eq_refl En)|exists h;split;[exact H|]].
refine(Yhu3 E x _ _ h h _ ltac:(lia)Ho);intros y Ne;apply YhtJ;congruence.
Qed.
Lemma Yhu9 s u x:enc u ->enc(YcU s u x).
Proof. exact(YhtZ s1 hp R out records zones u(YcU s u x)eq_refl eq_refl). Qed.
  Lemma t_dec E x sh e p c E' V:(forall s v h,sem E s ->eval s e=Some v ->Yn s h ->den(locals s)h c v) ->clean x c=true ->triple((x,c)::drop x E)p E' V ->triple E(Dec x sh e p)(drop x E')V.
Proof.
intros D Cl T s t r S Run;split.
- intros ->;destruct(YdW _ _ _ _ _ _ Run)as(v&u&Ev&Sub& ->).
apply Yhu8;exact(proj1(T _ u None(Yhu6 E s x v c S Cl(fun h H=>D s v h S Ev H))Sub)eq_refl).
- intros w ->;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Ev&Sub& ->).
destruct(proj2(T _ u _(Yhu6 E s x v c S Cl(fun h H=>D s v h S Ev H))Sub)w eq_refl)as(En&Vw);split;[exact(Yhu9 s u x En)|exact Vw].
Qed.
Lemma t_dec0 E x sh e p E' V:triple(drop x E)p E' V ->triple E(Dec x sh e p)(drop x E')V.
Proof.
intros T s t r S Run;split.
- intros ->;destruct(YdW _ _ _ _ _ _ Run)as(v&u&Ev&Sub& ->).
apply Yhu8;exact(proj1(T _ u None(Yhu7 E s x v S)Sub)eq_refl).
- intros w ->;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Ev&Sub& ->).
destruct(proj2(T _ u _(Yhu7 E s x v S)Sub)w eq_refl)as(En&Vw);split;[exact(Yhu9 s u x En)|exact Vw].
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
Lemma YhuA E p E' V:ordinary_with_bytes p=true ->(forall s t,sem E s ->evaluate(p,s)=(None,t) ->sem E' t) ->triple E p E' V.
Proof.
intros Ord H s t r S Run;split;[intros ->;exact(H s t S Run)|intros v ->].
exact(False_ind _(YfF p Ord _ _ _ Run)).
Qed.
Lemma t_set E x e c V:(forall s v h,sem E s ->eval s e=Some v ->Yn s h ->den(locals s)h c v) ->clean x c=true ->triple E(Assign Local x e)((x,c)::drop x E)V.
Proof.
intros D Cl;apply YhuA;[reflexivity|intros s t S Run].
destruct(YER _ _ _ _ Run)as(v&Ev& ->);exact(Yhu6 E s x v c S Cl(fun h H=>D s v h S Ev H)).
Qed.
Lemma t_set0 E x e V:triple E(Assign Local x e)(drop x E)V.
Proof.
apply YhuA;[reflexivity|intros s t S Run].
destruct(YER _ _ _ _ Run)as(v&Ev& ->);exact(Yhu7 E s x v S).
Qed.
Lemma YhuB E g p V:ordinary_with_bytes p=true ->ordinary_with_bytes(While g p)=true ->triple E p E V ->triple E(While g p)E V.
Proof.
intros Op Ow T;apply(YhuA E _ E V Ow);intros s t S Run.
refine(YbnV(sem E)g p Op _ _ s t S Run).
- intros z Z;exact(Yhu5 E z(dec_clock z)eq_refl eq_refl eq_refl Z).
- intros z w Z Rz;exact(proj1(T z w None Z Rz)eq_refl).
Qed.
Lemma YhuC E e E' (V:panSem.v 64->Prop):(forall s v,sem E s ->eval s e=Some v ->V v) ->triple E(panLang.Return e)E' V.
Proof.
intros H s t r S Run;split.
- intros ->;exfalso;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)in Run;[destruct(_<=?_)in Run|];discriminate Run.
- intros v ->;split;[|exact(H s v S(Quj.YeLg _ _ _ _ Run))].
pose proof(Yke _ _ _ _ Run)as Fr;refine(YhtZ s1 hp R out records zones s t _ Fr(proj1 S)).
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&_&_&_&_&Ck&_);exact Ck.
Qed.
Lemma den_le L h c d v:Yhu0 c d=true ->den L h c v ->den L h d v.
Proof.
destruct c,d;cbn[Yhu0];try discriminate;try(intros _ D;exact D).
- intros Le(x&V&A);apply N.leb_le in Le;exists x;split;[exact V|lia].
- intros E;apply N.eqb_eq in E as ->;exact(fun D=>D).
- intros E;apply Bool.andb_true_iff in E as(E1&E2);apply bool_decide_spec in E1;apply N.eqb_eq in E2;subst;exact(fun D=>D).
- intros E;apply Bool.andb_true_iff in E as(E1&E2);apply bool_decide_spec in E1;apply N.eqb_eq in E2;subst;exact(fun D=>D).
- intros E;apply bool_decide_spec in E;subst;exact(fun D=>D).
- intros E;apply N.eqb_eq in E as ->;exact(fun D=>D).
- intros E;apply bool_decide_spec in E;subst;exact(fun D=>D).
Qed.
Lemma YhuD I E s:withinb I E=true ->sem E s ->sem I s.
Proof.
intros W(En&h&H&Ho);split;[exact En|exists h;split;[exact H|]].
intros x d In;unfold withinb in W;rewrite List.forallb_forall in W;specialize(W _ In);apply List.existsb_exists in W as((y&c) &Ic&Le);cbn[fst snd]in Le.
apply Bool.andb_true_iff in Le as(Ne&Le);apply bool_decide_spec in Ne;subst y.
destruct(Ho x c Ic)as(v&Lv&D);exists v;split;[exact Lv|exact(den_le _ _ c d v Le D)].
Qed.
Lemma YhuE E I p E' J V:withinb I E=true ->triple I p J V ->withinb E' J=true ->triple E p E' V.
Proof.
intros A T B s t r S Run;destruct(T s t r(YhuD I E s A S)Run)as(N&Rt);split;[intros Z;exact(YhuD E' J t B(N Z))|exact Rt].
Qed.
  Definition calls(E:env)f(args:list(exp 64))(E1:env)(oc:option cls):=forall s vs b ls rt v z,sem E s ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->enc z/\exists h,Yn z h/\holds E1(locals s)h/\match oc with Some c=>den(locals s)h c v|None=>True end.
Definition bind x(oc:option cls)(E:env):env:=match oc with Some c=>(x,c)::drop x E|None=>drop x E end.
Definition fresh_name x oc:=match oc with Some c=>clean x c|None=>true end.
Lemma YhuF E(s z:state 64 F)x v oc h:enc z ->Yn z h ->holds E(locals s)h ->match oc with Some c=>den(locals s)h c v|None=>True end ->fresh_name x oc=true ->sem(bind x oc E)(set_var x v(set_locals(locals s)z)).
Proof.
intros En H Ho D Cl.
assert(S:sem E(set_locals(locals s)z)).
{ split;[exact(YhtZ s1 hp R out records zones z(set_locals(locals s)z)eq_refl eq_refl En)|exists h;exact(conj H Ho)]. }
destruct oc as[c|];cbn[bind];[|exact(Yhu7 E _ x v S)].
apply(Yhu6 E _ x v c S Cl);intros h' H'.
change(Yn z h')in H';unfold Yn in H,H';rewrite H in H';injection H' as<-;exact D.
Qed.
Lemma t_bind E f args E1 oc x sh p E' V:calls E f args E1 oc ->fresh_name x oc=true ->triple(bind x oc E1)p E' V ->triple E(DecCall x sh f args p)(drop x E')V.
Proof.
intros C Cl T s t r S Run;split.
- intros ->;destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call1&Sub& ->).
destruct(C s vs b ls rt v z S Args Look Call1)as(En&h&H&Ho&D).
apply Yhu8;exact(proj1(T _ u None(YhuF E1 s z x v oc h En H Ho D Cl)Sub)eq_refl).
- intros w ->;destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call1&Sub& ->).
destruct(C s vs b ls rt v z S Args Look Call1)as(En&h&H&Ho&D).
destruct(proj2(T _ u _(YhuF E1 s z x v oc h En H Ho D Cl)Sub)w eq_refl)as(Eu&Vw);split;[exact(Yhu9 s u x Eu)|exact Vw].
Qed.
Lemma t_call E f args E1 oc V:calls E f args E1 oc ->triple E(Call(Some(None,None))f args)E1 V.
Proof.
intros C;apply YhuA;[reflexivity|intros s t S Run].
destruct(Yhse _ _ _ _ Run)as(vs&b&ls&rt&v&z&Args&Look&_&Body&_& ->).
destruct(C s vs b ls rt v z S Args Look Body)as(En&h&H&Ho&_).
split;[exact(YhtZ s1 hp R out records zones z(set_locals(locals s)z)eq_refl eq_refl En)|exists h;exact(conj H Ho)].
Qed.
Lemma YhuG E f args E1 oc x V:calls E f args E1 oc ->fresh_name x oc=true ->triple E(Call(Some(Some(Local,x),None))f args)(bind x oc E1)V.
Proof.
intros C Cl;apply YhuA;[reflexivity|intros s t S Run].
destruct(Ydgz _ _ _ _ _ Run)as(b&ls&rt&v&z& (vs&Args&Look&_) &Body& ->).
destruct(C s vs b ls rt v z S Args Look Body)as(En&h&H&Ho&D);exact(YhuF E1 s z x v oc h En H Ho D Cl).
Qed.
End Encoding.
End QcJ7.
Module QcJ8.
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
Import QU QdL QT QN QJ QaB QaZ QQ Qak Qab Qbb Qrl Qae Qad Qi7 QlD Qey QhJ Qax Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ QcJ3.
Definition here(x:string):exp 64:=Var Local(strlit x).
Definition field(off:N):exp 64:=panLang.Load One(Op Add[here "t";Const(n2w off)]).
Definition key_copy:prog 64:=Dec(strlit "leaf")One(panLang.Load One(Op Add[here "order";Panop Mul[here "i";Const(n2w 8)]])) (Seq(panLang.Call(Some(None,None))(strlit "memcpy")[Op Add[here "out";Panop Mul[here "i";here "stride"]];Op Add[here "keys";Panop Mul[here "leaf";here "stride"]];here "stride"]) (Assign Local(strlit "i")(Op Add[here "i";Const(n2w 1)]))).
Definition key_loop:prog 64:=While(Cmp Less(here "i")(here "n"))key_copy.
Lemma YhuH:Yh guestFn_htab_keys=Dec(strlit "stride")One(field 8)(Dec(strlit "n")One(field 24) (DecCall(strlit "out")One(strlit "alloc")[Op Add[Panop Mul[here "n";here "stride"];Const(n2w 8)]] (Dec(strlit "keys")One(field 32)(Dec(strlit "order")One(field 48)(Dec(strlit "i")One(Const(n2w 0)) (Seq key_loop(panLang.Return(panLang.RStruct[here "out";here "n"])))))))).
Proof. reflexivity. Qed.
  Definition YhuI {F}(v0:state 64 F)(h:word 64):=core v0(n2w 0)(n2w 0)(n2w 1)h.
Lemma YhuJ {F}(v0 s:state 64 F)h a:YhuI v0 h s ->w2n a+8<=w2n h ->memory s a=memory v0 a.
Proof. intros(_&_&_&K)A;apply K;split;[right|exact A];change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 1:word 64))with 1;lia. Qed.
Lemma YhuK {F}(v0 s t:state 64 F)h e1 e2 e3 d len:w2n h<=2952790016 ->YhuI v0 h s ->eval s e1=Some(ValWord d) ->eval s e3=Some(ValWord len) ->w2n h<=w2n d ->w2n d+w2n len<=2952790016 ->evaluate(panLang.Call(Some(None,None))(strlit "memcpy")[e1;e2;e3],s)=(None,t) ->YhuI v0 h t/\locals t=locals s.
Proof.
intros Top C E1 E3 Lo Hi Run.
refine(Yht7 v0(n2w 0)(n2w 0)(n2w 1)h _ _ _ _ s t e1 e2 e3 d len C E1 E3(or_intror(conj Lo Hi))Run);change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 1:word 64))with 1;lia.
Qed.
Section Keys.
Context {F:Type}(v0:state 64 F)(h n stride:word 64).
Hypothesis Top:w2n h+w2n n*w2n stride<=2952790016.
Hypothesis Small:w2n n<=4294967296.
Definition copying(s:state 64 F):=YhuI v0 h s/\Ya s(strlit "out")h/\Ya s(strlit "n")n/\Ya s(strlit "stride")stride/\ exists i,Ya s(strlit "i")i/\w2n i<=w2n n.
Lemma YhuL(s t:state 64 F)w:copying s ->eval s(Cmp Less(here "i")(here "n"))=Some(ValWord w) ->w<>n2w 0 ->evaluate(key_copy,s)=(None,t) ->copying t.
Proof.
intros(C&O&N1&St&i&I&Ii)G Ne Run.
pose proof(YhtD s(strlit "i")(strlit "n")i n w I N1 G Ne)as Lt;rewrite small_less in Lt by lia;apply N.ltb_lt in Lt.
destruct(YdW _ _ _ _ _ _ Run)as(v&u&_&Body& ->).
set(s1:=set_var(strlit "leaf")v s)in*.
assert(L:forall k x,k<>strlit "leaf" ->Ya s k x ->Ya s1 k x).
{ intros k x K X;unfold Ya,s1;rewrite look;destruct(decide _);[congruence|exact X]. }
assert(C1:YhuI v0 h s1)by exact(Yht6 v0 _ _ _ h s s1 eq_refl eq_refl C).
destruct(seq_none _ _ _ _ Body)as(m&Copy&Bump).
assert(Mle:(w2n i+1)*w2n stride<=w2n n*w2n stride)by(apply N.mul_le_mono_r;lia).
assert(P:w2n(i*stride)%w=w2n i*w2n stride)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(V:w2n(h+i*stride)%w=w2n h+w2n i*w2n stride).
{ unfold word_add;rewrite w2n_n2w,P;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
pose proof(L(strlit "out")_ ltac:(discriminate)O)as O1;pose proof(L(strlit "n")_ ltac:(discriminate)N1)as N2;pose proof(L(strlit "stride")_ ltac:(discriminate)St)as St1;pose proof(L(strlit "i")_ ltac:(discriminate)I)as I1.
assert(Ds:eval s1(Op Add[here "out";Panop Mul[here "i";here "stride"]])=Some(ValWord(h+i*stride)%w)).
{ unfold here;cbn[eval extra.OPT_MMAP];unfold Ya in*;rewrite St1,O1,I1.
change(Some(ValWord(h+(i*stride+n2w 0))%w)=Some(ValWord(h+i*stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YhuK v0 s1 m h _ _(here "stride")(h+i*stride)%w stride ltac:(lia)C1 Ds St1 ltac:(rewrite V;lia)ltac:(rewrite V;lia)Copy)as(Cm&Lm).
assert(Im:Ya m(strlit "i")i)by(unfold Ya;rewrite Lm;exact I1).
pose proof(YhtB m u(strlit "i")i Im Bump)as ->.
assert(K:forall k x,k<>strlit "leaf" ->k<>strlit "i" ->Ya s1 k x ->Ya(YcU s(set_var(strlit "i")(ValWord(i+n2w 1)%w)m)(strlit "leaf"))k x).
{ intros k x K1 K2 X;unfold Ya;rewrite YhtJ by congruence;rewrite look;destruct(decide _);[congruence|rewrite Lm;exact X]. }
split;[exact(Yht6 v0 _ _ _ h m _ eq_refl eq_refl Cm)|].
split;[apply K;[discriminate|discriminate|exact O1]|split;[apply K;[discriminate|discriminate|exact N2]|split;[apply K;[discriminate|discriminate|exact St1]|]]].
exists(i+n2w 1)%w;split;[unfold Ya;rewrite YhtJ by discriminate;rewrite look;destruct(decide _)as[_|E];[reflexivity|exfalso;apply E;reflexivity]|].
rewrite Yht3 by lia;lia.
Qed.
Lemma YhuM(s t:state 64 F):copying s ->evaluate(key_loop,s)=(None,t) ->copying t.
Proof.
intros C Run;refine(proj1(Yht4 copying(Cmp Less(here "i")(here "n"))key_copy ltac:(vm_compute;reflexivity)_ _ YhuL s t C Run)).
- intros z(Cz&Rest);exact(conj(Yht6 v0 _ _ _ h z(dec_clock z)eq_refl eq_refl Cz)Rest).
- reflexivity.
Qed.
End Keys.
  Theorem YhuN {F}(s t:state 64 F)tab h n stride ret:mapped s ->Yn s h ->w2n h<=w2n Yy ->Ya s(strlit "t")tab ->Yl s tab 8=Word stride ->Yl s tab 24=Word n ->w2n n<=4294967296 ->w2n n*w2n stride+8<dimword 64 ->evaluate(Yh guestFn_htab_keys,s)=(Some(panSem.Return ret),t) ->exists top,ret=panSem.RStruct[ValWord h;ValWord n] /\w2n h+w2n n*w2n stride+8<=w2n top<=w2n Yy/\ globals t=globals s|+(strlit "heap_ptr",ValWord top) /\top=Yab h(n2w(w2n n*w2n stride+8)) /\ memaddrs t=memaddrs s/\forall a,w2n a+8<=w2n h ->memory t a=memory s a.
Proof.
intros M H Lim T CS CN Small Bytes Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Hl:w2n Yy=2952790016)by(vm_compute;reflexivity).
assert(Rd:forall(z:state 64 F)off w v,memory z=memory s ->Ya z(strlit "t")tab ->Yl s tab off=Word w ->eval z(field off)=Some v ->v=ValWord w).
{ intros z off w v Mz Tz C E;unfold field,here in E;cbn[eval extra.OPT_MMAP]in E;unfold Ya in Tz;rewrite Tz in E;cbn in E.
rewrite !(proj1 WORD_ADD_0)in E;destruct(classical_dec _)in E;[|discriminate E].
unfold Yl in C;rewrite Mz,C in E;injection E as<-;reflexivity. }
rewrite YhuH in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&E1&R1& ->);clear Run.
pose proof(Rd s 8 stride v1 eq_refl T CS E1)as ->.
set(s1:=set_var(strlit "stride")(ValWord stride)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(v2&u2&E2&R2& ->);clear R1.
assert(T1:Ya s1(strlit "t")tab)by(unfold Ya,s1;looks;exact T).
pose proof(Rd s1 24 n v2 eq_refl T1 CN E2)as ->.
set(s2:=set_var(strlit "n")(ValWord n)s1)in*.
assert(N2:Ya s2(strlit "n")n)by(unfold Ya,s2;looks;reflexivity).
assert(S2:Ya s2(strlit "stride")stride)by(unfold Ya,s2,s1;looks;reflexivity).
destruct(Ybc _ _ _ _ _ _ _ _ R2)as(vs1&bd&ls&rt&aux&z&u3&Args&Look&Al&R3&Ef);clear R2.
set(sz:=(n*stride+n2w 8)%w)in*.
assert(Ev:eval s2(Op Add[Panop Mul[here "n";here "stride"];Const(n2w 8)])=Some(ValWord sz)).
{ unfold here;cbn[eval extra.OPT_MMAP];unfold Ya in*;rewrite N2,S2.
change(Some(ValWord(n*stride+(n2w 8+n2w 0))%w)=Some(ValWord sz));rewrite(proj1 WORD_ADD_0);reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M:code s2=Yi)Fn Look)as ->.
assert(Ln:FLOOKUP ls(strlit "n")=Some(ValWord sz)).
{ unfold lookup_code in Look;change(code s2)with(code s)in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _;reflexivity|discriminate Look]. }
destruct(YdX(set_locals ls(dec_clock s2))z sz aux(proj1 M)Ln Al)as(h' &H' &Grow&Hi& -> &Mz&Gz).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h'))in H';unfold Yn in H;rewrite H in H';injection H' as<-.
change(memory z=memory s)in Mz;change(globals z=globals s|+(strlit "heap_ptr",ValWord(Yab h sz)))in Gz.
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
- refine(Yht6 v0 _ _ _ h v0 e eq_refl eq_refl _);split;[exact Mz'|split;[reflexivity|split;reflexivity]].
- split;[looks;reflexivity|split;[looks;reflexivity|split;[looks;reflexivity|exists(n2w 0);split;[looks;reflexivity|change(w2n(n2w 0:word 64))with 0;lia]]]]. }
destruct(YhtU key_loop _ _ _ _ ltac:(vm_compute;reflexivity)R6)as(y&Loop&Last);clear R6.
destruct(YhuM v0 h n stride ltac:(lia)Small e y I0 Loop)as(Cy&Oy&Ny&_).
pose proof(Quj.YeLg _ _ _ _ Last)as Er;pose proof(Yke _ _ _ _ Last)as Fl.
unfold here,Ya in*;cbn[eval extra.OPT_MMAP]in Er;rewrite Oy,Ny in Er;injection Er as<-.
pose proof(f_equal(@globals _ _)Fl)as Gw;pose proof(f_equal(@memory _ _)Fl)as Mw.
change(globals u6=globals y)in Gw;change(memory u6=memory y)in Mw.
exists(Yab h sz).
split;[reflexivity|split;[lia|split;[|split;[|split;[exact Dom|]]]]].
- rewrite Ef;change(globals u6=globals s|+(strlit "heap_ptr",ValWord(Yab h sz)));rewrite Gw,(proj1(proj2 Cy));exact Gz.
- f_equal;apply word_eq_w2n;rewrite Sz,w2n_n2w,N.mod_small by exact Bytes;reflexivity.
- intros a A;rewrite Ef;change(memory u6 a=memory s a);rewrite Mw,(YhuJ v0 y h a Cy A);change(memory z a=memory s a);rewrite Mz;reflexivity.
Qed.
End QcJ8.
Module QcJ9.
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
Import QN QT QU Qbb QfR QaZ QZ Qdb Qae Qad QaP QZ0.
Import alignment.
Import Qau Qgm Qa8.
Import Qj1.
Import QN QT QU QZ Qad QQ Qae Qab Qgb Qi7 QJ QaP QGI QZ0.
Import SourceSemantics.
Import extra.
Import Qj1 QGI Qi7.
Import Qh5 Qa6 Qao Qgn QdL Qrl Q6M Q8y Qsz QCM QXJ Qg7 QaBb QaT.
Import Qaj Qeg QmM Qhl Qgv Qj7 QnD Qh7.
Import Base.
Import Qmk QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import Qak QbL.
Import QaM QaH Qfv Qo3 QsC Qfy.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdB Qau QBR Qel QAN QQ.
Import QcIz QcIv Qw6.
Import QGI Qj1 QZ0.
Import QcJ2 QcJ3 QcJ4.
Import QcJ7 Qab Qsz QjF Qa7Y Qgm Qad Qae.
Lemma YhuO {F}:@YaXj F(Yh guestFn_htab_has).
Proof.
eapply(@YCb F _(fun s=>s)(fun f=>bool_decide(f=strlit "htab_find_leaf")||bool_decide(f=strlit "memeq"))%bool);[|vm_compute;reflexivity].
intros f Good;apply Bool.orb_true_iff in Good as[G|G];apply bool_decide_spec in G;subst f.
- eapply(YafE _[(strlit "t",One);(strlit "key",One)]guestFn_htab_find_leaf One);[vm_compute;reflexivity|exact YzD].
- eapply(YafE _[(strlit "a",One);(strlit "b",One);(strlit "n",One)]guestFn_memeq One);[vm_compute;reflexivity|exact YZx].
Qed.
Lemma Yhss(a b:word 64):w2n(a+b)%w=(w2n a+w2n b)mod dimword 64.
Proof. change((a+b)%w)with(n2w(w2n a+w2n b):word 64);apply w2n_n2w. Qed.
Lemma YhuP(a b:word 64):(a+(b+n2w 0))%w=(a+b)%w.
Proof. apply word_eq_w2n;rewrite !Yhss;change(w2n(n2w 0:word 64))with 0;rewrite N.add_0_r,N.Div0.add_mod_idemp_r;reflexivity. Qed.
Lemma YhuQ {F}(s:state 64 F)e k a:eval s e=Some(ValWord a) ->eval s(Op asm.Add[e;panLang.Const k])=Some(ValWord(a+k)%w).
Proof. intros E;cbn[eval extra.OPT_MMAP];rewrite E;cbn;rewrite YhuP;reflexivity. Qed.
Lemma YhuR {F}(s:state 64 F)e f a b:eval s e=Some(ValWord a) ->eval s f=Some(ValWord b) ->eval s(Op asm.Add[e;f])=Some(ValWord(a+b)%w).
Proof. intros E G;cbn[eval extra.OPT_MMAP];rewrite E,G;cbn;rewrite YhuP;reflexivity. Qed.
Lemma YhuS {F}(s:state 64 F)e a v:eval s e=Some(ValWord a) ->eval s(panLang.Load One e)=Some v ->v=Val(memory s a).
Proof.
intros E Run;cbn[eval]in Run;rewrite E in Run;cbn in Run;destruct(classical_dec _)as[In|]in Run;[injection Run as<-;reflexivity|discriminate Run].
Qed.
Lemma YhuT {F}(s:state 64 F)x off a v:Ya s x a ->eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const(n2w off)]))=Some v ->v=Val(Yl s a off).
Proof. intros X Run;exact(YhuS s _ _ v(YhuQ s(Var Local x)_ a X)Run). Qed.
Lemma YhuU(d w:word 64):w2n d+w2n w<18446744073709551616 ->w2n(d+w)%w=w2n d+w2n w.
Proof. intros B;rewrite Yhss;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by exact B;reflexivity. Qed.
Lemma YhuV n:n<18446744073709551616 ->w2n(n2w n:word 64)=n.
Proof. intros B;rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;apply N.mod_small;exact B. Qed.
  Ltac enter M Look f ps body rt0:=let Fn:=fresh "Fn" in let Eb:=fresh "Eb" in assert(Fn:FLOOKUP Yi(strlit f)=Some(ps,(body,rt0)))by(vm_compute;reflexivity);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eb;subst;unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _;clear Fn|discriminate Look].
Lemma YhuW {F}(s:state 64 F)(a k:panSem.v 64)b ls rt:mapped s ->lookup_code(code s)(strlit "htab_get")[a;k]=Some(b,(ls,rt)) ->exists w,k=ValWord w.
Proof.
intros M Look.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Sh in Look;[clear Look|discriminate Look].
destruct k as[[k]|ks|nm ks];[exists k;reflexivity| |].
all:apply andb_true_iff in Sh as(_&Sh);apply bool_decide_spec in Sh;inversion Sh;subst;repeat match goal with H:LIST_REL _(_::_)(_::_)|-_=>inversion H;clear H;subst end;cbn in*;discriminate.
Qed.
Definition wordy(e:exp 64):=forall F(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w.
Lemma YhuX e:wordy(panLang.Load One e).
Proof. intros F s v H;exact(Yg4 s e v H). Qed.
Lemma YhuY w:wordy(panLang.Const w).
Proof. intros F s v H;cbn[eval]in H;injection H as<-;exists w;reflexivity. Qed.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzW).
Hypothesis Rd:Ypz X s1 hp acc rows R out Q.
Hypothesis Wc:Yz7 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Y8b s1 R records).
Lemma YhuZ(s t:state 64 F)h:enc s ->code t=code s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Yn t h ->w2n hp<=w2n h<=w2n Yy -> (forall a,spared s1 hp R out records zones a ->memory t a=memory s a) ->enc t.
Proof.
intros(M&B&G&_&K)C D Bt Gt H Hh Kt.
split;[split;[rewrite C;exact(proj1 M)|rewrite D;exact(proj2 M)]|split;[rewrite Bt;exact B|split;[intros k Nk;rewrite(Gt k Nk);exact(G k Nk)|split;[exists h;exact(conj H Hh)|intros a A;rewrite(Kt a A);exact(K a A)]]]].
Qed.
Lemma Yhua(s:state 64 F)h h':Yn s h ->Yn s h' ->h'=h.
Proof. unfold Yn;intros A B;rewrite A in B;injection B as<-;reflexivity. Qed.
Lemma Yhub(s:state 64 F)h:enc s ->Yn s h ->w2n hp<=w2n h<=w2n Yy.
Proof. intros(_&_&_& (h' &H' &Hh) &_)H;rewrite(Yhua s h' h H' H);exact Hh. Qed.
Lemma Yhuc E s x c:Sem E s ->List.In(x,c)E ->exists v h,FLOOKUP(locals s)x=Some v/\Yn s h/\Den(locals s)h c v.
Proof. intros(_&h&H&Ho)In;destruct(Ho x c In)as(v&Lv&D);exists v,h;exact(conj Lv(conj H D)). Qed.
Lemma high_value E s x c k:Sem E s ->List.In(x,c)E ->high c=Some k ->exists d,Ya s x d/\w2n hp<=w2n d<=heapEnd+k.
Proof.
intros S In Hk;destruct(Yhuc E s x c S In)as(v&h&Lv&_&D).
destruct c;cbn[high]in Hk;try discriminate Hk;injection Hk as<-;cbn[den]in D.
- destruct D as(d& -> &B);exists d;exact(conj Lv B).
- destruct D as(-> &B);exists d0;exact(conj Lv B).
Qed.
  Lemma record_words p s off:enc s ->records p ->off+8<=40 ->Yl s p off=Yl s1 p off.
Proof.
intros E Rp Off;assert(P:YeK s1 hp acc parts records zones p 40)by(right;left;split;[exact Rp|reflexivity]).
refine(Yhtc s1 hp R out records zones s p 40 off E(Yhsz X Y s1 hp acc rows R out Q parts records zones Rd Wc p 40 P)_ Off).
exact(proj2(proj2(Yn1 s1 hp acc parts records zones(proj1 Wc)p 40 P))).
Qed.
Lemma Yhud p r:rows p r ->Yl s1 p 0=Word(Yq r).
Proof.
intros H;destruct(proj1(proj1(proj1(proj1 Rd)))p r H)as(Mp&_);unfold Yl.
replace(p+n2w 0)%w with p by(apply word_eq_w2n;rewrite Yhss;change(w2n(n2w 0:word 64))with 0;rewrite N.add_0_r;symmetry;apply N.mod_small,w2n_lt);exact Mp.
Qed.
Lemma Yhue l w:Islist w l ->away s1 R out records zones l 24/\w2n l+24<=w2n hp.
Proof.
intros[(ad&kind&Ra&Cell&_)|(Rl&_)].
- assert(P:YeK s1 hp acc parts records zones l 24)by(right;right;exists ad,kind;exact(conj Ra(conj Cell eq_refl))).
split;[exact(Yhsz X Y s1 hp acc rows R out Q parts records zones Rd Wc l 24 P)|exact(proj2(proj2(Yn1 s1 hp acc parts records zones(proj1 Wc)l 24 P)))].
- split;[exact(Yhsy X Y s1 hp acc rows R out Q parts records zones Rd Wc l Rl)|exact(proj2(proj2(proj1(proj2(proj1 Rd))l 24 Rl)))].
Qed.
Lemma Yhuf s l w off:enc s ->Islist w l ->off+8<=24 ->Yl s l off=Yl s1 l off.
Proof. intros E L Off;destruct(Yhue l w L)as(A&B);exact(Yhtc s1 hp R out records zones s l 24 off E A B Off). Qed.
Lemma Yhug l w:Islist w l ->exists b c cap,Yl s1 l 0=Word b/\Yl s1 l 8=Word(n2w c) /\c<=cap/\0<w<=40/\ sortable s1 R out records zones b(cap*w) /\w2n b+cap*w<=w2n hp.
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
Lemma Yhuh tab size stride a:YYY s1 hp tab size stride a ->exists n,Yl s1 tab 8=Word(n2w stride) /\Yl s1 tab 24=Word n/\size<=stride/\w2n n*stride+88<=w2n hp/\w2n tab+88<=w2n hp/\w2n n<=w2n hp/\stride<=w2n hp.
Proof.
intros(_&_&_&_&End&pos&next&live&slots& (((A1&A2&A3) &L1&L2&L3&L4&_&S8&_&_&S24&_) &_)).
exists pos;split;[exact(proj2 S8)|split;[exact(proj2 S24)|split;[exact L4|]]];nia.
Qed.
Lemma Yhui q o:YeHY s1 hp q o ->exists st n,Yl s1(Yq q)8=Word st/\Yl s1(Yq q)24=Word n/\32<=w2n st/\w2n n*w2n st+88<=w2n hp/\w2n(Yq q)+88<=w2n hp/\w2n n<=2952790016.
Proof.
intros(B32& ((_&_&_&Cn) &_) &_);destruct(Yhuh _ _ _ _ Cn)as(n&C8&C24&Sz&End&T&Nn&St);rewrite B32 in Sz.
assert(Lim:w2n hp<=2952790016)by exact(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj1 Rd))))))))).
exists(n2w(table_stride q)),n;rewrite YhuV by lia.
split;[exact C8|split;[exact C24|split;[exact Sz|split;[exact End|split;[exact T|lia]]]]].
Qed.
  Lemma Yhuj(s z:state 64 F)ls b r:enc s ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->Qaj.Yx z=Qaj.Yx s ->enc z/\forall h,Yn s h ->Yn z h.
Proof.
intros E Run MG;pose proof(f_equal fst MG)as Me;pose proof(f_equal snd MG)as Gl;change(memory z=memory s)in Me;change(globals z=globals s)in Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_&_&_&Ck&_).
pose proof E as(_&_&_& (h&H&Hh) &_).
assert(Hz:forall h,Yn s h ->Yn z h)by(intros h0 H0;unfold Yn;rewrite Gl;exact H0).
split;[|exact Hz].
refine(YhuZ s z h E Ck Dm Bm _(Hz h H)Hh _);[intros k _;rewrite Gl;reflexivity|intros a _;rewrite Me;reflexivity].
Qed.
Lemma Yhuk E f args:(forall(s z:state 64 F)vs b ls rt v,mapped s ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Qaj.Yx z=Qaj.Yx s) ->Calls E f args E None.
Proof.
intros Q0 s vs b ls rt v z(En&h&H&Ho)_ Look Run.
destruct(Yhuj s z ls b _ En Run(Q0 s z vs b ls rt v(proj1 En)Look Run))as(Ez&Hz).
split;[exact Ez|exists h;exact(conj(Hz h H)(conj Ho I))].
Qed.
Lemma Yhul E args:Calls E(strlit "u256_from_be")args E None.
Proof.
apply Yhuk;intros s z vs b ls rt v M Look Run;rewrite(proj1 M)in Look.
exact(YbCP vs b ls rt Look(set_locals ls(dec_clock s))z _(proj1 M)Run).
Qed.
Lemma Yhum(s t:state 64 F):Yj t=Yj s ->Qaj.Yx t=Qaj.Yx s.
Proof. intros Fr;exact(f_equal(fun q:state 64 F=>(memory q,globals q))Fr). Qed.
Lemma Yhun E args:Calls E(strlit "htab_item")args E None.
Proof.
apply Yhuk;intros s z vs b ls rt v M Look Run.
enter M Look "htab_item" [(strlit "t",One);(strlit "ordinal",One)](Yh guestFn_htab_item)(Comb[One;One;One]).
exact(Yhum _ _(YGh(Yh guestFn_htab_item)eq_refl(set_locals _(dec_clock s))z _(proj1 M)Run)).
Qed.
Lemma Yhuo E args:Calls E(strlit "htab_has")args E None.
Proof.
apply Yhuk;intros s z vs b ls rt v M Look Run.
enter M Look "htab_has" [(strlit "t",One);(strlit "key",One)](Yh guestFn_htab_has)One.
exact(Yhum _ _(YhuO(set_locals _(dec_clock s))z _(proj1 M)Run)).
Qed.
  Lemma Yhup(s t:state 64 F)v:evaluate(Yh guestFn_htab_get,s)=(Some(panSem.Return v),t) ->exists f l,v=panSem.RStruct[ValWord f;ValWord l].
Proof. intros Run;destruct(YLR s t _ Run)as[->|(st&val&_&Lv& ->)];[do 2 eexists;reflexivity|destruct(Yg4 st _ val Lv)as(w& ->);do 2 eexists;reflexivity]. Qed.
Lemma Yhuq E x e:List.In(x,Stor)E ->Calls E(strlit "htab_get")[Var Local x;e]E(Some Got).
Proof.
intros In s vs b ls rt v z S Args Look Run;destruct(Yhuc E s x _ S In)as(tv&h&Lx&H& (p&r&Hr& ->)).
pose proof S as(En&h' &H' &Ho);pose proof(Yhua s h h' H H')as Eh;subst h'.
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx in Args;destruct(eval s e)as[k|]in Args;[|discriminate Args];injection Args as<-.
pose proof(proj1 En)as M;destruct(YhuW s _ _ _ _ _ M Look)as(kw& ->).
enter M Look "htab_get" [(strlit "t",One);(strlit "key",One)](Yh guestFn_htab_get)(Comb[One;One]).
destruct(Yhup _ _ _ Run)as(f&l& ->).
match type of Run with evaluate(_,?u)=_=>destruct(YdzV X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 u z p r kw f l(YhtZ s1 hp R out records zones s u eq_refl eq_refl En)Hr eq_refl eq_refl Run)as(Fr&Ans)end.
destruct(Yhuj s z _ _ _ En Run(Yhum _ _ Fr))as(Ez&Hz).
split;[exact Ez|exists h;split;[exact(Hz h H')|split;[exact Ho|]]].
exists f,l;split;[reflexivity|destruct Ans as[(_& ->)|(_&Rl)];[left;reflexivity|right;exact Rl]].
Qed.
Lemma Yhur s:enc s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc).
Proof. intros(_&_&G&_);rewrite(G(strlit "bal_accounts")ltac:(discriminate));exact(proj1(proj1(proj2 Rd))). Qed.
Lemma Yhus E e:Calls E(strlit "htab_get")[Var Global(strlit "bal_accounts");e]E(Some GotAcct).
Proof.
intros s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho).
cbn[extra.OPT_MMAP eval]in Args;rewrite(Yhur s En)in Args;destruct(eval s e)as[k|]in Args;[|discriminate Args];injection Args as<-.
pose proof(proj1 En)as M;destruct(YhuW s _ _ _ _ _ M Look)as(kw& ->).
enter M Look "htab_get" [(strlit "t",One);(strlit "key",One)](Yh guestFn_htab_get)(Comb[One;One]).
destruct(Yhup _ _ _ Run)as(f&l& ->).
match type of Run with evaluate(_,?u)=_=>destruct(Yhtg X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 u z kw f l(YhtZ s1 hp R out records zones s u eq_refl eq_refl En)eq_refl eq_refl Run)as(Fr&Ans)end.
destruct(Yhuj s z _ _ _ En Run(Yhum _ _ Fr))as(Ez&Hz).
split;[exact Ez|exists h;split;[exact(Hz h H)|split;[exact Ho|]]].
exists f,l;split;[reflexivity|destruct Ans as[(_& ->)|(_&A&B&C)];[left;reflexivity|right;exact(conj C(conj A B))]].
Qed.
End Encoding.
End QcJ9.
Module QcJA.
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
Import QN QT QaD Qbb QfR QZ Qae Qad QaP QZ0.
Import alignment.
Import Qau Qa8.
Import QdN.
Import QN QT QZ Qad QQ Qae Qab Qax QaD Qgb Qi7 QJ QaP QZ0.
Import SourceSemantics.
Import extra.
Import Qi7 QaD.
Import Qh5 Qa6 Qao Qgn QdL Qrl Q6M Q8y QXJ Qg7 QaBb QaT.
Import Qeg QmM Qhl Qgv Qj7 Qh7.
Import Base.
Import Qmk QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbL Quj.
Import QaM QaH Qfv Qo3 QsC Qsx Qfy.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdB Qau QBR QAN QQ.
Import QcIz QcIv Qw6 QcIy.
Import Quj Qsx QZ0.
Import QcJ2 QcJ3 QcJ4 QcJ6 QhJ Qax.
Import QcJ7 QcJ8 Qab Qad Qae.
Import QcJ9 Q2f Qi7 QhJ.
Definition Yhut {F}(s z:state 64 F)(d h:word 64)(v:panSem.v 64):=exists w,v=ValWord w/\w2n d+w2n w<=heapEnd+31/\w2n d<heapEnd/\globals z=globals s/\ forall a,w2n a+8<=w2n d ->w2n a+8<=w2n h ->memory z a=memory s a.
Lemma Yhuu:w2n(Yy:word 64)=2952790016.
Proof. vm_compute;reflexivity. Qed.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzW).
Hypothesis Rd:Ypz X s1 hp acc rows R out Q.
Hypothesis Wc:Yz7 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Y8b s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
  Lemma Yhuv(s z:state 64 F)ls b r h d v:enc s ->Yn s h ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->w2n hp<=w2n d ->Yhut s z d h v ->enc z/\Yn z h.
Proof.
intros E H Run Dh(w&_&_&_&Gl&Kp);destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_&_&_&Ck&_).
pose proof(Yhub s1 hp R out records zones s h E H)as Hh.
assert(Hz:Yn z h)by(unfold Yn;rewrite Gl;exact H).
split;[|exact Hz].
refine(YhuZ s1 hp R out records zones s z h E Ck Dm Bm _ Hz Hh _);[intros k _;rewrite Gl;reflexivity|].
intros a(A&_);apply Kp;lia.
Qed.
Lemma put_call E p c k f rest:List.In(p,c)E ->high c=Some k ->k<=4096 -> (forall(s z:state 64 F)vs b ls rt v d h es,mapped s ->Yn s h ->w2n h<=w2n Yy ->near d ->vs=ValWord d::es ->extra.OPT_MMAP(eval s)rest=Some es ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Yhut s z d h v) ->Calls E f(Var Local p::rest)E(Some(Step p)).
Proof.
intros In Hk K P s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho).
destruct(high_value s1 hp rows R out Q records zones d0 E s p c k S In Hk)as(d&Lp&Bd).
cbn[extra.OPT_MMAP]in Args;cbn[eval]in Args;rewrite Lp in Args;destruct(extra.OPT_MMAP(eval s)rest)as[es|]eqn:Es in Args;[|discriminate Args];injection Args as<-.
pose proof(P s z _ b ls rt v d h es(proj1 En)H(proj2(Yhub s1 hp R out records zones s h En H))ltac:(unfold near;lia)eq_refl Es Look Run)as Po.
destruct(Yhuv s z ls b _ h d v En H Run(proj1 Bd)Po)as(Ez&Hz);destruct Po as(w& -> &W1&_).
split;[exact Ez|exists h;split;[exact Hz|split;[exact Ho|]]].
exists d,w;split;[exact Lp|split;[reflexivity|split;[exact(proj1 Bd)|exact W1]]].
Qed.
Lemma Yhuw(s z:state 64 F)ls d h v:Yhtr(set_locals ls(dec_clock s))z d v ->Yhut s z d h v.
Proof. intros(w&V&_&A&B&G&K);exists w;split;[exact V|split;[exact A|split;[exact B|split;[exact G|intros a Ha _;exact(K a Ha)]]]]. Qed.
Lemma Yhux E p c k e:List.In(p,c)E ->high c=Some k ->k<=4096 ->wordy e ->Calls E(strlit "rlp_encode_word")[Var Local p;e]E(Some(Step p)).
Proof.
intros In Hk K We;refine(put_call E p c k _ _ In Hk K _);intros s z vs b ls rt v d h es M H Hl Nr ->Es Look Run.
cbn[extra.OPT_MMAP]in Es;destruct(eval s e)as[x|]eqn:Ex in Es;[|discriminate Es];injection Es as<-;destruct(We F s x Ex)as(w& ->).
enter M Look "rlp_encode_word" [(strlit "dst",One);(strlit "w",One)](Yh guestFn_rlp_encode_word)One.
match type of Run with evaluate(_,?u)=_=>exact(Yhuw s z _ d h v(Yhtu u z d w v M eq_refl eq_refl Nr Run))end.
Qed.
Lemma Yhuy E p c k e n:List.In(p,c)E ->high c=Some k ->k<=4096 ->wordy n ->Calls E(strlit "rlp_encode_bytes")[Var Local p;e;n]E(Some(Step p)).
Proof.
intros In Hk K We;refine(put_call E p c k _ _ In Hk K _);intros s z vs b ls rt v d h es M H Hl Nr ->Es Look Run.
cbn[extra.OPT_MMAP]in Es;destruct(eval s e)as[y|]in Es;[|discriminate Es];destruct(eval s n)as[x|]eqn:Ex in Es;[|discriminate Es];injection Es as<-;destruct(We F s x Ex)as(w& ->).
enter M Look "rlp_encode_bytes" [(strlit "dst",One);(strlit "src",One);(strlit "n",One)](Yh guestFn_rlp_encode_bytes)One.
match type of Run with evaluate(_,?u)=_=>exact(Yhuw s z _ d h v(Yhtw u z d w v M eq_refl eq_refl Nr Run))end.
Qed.
Lemma Yhuz E p c k e:List.In(p,c)E ->high c=Some k ->k<=4096 ->Calls E(strlit "rlp_put_u256")[Var Local p;e]E(Some(Step p)).
Proof.
intros In Hk K;refine(put_call E p c k _ _ In Hk K _);intros s z vs b ls rt v d h es M H Hl Nr ->Es Look Run.
cbn[extra.OPT_MMAP]in Es;destruct(eval s e)as[x|]in Es;[|discriminate Es];injection Es as<-.
enter M Look "rlp_put_u256" [(strlit "dst",One);(strlit "v",Comb[One;One;One;One])](Yh guestFn_rlp_put_u256)One.
match type of Run with evaluate(_,?u)=_=>destruct(Yhtz u z d x h v M eq_refl eq_refl Nr H Hl Run)as(w& -> &_&A&B&G&Kp)end.
exists w;split;[reflexivity|split;[exact A|split;[exact B|split;[exact G|exact Kp]]]].
Qed.
  Lemma Yhv0(s z:state 64 F)ls b r h h':enc s ->Yn s h ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->globals z=globals s|+(strlit "heap_ptr",ValWord h') ->w2n hp<=w2n h'<=w2n Yy ->(forall a,w2n a+8<=w2n hp ->memory z a=memory s a) ->enc z/\Yn z h'.
Proof.
intros E H Run Gl Hh Kp;destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_&_&_&Ck&_).
assert(Hz:Yn z h')by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)]).
split;[|exact Hz].
refine(YhuZ s1 hp R out records zones s z h' E Ck Dm Bm _ Hz Hh _);[|intros a(A&_);exact(Kp a A)].
intros k Nk;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _)as[X0|_];[exfalso;exact(Nk(eq_sym X0))|reflexivity].
Qed.
Lemma mark_run(s t:state 64 F)h v:Yn s h ->evaluate(Yh guestFn_heap_mark,s)=(Some(panSem.Return v),t) ->v=ValWord h/\Yj t=Yj s.
Proof.
intros H Run;split;[|exact(Yke _ _ _ _ Run)].
pose proof(Quj.YeLg _ _ _ _ Run)as Ev;cbn[eval]in Ev;unfold Yn in H;rewrite H in Ev;injection Ev as<-;reflexivity.
Qed.
Lemma Yhv1 E:Calls E(strlit "heap_mark")[]E(Some Mark).
Proof.
intros s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho);cbn in Args;injection Args as<-;pose proof(proj1 En)as M.
enter M Look "heap_mark" (@nil(mlstring*shape))(Yh guestFn_heap_mark)One.
match type of Run with evaluate(_,?u)=_=>destruct(mark_run u z h v H Run)as(-> &Fr)end.
destruct(Yhuj s1 hp R out records zones s z _ _ _ En Run(Yhum _ _ Fr))as(Ez&Hz).
split;[exact Ez|exists h;split;[exact(Hz h H)|split;[exact Ho|]]].
exists h;split;[reflexivity|exact(Yhub s1 hp R out records zones s h En H)].
Qed.
Lemma Yhv2 E L h h':holds s1 hp rows R Q records d0 E L h ->holds s1 hp rows R Q records d0(unkeyed E)L h'.
Proof.
intros Ho x c In;unfold unkeyed in In;apply List.filter_In in In as(In&Nk);destruct(Ho x c In)as(v&Lv&D);exists v;split;[exact Lv|].
destruct c;cbn[snd]in Nk;try discriminate Nk;exact D.
Qed.
Lemma Yhv3 E x:List.In(x,Mark)E ->Calls E(strlit "heap_release")[Var Local x](unkeyed E)None.
Proof.
intros In s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho);destruct(Ho x _ In)as(xv&Lx& (m& -> &Bm));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx in Args;injection Args as<-.
enter M Look "heap_release" [(strlit "m",One)](Yh guestFn_heap_release)One.
match type of Run with evaluate(_,?u)=_=>destruct(YhtV u z m v eq_refl Run)as(Me&Gl)end.
destruct(Yhv0 s z _ _ _ h m En H Run Gl Bm(fun a _=>f_equal(fun g=>g a)Me))as(Ez&Hz).
split;[exact Ez|exists m;split;[exact Hz|split;[exact(Yhv2 E _ h m Ho)|exact I]]].
Qed.
Lemma Yhv4 E e:wordy e ->Calls E(strlit "alloc")[e]E(Some(Hi 0)).
Proof.
intros We s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho);pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP]in Args;destruct(eval s e)as[x|]eqn:Ex in Args;[|discriminate Args];injection Args as<-;destruct(We F s x Ex)as(n& ->).
enter M Look "alloc" [(strlit "n",One)](Yh guestFn_alloc)One.
match type of Run with evaluate(_,?u)=_=>destruct(YdX u z n v(proj1 M)eq_refl Run)as(p&Hp&Grow&Top& -> &Me&Gl)end.
change(Yn s p)in Hp;pose proof(Yhua s h p H Hp)as Eh;subst p.
pose proof(Yhub s1 hp R out records zones s h En H)as Hh;specialize(Grow(proj2 Hh)).
destruct(Yhv0 s z _ _ _ h _ En H Run Gl ltac:(lia)(fun a _=>f_equal(fun g=>g a)Me))as(Ez&Hz).
split;[exact Ez|exists(Yab h n);split;[exact Hz|split;[exact(Yhu4 s1 hp rows R Q records d0 E _ h(Yab h n)ltac:(lia)Ho)|]]].
exists h;split;[reflexivity|rewrite Yhts;rewrite Yhuu in Hh;lia].
Qed.
  Lemma Yhv5(s z:state 64 F)tab n st h v w:enc s ->Yn s h ->Yl s tab 8=Word st ->Yl s tab 24=Word n ->w<=w2n st ->w2n n*w2n st+88<=w2n hp ->w2n n<=2952790016 ->forall ls,FLOOKUP ls(strlit "t")=Some(ValWord tab) ->evaluate(Yh guestFn_htab_keys,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->exists top,v=panSem.RStruct[ValWord h;ValWord n] /\enc z/\Yn z top/\w2n h+w2n n*w<=w2n top/\w2n h<=w2n top.
Proof.
intros E H C8 C24 Wd End Nn ls Lt Run;pose proof(Yhub s1 hp R out records zones s h E H)as Hh;pose proof Yhuu as Lv.
destruct(YhuN(set_locals ls(dec_clock s))z tab h n st v(proj1 E)H(proj2 Hh)Lt C8 C24 ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(top& -> &Top&Gl&_&_&Kp).
destruct(Yhv0 s z _ _ _ h top E H Run Gl ltac:(lia)ltac:(intros a A;apply Kp;lia))as(Ez&Hz).
exists top;split;[reflexivity|split;[exact Ez|split;[exact Hz|split;nia]]].
Qed.
Lemma Yhv6(s z:state 64 F)p n esz h v ls:enc s ->Yn s h ->FLOOKUP ls(strlit "p")=Some(ValWord p) ->FLOOKUP ls(strlit "n")=Some(ValWord n) ->FLOOKUP ls(strlit "esz")=Some(ValWord esz) ->0<w2n esz<=64 ->((exists m,sortable s1 R out records zones p m/\w2n n*w2n esz<=m/\w2n p+m<=w2n hp) \/(w2n hp<=w2n p/\w2n p+w2n n*w2n esz<=w2n h)) ->evaluate(Yh guestFn_sort_elems,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->enc z/\Yn z h.
Proof.
intros E H Lp Ln Le Be Where Run;pose proof(Yhub s1 hp R out records zones s h E H)as Hh;pose proof Yhuu as Lv.
assert(End:w2n p+w2n n*w2n esz<=w2n h)by(destruct Where as[(m&_&A&B)|(_&B)];lia).
destruct(YhtX(set_locals ls(dec_clock s))z p n esz h v(proj1 E)H Lp Ln Le Be ltac:(nia)End(proj2 Hh)Run)as(Gl&Dm&Kp).
change(globals z=globals s)in Gl;change(memaddrs z=memaddrs s)in Dm.
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bm&_&_&_&Ck&_).
assert(Hz:Yn z h)by(unfold Yn;rewrite Gl;exact H).
split;[|exact Hz].
refine(YhuZ s1 hp R out records zones s z h E Ck Dm Bm _ Hz Hh _);[intros k _;rewrite Gl;reflexivity|].
intros a(A&Arr);apply Kp;split;[|lia].
destruct Where as[(m&Sm&A1&B1)|(B1&_)];[specialize(Arr p m Sm);lia|left;lia].
Qed.
Lemma Yhv7 s p q:enc s ->Q p q ->exists st n,Yl s(Yq q)8=Word st/\Yl s(Yq q)24=Word n/\32<=w2n st/\w2n n*w2n st+88<=w2n hp/\w2n n<=2952790016.
Proof.
intros E Hq;destruct(Yhui X s1 hp acc rows R out Q Rd q _(read_ready _ _ _ _ _(proj2(proj2 Rd))p q Hq))as(st&n&C8&C24&A&B&C&D).
assert(Aw:away s1 R out records zones(Yq q)88)by(refine(Yht1 X Y s1 hp acc rows R out Q parts records zones Rd Wc p q _ _ Hq _);left;split;reflexivity).
exists st,n;rewrite!(Yhtc s1 hp R out records zones s(Yq q)88 _ E Aw C)by lia;exact(conj C8(conj C24(conj A(conj B D)))).
Qed.
Lemma Yhv8 s p r:enc s ->rows p r ->exists st n,Yl s(Yq r)8=Word st/\Yl s(Yq r)24=Word n/\32<=w2n st/\w2n n*w2n st+88<=w2n hp/\w2n n<=2952790016.
Proof.
intros E Hq;destruct(proj1(proj1(proj1(proj1 Rd)))p r Hq)as(_&_&Rs&_);destruct(Yhui X s1 hp acc rows R out Q Rd r _ Rs)as(st&n&C8&C24&A&B&C&D).
assert(Aw:away s1 R out records zones(Yq r)88)by(refine(Yht2 X Y s1 hp acc rows R out Q parts records zones Rd Wc p r _ _ Hq _);left;split;reflexivity).
exists st,n;rewrite!(Yhtc s1 hp R out records zones s(Yq r)88 _ E Aw C)by lia;exact(conj C8(conj C24(conj A(conj B D)))).
Qed.
Lemma Yhv9 E x:List.In(x,Reads)E ->Calls E(strlit "htab_keys")[Var Local x]E(Some(Keys 32)).
Proof.
intros In s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho);destruct(Ho x _ In)as(xv&Lx& (p&q&Hq& ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx in Args;injection Args as<-.
enter M Look "htab_keys" [(strlit "t",One)](Yh guestFn_htab_keys)(Comb[One;One]).
destruct(Yhv7 s p q En Hq)as(st&n&C8&C24&A&B&C).
match type of Run with evaluate(_,set_locals ?l _)=_=>destruct(Yhv5 s z _ n st h v 32 En H C8 C24 A B C l eq_refl Run)as(top& -> &Ez&Hz&T1&T2)end.
split;[exact Ez|exists top;split;[exact Hz|split;[exact(Yhu4 s1 hp rows R Q records d0 E _ h _ T2 Ho)|]]].
exists h,n;split;[reflexivity|split;[exact(proj1(Yhub s1 hp R out records zones s h En H))|exact T1]].
Qed.
Lemma YhvA s:enc s ->exists n,Yl s acc 8=Word(n2w 24) /\Yl s acc 24=Word n/\w2n n*24+88<=w2n hp/\w2n n<=2952790016.
Proof.
intros E;pose proof(proj1(proj2 Rd))as(_&Base&AS);destruct(YKC _ _ _ _ _ AS)as(ks&ns&ord&half&At).
assert(Lim:w2n hp<=2952790016)by exact(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj1 Rd))))))))).
assert(Ly:exists n cap,YdQ s1 acc ks ns ord n 20 24 cap/\w2n ord+(cap+1)*8<=w2n hp).
{ destruct At as[(L&_&_&_&_&_&_&End&_)|(pos&next&_& (L&_) &_&_&_&_&_&_&End&_)].
- exists(n2w 0),(2*half);exact(conj L End).
- destruct L as(L&_);exists pos,(2*half);exact(conj L End). }
destruct Ly as(n&cap& ((A1&A2&A3) &L1&L2&L3&L4&_&S8&_&_&S24&_) &End).
assert(Aw:away s1 R out records zones acc 88).
{ refine(Yhsz X Y s1 hp acc rows R out Q parts records zones Rd Wc acc 88(or_introl _)).
refine(Yhst s1 hp acc parts _ _ _ ks ns ord half acc 88(proj1(proj2(proj2(proj2(proj2(proj1 Wc))))))At _);left;split;reflexivity. }
exists n;rewrite!(Yhtc s1 hp R out records zones s acc 88 _ E Aw ltac:(lia))by lia.
split;[exact(proj2 S8)|split;[exact(proj2 S24)|lia]].
Qed.
Lemma YhvB E:Calls E(strlit "htab_keys")[Var Global(strlit "bal_accounts")]E(Some(Keys 24)).
Proof.
intros s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho);pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite(Yhur X s1 hp acc rows R out Q records zones Rd s En)in Args;injection Args as<-.
enter M Look "htab_keys" [(strlit "t",One)](Yh guestFn_htab_keys)(Comb[One;One]).
destruct(YhvA s En)as(n&C8&C24&B&C).
match type of Run with evaluate(_,set_locals ?l _)=_=>destruct(Yhv5 s z acc n(n2w 24)h v 24 En H C8 C24 ltac:(reflexivity)B C l eq_refl Run)as(top& -> &Ez&Hz&T1&T2)end.
split;[exact Ez|exists top;split;[exact Hz|split;[exact(Yhu4 s1 hp rows R Q records d0 E _ h _ T2 Ho)|]]].
exists h,n;split;[reflexivity|split;[exact(proj1(Yhub s1 hp R out records zones s h En H))|exact T1]].
Qed.
Lemma YhvC(s:state 64 F)(p n esz:word 64)(kind tmp:panSem.v 64)b ls rt:mapped s ->lookup_code(code s)(strlit "sort_elems")[ValWord p;ValWord n;ValWord esz;kind;tmp]=Some(b,(ls,rt)) ->b=Yh guestFn_sort_elems/\FLOOKUP ls(strlit "p")=Some(ValWord p) /\FLOOKUP ls(strlit "n")=Some(ValWord n) /\FLOOKUP ls(strlit "esz")=Some(ValWord esz).
Proof.
intros M Look.
enter M Look "sort_elems" [(strlit "p",One);(strlit "n",One);(strlit "esz",One);(strlit "kind",One);(strlit "tmp",One)](Yh guestFn_sort_elems)One.
repeat split.
Qed.
Lemma YhvD(s:state 64 F)(a b e c d:exp 64)vs(p n w:word 64):eval s a=Some(ValWord p) ->eval s b=Some(ValWord n) ->eval s e=Some(ValWord w) ->extra.OPT_MMAP(eval s)[a;b;e;c;d]=Some vs ->exists k t,vs=[ValWord p;ValWord n;ValWord w;k;t].
Proof.
intros A B C Args;cbn[extra.OPT_MMAP]in Args;rewrite A,B,C in Args;destruct(eval s c)as[k|]in Args;[|discriminate Args];destruct(eval s d)as[t|]in Args;[|discriminate Args];injection Args as<-;exists k,t;reflexivity.
Qed.
  Lemma YhvE E l b n w c t:List.In(b,Dat l w)E ->List.In(n,Cnt l w)E ->Calls E(strlit "sort_elems")[Var Local b;Var Local n;panLang.Const(n2w w);c;t]E None.
Proof.
intros Ib In s vs p ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho).
destruct(Ho b _ Ib)as(bv&Lb& (lw&bw&Ll&Is& -> &C0));destruct(Ho n _ In)as(nv&Ln& (lw' &nw&Ll' &_& -> &C8)).
rewrite Ll in Ll';injection Ll' as<-.
destruct(Yhug X Y s1 hp acc rows R out Q parts records zones Rd Wc lw w Is)as(b' &c' &cap&D0&D8&Le&Wb&Srt&End).
rewrite C0 in D0;injection D0 as<-;rewrite C8 in D8;injection D8 as ->.
destruct(YhvD s(Var Local b)(Var Local n)(panLang.Const(n2w w))c t vs bw(n2w c')(n2w w)Lb Ln eq_refl Args)as(k&t' & ->).
destruct(YhvC s _ _ _ _ _ _ _ _(proj1 En)Look)as(-> &Lp' &Ln' &Le').
pose proof(Yhub s1 hp R out records zones s h En H)as Hh;rewrite Yhuu in Hh.
assert(Wv:w2n(n2w w:word 64)=w)by(apply YhuV;lia).
assert(Cv:w2n(n2w c':word 64)=c')by(apply YhuV;nia).
assert(Fit:w2n(n2w c':word 64)*w2n(n2w w:word 64)<=cap*w)by(rewrite Wv,Cv;nia).
destruct(Yhv6 s z bw(n2w c')(n2w w)h v ls En H Lp' Ln' Le' ltac:(lia)(or_introl(ex_intro _(cap*w)(conj Srt(conj Fit End))))Run)as(Ez&Hz).
split;[exact Ez|exists h;exact(conj Hz(conj Ho I))].
Qed.
Lemma YhvF(s:state 64 F)x(o n:word 64):FLOOKUP(locals s)x=Some(panSem.RStruct[ValWord o;ValWord n]) ->eval s(RField 0(Var Local x))=Some(ValWord o) /\eval s(RField 1(Var Local x))=Some(ValWord n).
Proof. intros L;cbn[eval];rewrite L;split;reflexivity. Qed.
  Lemma YhvG E x w c t:0<w<=64 ->List.In(x,Keys w)E ->Calls E(strlit "sort_elems")[RField 0(Var Local x);RField 1(Var Local x);panLang.Const(n2w w);c;t]E None.
Proof.
intros Bw Ix s vs p ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho).
destruct(Ho x _ Ix)as(xv&Lx& (o&n& -> &Lo&End));destruct(YhvF s x o n Lx)as(E0&E1).
destruct(YhvD s(RField 0(Var Local x))(RField 1(Var Local x))(panLang.Const(n2w w))c t vs o n(n2w w)E0 E1 eq_refl Args)as(k&t' & ->).
destruct(YhvC s _ _ _ _ _ _ _ _(proj1 En)Look)as(-> &Lp' &Ln' &Le').
assert(Wv:w2n(n2w w:word 64)=w)by(apply YhuV;lia).
rewrite<-Wv in End;destruct(Yhv6 s z o n(n2w w)h v ls En H Lp' Ln' Le' ltac:(lia)(or_intror(conj Lo End))Run)as(Ez&Hz).
split;[exact Ez|exists h;exact(conj Hz(conj Ho I))].
Qed.
Lemma YhvH E x y c t:List.In(x,Keys 32)E ->List.In(y,Under x)E ->Calls E(strlit "sort_elems")[RField 0(Var Local x);Var Local y;panLang.Const(n2w 32);c;t]E None.
Proof.
intros Ix Iy s vs p ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho).
destruct(Ho x _ Ix)as(xv&Lx& (o&n& -> &Lo&End));destruct(Ho y _ Iy)as(yv&Ly& (o' &n' &k&Lx' & -> &Kn)).
rewrite Lx in Lx';injection Lx' as<- <-;destruct(YhvF s x o n Lx)as(E0&_).
destruct(YhvD s(RField 0(Var Local x))(Var Local y)(panLang.Const(n2w 32))c t vs o k(n2w 32)E0 Ly eq_refl Args)as(k' &t' & ->).
destruct(YhvC s _ _ _ _ _ _ _ _(proj1 En)Look)as(-> &Lp' &Ln' &Le').
assert(End':w2n o+w2n k*w2n(n2w 32:word 64)<=w2n h)by(change(w2n(n2w 32:word 64))with 32;lia).
destruct(Yhv6 s z o k(n2w 32)h v ls En H Lp' Ln' Le' ltac:(change(w2n(n2w 32:word 64))with 32;lia)(or_intror(conj Lo End'))Run)as(Ez&Hz).
split;[exact Ez|exists h;exact(conj Hz(conj Ho I))].
Qed.
Lemma YhvI E x y:List.In(x,Stor)E ->Calls E(strlit "sorted_keys32")[Var Local x;Var Local y]E(Some(Keys 32)).
Proof.
intros In s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho);destruct(Ho x _ In)as(xv&Lx& (p&r&Hr& ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx in Args;destruct(FLOOKUP(locals s)y)as[tv|]in Args;[|discriminate Args];injection Args as<-.
enter M Look "sorted_keys32" [(strlit "t",One);(strlit "tmp",One)](Yh guestFn_sorted_keys32)(Comb[One;One]).
change(Yh guestFn_sorted_keys32)with(DecCall(strlit "k")(Comb[One;One])(strlit "htab_keys")[Var Local(strlit "t")] (Seq(panLang.Call(Some(None,None))(strlit "sort_elems")[RField 0(Var Local(strlit "k"));RField 1(Var Local(strlit "k"));panLang.Const(n2w 32);panLang.Const(n2w 2);Var Local(strlit "tmp")]) (panLang.Return(Var Local(strlit "k")))):prog 64)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs1&b1&l1&rt1&kv&z1&u1&Args1&Look1&Ks&Run1&Ef);clear Run.
set(s0:=set_locals _(dec_clock s))in*.
assert(E0:enc s0)by exact(YhtZ s1 hp R out records zones s s0 eq_refl eq_refl En).
pose proof(proj1 E0)as M0;change(Some[ValWord(Yq r)]=Some vs1)in Args1;injection Args1 as<-.
enter M0 Look1 "htab_keys" [(strlit "t",One)](Yh guestFn_htab_keys)(Comb[One;One]).
destruct(Yhv8 s0 p r E0 Hr)as(st&n&C8&C24&A&B&C).
match type of Ks with evaluate(_,set_locals ?l _)=_=>destruct(Yhv5 s0 z1 _ n st h kv 32 E0 H C8 C24 A B C l eq_refl Ks)as(top& -> &E1&H1&T1&T2)end.
set(s2:=set_var _ _ _)in Run1.
assert(E2:enc s2)by exact(YhtZ s1 hp R out records zones z1 s2 eq_refl eq_refl E1).
assert(Lk:FLOOKUP(locals s2)(strlit "k")=Some(panSem.RStruct[ValWord h;ValWord n]))by(unfold s2;looks;reflexivity).
lazymatch type of Run1 with evaluate(Seq ?a ?b,_)=_=>destruct(YaE a b _ _ _ eq_refl Run1)as(s3&Srt&Last)end;clear Run1.
destruct(Yhse _ _ _ _ Srt)as(vs2&b2&l2&rt2&sv&z2&Args2&Look2&_&Srun&_& ->).
destruct(YhvF s2 _ h n Lk)as(F0&F1).
destruct(YhvD s2(RField 0(Var Local(strlit "k")))(RField 1(Var Local(strlit "k")))(panLang.Const(n2w 32))_ _ vs2 h n(n2w 32)F0 F1 eq_refl Args2)as(k' &t' & ->).
destruct(YhvC s2 _ _ _ _ _ _ _ _(proj1 E2)Look2)as(-> &Lp' &Ln' &Le').
pose proof(Yhub s1 hp R out records zones s h En H)as Hh.
destruct(Yhv6 s2 z2 h n(n2w 32)top sv l2 E2 H1 Lp' Ln' Le' ltac:(change(w2n(n2w 32:word 64))with 32;lia)(or_intror(conj(proj1 Hh)T1))Srun)as(E3&H3).
pose proof(Yke _ _ _ _ Last)as Fr;pose proof(evaluate_invariants _ _ _ _ Last)as(_&_&_&_&_&_&Ck&_).
pose proof(Quj.YeLg _ _ _ _ Last)as Ev;change(FLOOKUP(locals s2)(strlit "k")=Some v)in Ev;rewrite Lk in Ev;injection Ev as<-.
assert(Eu:enc u1)by exact(YhtZ s1 hp R out records zones z2 u1 Ck Fr E3).
pose proof(f_equal(@globals _ _)Fr)as Gu;change(globals u1=globals z2)in Gu.
split;[exact(Yhu9 s1 hp R out records zones s0 u1 _ Eu)|exists top;split;[|split;[exact(Yhu4 s1 hp rows R Q records d0 E _ h _ T2 Ho)|]]].
- change(Yn u1 top);unfold Yn;rewrite Gu;exact H3.
- exists h,n;split;[reflexivity|split;[exact(proj1 Hh)|exact T1]].
Qed.
End Encoding.
End QcJA.
Module QcJB.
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
Import QN QT QU Qbb QfR Qae QaP QZ0.
Import alignment.
Import Qau Qa8.
Import QN QT QU QQ Qae Qab Qax Qgb Qi7 QJ QaP QZ0.
Import SourceSemantics.
Import extra.
Import Qi7.
Import Qh5 QaB Qa6 Qao Qgn QdL Qrl Q6M Q8y QXJ Qg7 QaBb QaT.
Import Qeg QmM Qhl Qgv Qj7 Qh7.
Import Base.
Import Qmk QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbL.
Import QaM QaH Qfv Qo3 QsC Qfy.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdB Qau QBR QAN QQ.
Import QcIz QcIv Qey QaB Qw6 QcIy.
Import QZ0.
Import QcJ3 QcJ4 QcJ6 QdO Qax.
Import QcJ7 Qab Qae.
Import QcJ9 Q2f Qi7.
Import QcJA Qnn.
Lemma word_assoc(a b c:word 64):(a+(b+c))%w=((a+b)+c)%w.
Proof. apply word_eq_w2n;rewrite !Yhss,N.Div0.add_mod_idemp_r,N.Div0.add_mod_idemp_l,N.add_assoc;reflexivity. Qed.
Lemma YhvJ {F}(s:state 64 F)(k:panSem.v 64)b ls rt:mapped s ->lookup_code(code s)(strlit "rlp_list_header_len")[k]=Some(b,(ls,rt)) ->exists w,k=ValWord w.
Proof.
intros M Look.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Sh in Look;[clear Look|discriminate Look].
destruct k as[[k]|ks|nm ks];[exists k;reflexivity| |].
all:apply andb_true_iff in Sh as(_&Sh);apply bool_decide_spec in Sh;inversion Sh;subst;repeat match goal with H:LIST_REL _(_::_)(_::_)|-_=>inversion H;clear H;subst end;cbn in*;discriminate.
Qed.
Definition stable hl(e:exp 64):=forall F(s s':state 64 F),(forall y,y<>hl ->FLOOKUP(locals s')y=FLOOKUP(locals s)y) ->eval s' e=eval s e.
Lemma YhvK hl x:x<>hl ->stable hl(Var Local x).
Proof. intros Ne F s s' L;cbn[eval];exact(L x Ne). Qed.
Lemma YhvL hl a b k:a<>hl ->b<>hl ->stable hl(Op asm.Sub[Var Local a;Op asm.Add[Var Local b;panLang.Const k]]).
Proof. intros A B F s s' L;cbn[eval extra.OPT_MMAP];rewrite(L a A),(L b B);reflexivity. Qed.
Lemma YhvM o es:wordy(Op o es).
Proof. intros F s v H;exact(op_word s o es v H). Qed.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzW).
Hypothesis Rd:Ypz X s1 hp acc rows R out Q.
Hypothesis Wc:Yz7 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Y8b s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Lemma YhvN(s z:state 64 F)ls b r h:enc s ->Yn s h ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->globals z=globals s -> (forall a,w2n a+8<=w2n hp ->memory z a=memory s a) ->enc z/\Yn z h.
Proof.
intros E H Run Gl Kp;destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_&_&_&Ck&_).
pose proof(Yhub s1 hp R out records zones s h E H)as Hh.
assert(Hz:Yn z h)by(unfold Yn;rewrite Gl;exact H).
split;[|exact Hz].
refine(YhuZ s1 hp R out records zones s z h E Ck Dm Bm _ Hz Hh _);[intros k _;rewrite Gl;reflexivity|intros a(A&_);exact(Kp a A)].
Qed.
Lemma YhvO E(s z:state 64 F)h h':Yn s h ->Yn z h' ->w2n h<=w2n h' ->enc z ->Sem E s ->Sem E(set_locals(locals s)z).
Proof.
intros H H' Le Ez(_&h0&H0&Ho);pose proof(Yhua s h h0 H H0)as Eh;subst h0.
split;[exact(YhtZ s1 hp R out records zones z(set_locals(locals s)z)eq_refl eq_refl Ez)|exists h';split;[exact H'|exact(Yhu4 s1 hp rows R Q records d0 E _ h h' Le Ho)]].
Qed.
  Definition moved hl q N rest:prog 64:=Seq(Call(Some(None,None))(strlit "memcpy")[Op asm.Add[Var Local q;Var Local hl];Op asm.Add[Var Local q;panLang.Const(n2w 9)];N]) (Seq(Call(Some(None,None))(strlit "rlp_encode_list_header")[Var Local q;N])rest).
Definition YhvP E hl q N rest E' (V:panSem.v 64->Prop):=forall(s t:state 64 F)r d w n,Sem(drop hl E)s ->Ya s q d ->Ya s hl w ->eval s N=Some(ValWord n) ->w2n hp<=w2n d ->w2n d+w2n w+w2n n<=heapEnd+31 ->evaluate(rest,s)=(r,t) ->(r=None ->Sem E' t) /\forall v,r=Some(panSem.Return v) ->enc t/\V v.
Lemma seq_split a b(s t:state 64 F)r:evaluate(Seq a b,s)=(r,t) ->ordinary_with_bytes a=true ->r=None \/(exists v,r=Some(panSem.Return v)) ->exists u,evaluate(a,s)=(None,u) /\evaluate(b,u)=(r,t).
Proof.
intros Run Ord Ok;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(a,s))as[[x|]u]eqn:Ra in Run;[|exists u;split;[exact Ra|exact Run]].
injection Run as<- <-;exfalso;destruct Ok as[Bad|(v&Bad)];[discriminate Bad|injection Bad as ->;exact(YfF a Ord _ _ _ Ra)].
Qed.
Lemma YhvQ E hl q c k N rest E' V(s t:state 64 F)r w n:List.In(q,c)(drop hl E) ->high c=Some k ->k<=4000 ->q<>hl ->YhvP E hl q N rest E' V ->Sem(drop hl E)s ->Ya s hl w ->w2n w<=9 ->eval s N=Some(ValWord n) ->(forall s':state 64 F,locals s'=locals s ->eval s' N=eval s N) ->r=None \/(exists v,r=Some(panSem.Return v)) ->evaluate(moved hl q N rest,s)=(r,t) ->(r=None ->Sem E' t) /\forall v,r=Some(panSem.Return v) ->enc t/\V v.
Proof.
intros Iq Hk K Ne Rest S Lw W9 En9 Stb Ok Run;pose proof Yhts as He.
destruct(high_value s1 hp rows R out Q records zones d0 _ s q c k S Iq Hk)as(d&Lq&Bd).
destruct(seq_split _ _ s t r Run eq_refl Ok)as(s2&Cp&Run1);destruct(seq_split _ _ s2 t r Run1 eq_refl Ok)as(s3&Hd&Run2);clear Run Run1.
destruct(Yhse _ _ _ _ Cp)as(vs&b&ls&rt&v1&z1&Args&Look&_&Body&_& ->).
pose proof(YhuR s(Var Local q)(Var Local hl)d w Lq Lw)as A1;pose proof(YhuQ s(Var Local q)(n2w 9)d Lq)as A2.
cbn[extra.OPT_MMAP]in Args;rewrite A1,A2,En9 in Args;injection Args as<-;pose proof S as(Es&h&H&Ho);pose proof(proj1 Es)as M.
enter M Look "memcpy" [(strlit "dst",One);(strlit "src",One);(strlit "n",One)](Yh guestFn_memcpy)One.
assert(Up:w2n(d+w)%w=w2n d+w2n w)by(apply YhuU;lia).
match type of Body with evaluate(_,?u)=_=>destruct(Yhtx u z1(d+w)%w n v1 M eq_refl eq_refl ltac:(unfold near;lia)Body)as(End&Gl&Kp)end.
destruct(YhvN s z1 _ _ _ h Es H Body Gl ltac:(intros a A;apply Kp;lia))as(E1&H1).
pose proof(YhvO _ s z1 h h H H1 ltac:(lia)E1 S)as S2;clear Body.
destruct(Yhse _ _ _ _ Hd)as(vs2&b2&ls2&rt2&v2&z2&Args&Look2&_&Body&_& ->).
pose proof(proj1 S2)as Es2;pose proof(proj1 Es2)as M2.
cbn[extra.OPT_MMAP]in Args;rewrite(Stb(set_locals(locals s)z1)eq_refl),En9 in Args;change(eval(set_locals(locals s)z1)(Var Local q))with(FLOOKUP(locals s)q)in Args;rewrite Lq in Args;injection Args as<-.
enter M2 Look2 "rlp_encode_list_header" [(strlit "dst",One);(strlit "payload_len",One)](Yh guestFn_rlp_encode_list_header)One.
match type of Body with evaluate(_,?u)=_=>destruct(Yhtv u z2 d n v2 M2 eq_refl eq_refl ltac:(unfold near;lia)Body)as(w2&_&_&_&In&Gl2&Kp2)end.
destruct(YhvN(set_locals(locals s)z1)z2 _ _ _ h Es2 H1 Body Gl2 ltac:(intros a A;apply Kp2;lia))as(E2&H2).
pose proof(YhvO _(set_locals(locals s)z1)z2 h h H1 H2 ltac:(lia)E2 S2)as S3.
refine(Rest _ t r d w n S3 Lq Lw _(proj1 Bd)_ Run2);[match goal with|-eval ?x N=_=>rewrite(Stb x eq_refl)end;exact En9|lia].
Qed.
Lemma YhvR E args:Calls E(strlit "rlp_list_header_len")args E None.
Proof.
apply Yhuk;intros s z vs b ls rt v M Look Run;rewrite(proj1 M)in Look.
exact(YbEQ YbER YbES(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)Run).
Qed.
Lemma YhvS E hl q c k N rest E' V:List.In(q,c)(drop hl E) ->high c=Some k ->k<=4000 ->q<>hl ->stable hl N ->YhvP E hl q N rest E' V ->Triple E(DecCall hl One(strlit "rlp_list_header_len")[N](moved hl q N rest))(drop hl E')V.
Proof.
intros Iq Hk K Ne St Rest s t r S Run.
assert(Go:forall vs b ls rt v z u r0,r0=None \/(exists v0,r0=Some(panSem.Return v0)) ->extra.OPT_MMAP(eval s)[N]=Some vs ->lookup_code(code s)(strlit "rlp_list_header_len")vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->evaluate(moved hl q N rest,set_var hl v(set_locals(locals s)z))=(r0,u) -> (r0=None ->Sem E' u) /\forall v0,r0=Some(panSem.Return v0) ->enc u/\V v0).
{ intros vs b ls rt v z u r0 Ok Args Look Body Sub.
destruct(YhvR E[N]s vs b ls rt v z S Args Look Body)as(Ez&h&H&Ho&_).
pose proof(YhuF s1 hp rows R out Q records zones d0 E s z hl v None h Ez H Ho I eq_refl)as S1;cbn[bind]in S1.
cbn[extra.OPT_MMAP]in Args;destruct(eval s N)as[x|]eqn:Ex in Args;[|discriminate Args];injection Args as<-.
pose proof(proj1(proj1 S))as M;destruct(YhvJ s x b ls rt M Look)as(n& ->).
enter M Look "rlp_list_header_len" [(strlit "payload_len",One)](Yh guestFn_rlp_list_header_len)One.
match type of Body with evaluate(_,?u0)=_=>destruct(Yhty u0 z n v M eq_refl Body)as(w& -> &W9)end.
refine(YhvQ E hl q c k N rest E' V _ u r0 w n Iq Hk K Ne Rest S1 _ W9 _ _ Ok Sub).
- unfold Ya;rewrite look;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)].
- rewrite<-Ex;apply St;intros y Ny;rewrite look;destruct(decide _)as[X0|_];[exfalso;exact(Ny(eq_sym X0))|reflexivity].
- intros s' L;apply St;intros y _;rewrite L;reflexivity. }
split.
- intros ->;destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call1&Sub& ->).
apply Yhu8;exact(proj1(Go vs b ls rt v z u None(or_introl eq_refl)Args Look Call1 Sub)eq_refl).
- intros w ->;destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call1&Sub& ->).
destruct(proj2(Go vs b ls rt v z u _(or_intror(ex_intro _ w eq_refl))Args Look Call1 Sub)w eq_refl)as(Eu&Vw).
split;[exact(Yhu9 s1 hp R out records zones s u hl Eu)|exact Vw].
Qed.
  Lemma YhvT(s:state 64 F)q hl N d w n:Ya s q d ->Ya s hl w ->eval s N=Some(ValWord n) ->w2n d+w2n w+w2n n<=heapEnd+31 ->exists e,eval s(Op asm.Add[Var Local q;Var Local hl;N])=Some(ValWord e) /\w2n e=w2n d+w2n w+w2n n.
Proof.
intros Q0 L En B;rewrite Yhts in B;exists((d+w)+n)%w;split.
- cbn[eval extra.OPT_MMAP];rewrite Q0,L,En;cbn;rewrite YhuP,word_assoc;reflexivity.
- rewrite !YhuU;rewrite ?YhuU;lia.
Qed.
Lemma YhvU E hl q N rest E' V:Triple((q,Hi 31)::drop q(drop hl E))rest E' V ->YhvP E hl q N(Seq(Assign Local q(Op asm.Add[Var Local q;Var Local hl;N]))rest)E' V.
Proof.
intros T s t r d w n S Lq Lw En Dh B Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Assign Local q _,s))as[[x|]u]eqn:Ra in Run.
{ injection Run as<- <-;split;[discriminate|intros v0 Bad;injection Bad as ->;exfalso;exact(YfF(Assign Local q _)eq_refl _ _ _ Ra)]. }
destruct(YER _ _ _ _ Ra)as(v&Ev& ->);destruct(YhvT s q hl N d w n Lq Lw En B)as(e&Ev' &We);rewrite Ev' in Ev;injection Ev as<-.
refine(T _ t r(Yhu6 s1 hp rows R out Q records zones d0 _ s q _(Hi 31)S eq_refl _)Run);intros h _;exists e;split;[reflexivity|lia].
Qed.
End Encoding.
End QcJB.
Module QcJC.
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
Import QN QT QU QaN Qa1 Qbb QfR QaZ QZ Qae QaP QZ0.
Import alignment.
Import Qau Qa8.
Import QN QT QU QZ QQ Qae Qab QaN Qa1 Qgb Qi7 QJ QaP QZ0.
Import SourceSemantics.
Import extra.
Import Qi7.
Import Qh5 QaB Qa6 Qao Qgn QdL Qrl Q6M Q8y QXJ Qg7 QaBb QaT.
Import Qeg QmM Qhl Qgv Qj7 Qh7.
Import Base.
Import Qmk QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbL.
Import QaM QaH Qfv Qo3 QsC Qfy.
Import QdM.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdB Qau QBR QAN QQ.
Import QcIz QcIv Qey QaB Qw6.
Import QcJ1 QZ0.
Import QcJ3 QcJ4 QcJ6 QdO.
Import QcJ7 Qab Qae.
Import QcJ9 Q2f Qi7.
Import QcJA.
Import QcJB QxX QIO QaN QdM QaNU Qey QcJ3.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzW).
Hypothesis Rd:Ypz X s1 hp acc rows R out Q.
Hypothesis Wc:Yz7 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Y8b s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Local Abbreviation Good E e c:=(forall(s:state 64 F)v h,Sem E s ->eval s e=Some v ->Yn s h ->Den(locals s)h c v).
Lemma d_plus E p c k j:List.In(p,c)E ->high c=Some k ->k<=?4096=true ->j<=?4096=true ->Good E(Op asm.Add[Var Local p;panLang.Const(n2w j)])(Hi(k+j)).
Proof.
intros In Hk K J s v h S Ev _;apply N.leb_le in K,J;destruct(high_value s1 hp rows R out Q records zones d0 E s p c k S In Hk)as(d&Lp&Bd);pose proof Yhts as He.
rewrite(YhuQ s(Var Local p)(n2w j)d Lp)in Ev;injection Ev as<-;exists(d+n2w j)%w;split;[reflexivity|].
assert(Jv:w2n(n2w j:word 64)=j)by(apply YhuV;lia);rewrite YhuU;lia.
Qed.
Lemma d_step E p c k w:List.In(p,c)E ->high c=Some k ->List.In(w,Step p)E ->Good E(Op asm.Add[Var Local p;Var Local w])(Hi 31).
Proof.
intros In Hk Iw s v h S Ev _;destruct(Yhuc s1 hp rows R out Q records zones d0 E s w _ S Iw)as(wv&h' &Lw&_& (d&x&Lp& -> &A&B));pose proof Yhts as He.
rewrite(YhuR s(Var Local p)(Var Local w)d x Lp Lw)in Ev;injection Ev as<-;exists(d+x)%w;split;[reflexivity|rewrite YhuU;lia].
Qed.
Lemma YhvV E ad off(s:state 64 F)v:List.In(ad,Acct)E ->off+8<=40 ->Sem E s ->eval s(panLang.Load One(Op asm.Add[Var Local ad;panLang.Const(n2w off)]))=Some v ->exists d,Account d/\v=Val(Yl s1 d off).
Proof.
intros In Off S Ev;destruct(Yhuc s1 hp rows R out Q records zones d0 E s ad _ S In)as(av&h&La&_& (d& -> & [->|A]));pose proof(proj1 S)as En.
- exfalso;exact(Yhsr s ad off v(proj1 En)La ltac:(lia)Ev).
- exists d;split;[exact A|];rewrite<-(record_words X Y s1 hp acc rows R out Q parts records zones Rd Wc d s off En(proj1 A)Off);exact(YhuT s ad off d v La Ev).
Qed.
Lemma d_stor E ad:List.In(ad,Acct)E ->Good E(panLang.Load One(Op asm.Add[Var Local ad;panLang.Const(n2w 0)]))Stor.
Proof.
intros In s v h S Ev _;destruct(YhvV E ad 0 s v In ltac:(lia)S Ev)as(d& (_& (r&Hr) &_) & ->);exists d,r;split;[exact Hr|rewrite(Yhud X s1 hp acc rows R out Q Rd d r Hr);reflexivity].
Qed.
Lemma YhvW E ad:List.In(ad,Acct)E ->Good E(panLang.Load One(Op asm.Add[Var Local ad;panLang.Const(n2w 8)]))Reads.
Proof.
intros In s v h S Ev _;destruct(YhvV E ad 8 s v In ltac:(lia)S Ev)as(d& (_&_&q&Hq) & ->);exists d,q;split;[exact Hq|].
unfold Yl;rewrite(proj1(read_named _ _ _ _ _(proj2(proj2 Rd))d q Hq));reflexivity.
Qed.
Lemma d_list E ad kind:List.In(ad,Acct)E ->Good E(panLang.Load One(Op asm.Add[Var Local ad;panLang.Const(n2w(Yvg kind))]))(Lst(Yuu kind)).
Proof.
intros In s v h S Ev _;destruct(YhvV E ad(Yvg kind)s v In ltac:(destruct kind;cbn;lia)S Ev)as(d& (Rc&_) & ->).
pose proof(proj2(proj2(proj2(proj2(proj2(proj1 Wc))))))as Al.
destruct(catalog_lists _ _ _ _ _ Al d Rc kind)as(l&b&n&cap&Cell&_).
exists l;split;[rewrite Cell;reflexivity|right;left;exists d,kind;exact(conj Rc(conj Cell eq_refl))].
Qed.
Lemma d_got E m:List.In(m,Got)E ->Good E(RField 1(Var Local m))(Lst 40).
Proof.
intros In s v h S Ev _;destruct(Yhuc s1 hp rows R out Q records zones d0 E s m _ S In)as(mv&h' &Lm&_& (f&l& -> &A)).
cbn[eval]in Ev;rewrite Lm in Ev;injection Ev as<-;exists l;split;[reflexivity|destruct A as[A|A];[left;exact A|right;right;exact(conj A eq_refl)]].
Qed.
Lemma YhvX E l w off(s:state 64 F)v:List.In(l,Lst w)E ->off+8<=24 ->Sem E s ->eval s(panLang.Load One(Op asm.Add[Var Local l;panLang.Const(n2w off)]))=Some v ->exists d,FLOOKUP(locals s)l=Some(ValWord d) /\Islist w d/\v=Val(Yl s1 d off).
Proof.
intros In Off S Ev;destruct(Yhuc s1 hp rows R out Q records zones d0 E s l _ S In)as(av&h&La&_& (d& -> & [->|A]));pose proof(proj1 S)as En.
- exfalso;exact(Yhsr s l off v(proj1 En)La ltac:(lia)Ev).
- exists d;split;[exact La|split;[exact A|]];rewrite<-(Yhuf X Y s1 hp acc rows R out Q parts records zones Rd Wc s d w off En A Off);exact(YhuT s l off d v La Ev).
Qed.
Lemma d_dat E l w:List.In(l,Lst w)E ->Good E(panLang.Load One(Op asm.Add[Var Local l;panLang.Const(n2w 0)]))(Dat l w).
Proof.
intros In s v h S Ev _;destruct(YhvX E l w 0 s v In ltac:(lia)S Ev)as(d&Ld&Is& ->);destruct(Yhug X Y s1 hp acc rows R out Q parts records zones Rd Wc d w Is)as(b&c&cap&C0&_).
exists d,b;rewrite C0;exact(conj Ld(conj Is(conj eq_refl eq_refl))).
Qed.
Lemma d_cnt E l w:List.In(l,Lst w)E ->Good E(panLang.Load One(Op asm.Add[Var Local l;panLang.Const(n2w 8)]))(Cnt l w).
Proof.
intros In s v h S Ev _;destruct(YhvX E l w 8 s v In ltac:(lia)S Ev)as(d&Ld&Is& ->);destruct(Yhug X Y s1 hp acc rows R out Q parts records zones Rd Wc d w Is)as(b&c&cap&_&C8&_).
exists d,(n2w c);rewrite C8;exact(conj Ld(conj Is(conj eq_refl eq_refl))).
Qed.
Lemma t_loop E I g p J rest E' V:withinb I E=true ->ordinary_with_bytes p=true ->ordinary_with_bytes(While g p)=true ->Triple I p J V ->withinb I J=true ->Triple I rest E' V ->Triple E(Seq(While g p)rest)E' V.
Proof.
intros A Op Ow Tp B Tr s t r S Run.
assert(Lp:Triple I(While g p)I V).
{ apply(YhuB s1 hp rows R out Q records zones d0 I g p V Op Ow);intros a z r0 Sa Ra;destruct(Tp a z r0 Sa Ra)as(N&Rt).
split;[intros Z;exact(YhuD s1 hp rows R out Q records zones d0 I J z B(N Z))|exact Rt]. }
exact(t_seq s1 hp rows R out Q records zones d0 I _ I rest E' V Lp Tr s t r(YhuD s1 hp rows R out Q records zones d0 I E s A S)Run).
Qed.
  Definition YhvY:exp 64:=Cmp Less(Var Local(strlit "i"))(RField 1(Var Local(strlit "rk"))).
Definition key_at x:exp 64:=Op asm.Add[RField 0(Var Local(strlit "rk"));Panop Mul[Var Local(strlit x);panLang.Const(n2w 32)]].
Definition YhvZ:prog 64:=Seq(Store(key_at "kept")(panLang.Load(Comb[One;One;One;One])(key_at "i"))) (Assign Local(strlit "kept")(Op asm.Add[Var Local(strlit "kept");panLang.Const(n2w 1)])).
Definition Yhva:prog 64:=DecCall(strlit "hasw")One(strlit "htab_has")[Var Local(strlit "sc");key_at "i"] (Seq(If(Cmp Equal(Var Local(strlit "hasw"))(panLang.Const(n2w 0)))YhvZ panLang.Skip) (Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)]))).
Definition counting I(s:state 64 F):=Sem I s/\exists o n k i,FLOOKUP(locals s)(strlit "rk")=Some(panSem.RStruct[ValWord o;ValWord n]) /\Ya s(strlit "kept")k/\Ya s(strlit "i")i/\ w2n k<=w2n i/\w2n i<=w2n n.
Lemma keys_here I(s:state 64 F)o n:List.In(strlit "rk",Keys 32)I ->Sem I s ->FLOOKUP(locals s)(strlit "rk")=Some(panSem.RStruct[ValWord o;ValWord n]) ->exists h,Yn s h/\w2n hp<=w2n h<=2952790016/\w2n hp<=w2n o/\w2n o+w2n n*32<=w2n h.
Proof.
intros In(E&h&H&Ho)L;destruct(Ho _ _ In)as(v&Lv& (o' &n' & -> &A&B));rewrite L in Lv;injection Lv as<- <-.
pose proof(Yhub s1 hp R out records zones s h E H)as Hh;rewrite Yhuu in Hh;exists h;exact(conj H(conj Hh(conj A B))).
Qed.
Lemma Yhvb(s:state 64 F)x o n k:FLOOKUP(locals s)(strlit "rk")=Some(panSem.RStruct[ValWord o;ValWord n]) ->Ya s(strlit x)k ->w2n o+w2n k*32<18446744073709551616 ->exists a,eval s(key_at x)=Some(ValWord a) /\w2n a=w2n o+w2n k*32.
Proof.
intros L K B;exists(o+k*n2w 32)%w.
assert(M:w2n(k*n2w 32)%w=w2n k*32)by(rewrite YfBY;change(w2n(n2w 32:word 64))with 32;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
split;[|rewrite YhuU;lia].
apply YhuR;[cbn[eval];rewrite L;reflexivity|cbn[eval extra.OPT_MMAP];rewrite K;reflexivity].
Qed.
Lemma kept_moves I(s t:state 64 F)o n k i:List.In(strlit "rk",Keys 32)I ->drop(strlit "kept")I=I ->Sem I s ->FLOOKUP(locals s)(strlit "rk")=Some(panSem.RStruct[ValWord o;ValWord n]) ->Ya s(strlit "kept")k ->Ya s(strlit "i")i ->w2n k<=w2n i ->w2n i<w2n n ->evaluate(YhvZ,s)=(None,t) ->Sem I t/\FLOOKUP(locals t)(strlit "rk")=Some(panSem.RStruct[ValWord o;ValWord n]) /\Ya t(strlit "i")i/\ exists k',Ya t(strlit "kept")k' /\w2n k'<=w2n i+1.
Proof.
intros Ik Dk S Lr Lk Li Ki Lt Run;destruct(keys_here I s o n Ik S Lr)as(h&H&Hh&Lo&End);pose proof(proj1 S)as Es.
destruct(seq_none _ _ _ _ Run)as(a&St&As).
destruct(Yhvb s "kept" o n k Lr Lk ltac:(lia))as(d&Ed&Vd).
destruct(YNp _ _ s a None d 32 Ed ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Ev;pose proof(YcS8 s(key_at "i")v Ev);lia)St)as(Gl&Kp).
pose proof(Ybm s a _ _ St)as(La&_).
destruct(evaluate_invariants _ _ _ _ St)as(Dm&_&Bm&_&_&_&Ck&_).
assert(Ha:Yn a h)by(unfold Yn;rewrite Gl;exact H).
assert(Ea:enc a).
{ refine(YhuZ s1 hp R out records zones s a h Es Ck Dm Bm _ Ha _ _);[intros q _;rewrite Gl;reflexivity|rewrite Yhuu;lia|].
intros x(A&_);apply Kp;left;lia. }
assert(Sa:Sem I a).
{ split;[exact Ea|exists h;split;[exact Ha|]];destruct S as(_&h0&H0&Ho);pose proof(Yhua s h h0 H H0)as Eh;subst h0;rewrite La;exact Ho. }
destruct(YER _ _ _ _ As)as(v&Ev& ->).
pose proof(Yhu7 s1 hp rows R out Q records zones d0 I a(strlit "kept")v Sa)as St1;rewrite Dk in St1;split;[exact St1|].
assert(Lka:eval a(Var Local(strlit "kept"))=Some(ValWord k))by(cbn[eval];rewrite La;exact Lk).
rewrite(YhuQ a _(n2w 1)k Lka)in Ev;injection Ev as<-.
unfold Ya;looks;rewrite La.
split;[exact Lr|split;[exact Li|exists(k+n2w 1)%w;split;[reflexivity|]]].
rewrite YhuU;change(w2n(n2w 1:word 64))with 1;lia.
Qed.
Lemma Yhvc I(s t:state 64 F)w:List.In(strlit "rk",Keys 32)I ->drop(strlit "kept")I=I ->drop(strlit "i")I=I ->drop(strlit "hasw")I=I ->counting I s ->eval s YhvY=Some(ValWord w) ->w<>n2w 0 ->evaluate(Yhva,s)=(None,t) ->counting I t.
Proof.
intros Ik Dk Di Dh(S&o&n&k&i&Lr&Lk&Li&Ki&In0)G Ne Run.
destruct(keys_here I s o n Ik S Lr)as(h&H&Hh&Lo&End).
assert(Lt:w2n i<w2n n).
{ destruct(less_true s _ _ w G Ne)as(va&vb&Ea&Eb&Lt);cbn[eval]in Ea,Eb;unfold Ya in Li;rewrite Li in Ea;rewrite Lr in Eb;injection Ea as<-;cbn in Eb;injection Eb as<-.
rewrite small_less in Lt by lia;apply N.ltb_lt in Lt;exact Lt. }
destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call1&Sub& ->).
destruct(Yhuo s1 hp rows R out Q records zones d0 I _ s vs b ls rt v z S Args Look Call1)as(Ez&h1&H1&Ho1&_).
pose proof(YhuF s1 hp rows R out Q records zones d0 I s z(strlit "hasw")v None h1 Ez H1 Ho1 Logic.I eq_refl)as S1;cbn[bind]in S1;rewrite Dh in S1.
set(sa:=set_var _ _ _)in*.
assert(La:FLOOKUP(locals sa)(strlit "rk")=Some(panSem.RStruct[ValWord o;ValWord n]) /\Ya sa(strlit "kept")k/\Ya sa(strlit "i")i)by(unfold sa,Ya;looks;exact(conj Lr(conj Lk Li))).
destruct La as(Lr1&Lk1&Li1);clearbody sa;clear Call1.
destruct(seq_none _ _ _ _ Sub)as(m&Cond&Inc).
assert(Mid:Sem I m/\FLOOKUP(locals m)(strlit "rk")=Some(panSem.RStruct[ValWord o;ValWord n]) /\Ya m(strlit "i")i/\exists k',Ya m(strlit "kept")k' /\w2n k'<=w2n i+1).
{ destruct(YdO2 _ _ _ _ Cond)as(gv&_& [(_&Mv)|(_& ->)]).
- exact(kept_moves I sa m o n k i Ik Dk S1 Lr1 Lk1 Li1 Ki Lt Mv).
- split;[exact S1|split;[exact Lr1|split;[exact Li1|exists k;split;[exact Lk1|lia]]]]. }
destruct Mid as(Sm&Lrm&Lim&k' &Lkm&Kb).
destruct(YER _ _ _ _ Inc)as(iv&Ev& ->).
assert(Lia:eval m(Var Local(strlit "i"))=Some(ValWord i))by exact Lim.
rewrite(YhuQ m _(n2w 1)i Lia)in Ev;injection Ev as<-.
pose proof(Yhu7 s1 hp rows R out Q records zones d0 I m(strlit "i")(ValWord(i+n2w 1)%w)Sm)as S2;rewrite Di in S2.
split;[pose proof(Yhu8 s1 hp rows R out Q records zones d0 I s _(strlit "hasw")S2)as S3;rewrite Dh in S3;exact S3|].
exists o,n,k',(i+n2w 1)%w;unfold Ya;rewrite !YhtJ by discriminate;looks.
split;[exact Lrm|split;[exact Lkm|split;[reflexivity|rewrite YhuU;change(w2n(n2w 1:word 64))with 1;lia]]].
Qed.
Lemma t_kept E I rest E' V:withinb I E=true ->List.In(strlit "rk",Keys 32)I ->drop(strlit "kept")I=I ->drop(strlit "i")I=I ->drop(strlit "hasw")I=I ->Triple((strlit "kept",Under(strlit "rk"))::I)rest E' V ->Triple E(Dec(strlit "kept")One(panLang.Const(n2w 0))(Seq(Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While YhvY Yhva)rest)))(drop(strlit "kept")E')V.
Proof.
intros Wi Ik Dk Di Dh Tr s t r S0 Run;pose proof(YhuD s1 hp rows R out Q records zones d0 I E s Wi S0)as S.
assert(Go:forall u r0,r0=None \/(exists v0,r0=Some(panSem.Return v0)) ->evaluate(Seq(Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While YhvY Yhva)rest),set_var(strlit "kept")(ValWord(n2w 0))s)=(r0,u) -> (r0=None ->Sem E' u) /\forall v0,r0=Some(panSem.Return v0) ->enc u/\V v0).
{ intros u r0 Ok Sub.
destruct(seq_split _ _ _ u r0 Sub eq_refl Ok)as(a&Ia&Sub1);destruct(seq_split _ _ _ u r0 Sub1 eq_refl Ok)as(e&Lp&Sub2).
destruct(YER _ _ _ _ Ia)as(v&Ev& ->);cbn[eval]in Ev;injection Ev as<-.
pose proof(Yhu7 s1 hp rows R out Q records zones d0 I s(strlit "kept")(ValWord(n2w 0))S)as S1;rewrite Dk in S1.
pose proof(Yhu7 s1 hp rows R out Q records zones d0 I _(strlit "i")(ValWord(n2w 0))S1)as S2;rewrite Di in S2.
destruct(Yhuc s1 hp rows R out Q records zones d0 I s _ _ S Ik)as(kv&h&Lr&_& (o&n& -> &_)).
assert(C0:counting I(set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "kept")(ValWord(n2w 0))s))).
{ split;[exact S2|exists o,n,(n2w 0),(n2w 0);unfold Ya;looks;split;[exact Lr|split;[reflexivity|split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]]]]. }
destruct(Yht4(counting I)YhvY Yhva eq_refl ltac:(intros x(Sx&Rx);split;[exact(Yhu5 s1 hp rows R out Q records zones d0 I x(dec_clock x)eq_refl eq_refl eq_refl Sx)|exact Rx])ltac:(intros x;reflexivity)ltac:(intros x y w Cx Gx Nx Rx;exact(Yhvc I x y w Ik Dk Di Dh Cx Gx Nx Rx))_ e C0 Lp)as((Se&o' &n' &k&i&Lr' &Lk&Li&A&B) &_).
refine(Tr e u r0 _ Sub2);destruct Se as(Ee&h' &H' &Ho);split;[exact Ee|exists h';split;[exact H'|]].
refine(holds_cons s1 hp rows R Q records d0 I _ h' _ _(ValWord k)Lk _ Ho);exists o',n',k;split;[exact Lr'|split;[reflexivity|lia]]. }
split.
- intros ->;destruct(YdW _ _ _ _ _ _ Run)as(v&u&Ev&Sub& ->);cbn[eval]in Ev;injection Ev as<-.
apply Yhu8;exact(proj1(Go u None(or_introl eq_refl)Sub)eq_refl).
- intros w ->;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Ev&Sub& ->);cbn[eval]in Ev;injection Ev as<-.
destruct(proj2(Go u _(or_intror(ex_intro _ w eq_refl))Sub)w eq_refl)as(Eu&Vw).
split;[exact(Yhu9 s1 hp R out records zones s u(strlit "kept")Eu)|exact Vw].
Qed.
End Encoding.
End QcJC.
Module QcJD.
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
Import QN QT QU Qbb QfR QaZ QaP QZ0.
Import alignment.
Import Qau Qa8.
Import QN QT QU QQ Qab Qgb Qi7 QJ QaP QZ0.
Import SourceSemantics.
Import extra.
Import Qi7.
Import Qh5 Qa6 Qao Qgn QdL Qrl Q6M Q8y QXJ Qg7 QaBb QaT.
Import Qeg QmM Qhl Qgv Qj7 Qh7.
Import Base.
Import Qmk QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbL Quj.
Import QaM QaH Qfv Qo3 QsC Qfy.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdB Qau QBR QAN QQ.
Import QcIz QcIv Qw6.
Import Quj QZ0.
Import QcJ3 QcJ4 QcJ6.
Import QcJ7 Qab.
Import QcJ9 Q2f Qi7.
Import QcJA.
Import QcJB QcJC.
Ltac member:=apply Yhu1;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzW).
Hypothesis Rd:Ypz X s1 hp acc rows R out Q.
Hypothesis Wc:Yz7 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Y8b s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Definition fits(v:panSem.v 64):=exists w,v=ValWord w/\w2n d0+w2n w<=heapEnd+31.
Lemma t_fits E hl n E':List.In(strlit "dst",Dst)(drop hl E) ->YhvP s1 hp rows R out Q records zones d0 E hl(strlit "dst")(Var Local n)(panLang.Return(Op asm.Add[Var Local hl;Var Local n]))E' fits.
Proof.
intros In s t r d w m S Ld Lw Ln Dh B Run;pose proof Yhts as He.
destruct(Yhuc s1 hp rows R out Q records zones d0 _ s _ _ S In)as(dv&h&Ld' &_& (-> &_));unfold Ya in Ld;rewrite Ld in Ld';injection Ld' as ->.
destruct(YhuC s1 hp rows R out Q records zones d0(drop hl E)_ E'(fun _=>True)(fun _ _ _ _=>I)s t r S Run)as(N&Rt).
split;[exact N|intros v Rv;split;[exact(proj1(Rt v Rv))|]];subst r.
pose proof(Quj.YeLg _ _ _ _ Run)as Ev;rewrite(YhuR s(Var Local hl)(Var Local n)w m Lw Ln)in Ev;injection Ev as<-.
exists(w+m)%w;split;[reflexivity|rewrite YhuU;lia].
Qed.
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(YhuG s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac Ygw:=eapply(Yhux s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply YhuX].
Local Ltac u256_at:=eapply(Yhuz s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(YhvS s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply YhvL;discriminate|eapply(YhvU s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac YGP:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac list_field k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply YhvE;known).
Local Ltac add_step:=add_width.
  Definition base:env:=[(strlit "dst",Dst);(strlit "ad",Acct);(strlit "p",Hi 31);(strlit "mark",Mark)].
Definition with_q:env:=(strlit "q",Hi 40)::base.
Lemma Yhvd:exists E',Triple[(strlit "dst",Dst);(strlit "ad",Acct)](Yh guestFn_bal_encode_account)E' fits.
Proof.
bodies guestFn_bal_encode_account;eexists.
dec plus_nine.
bind_with ltac:(eapply(Yhuy s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply YhuY]).
add_width.
bind_with ltac:(apply(Yhv1 s1 hp rows R out Q records zones d0)).
dec ltac:(eapply d_stor;known).
bind_with ltac:(eapply YhvI;known).
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::with_q).
{   dec0.
bind_with ltac:(eapply Yhuq;known).
dec ltac:(eapply d_got;known).
cnt.
dat.
sort_list.
dec plus_nine.
bind_with ltac:(apply Yhul).
put_with u256_at.
add_width.
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::(strlit "r",Hi 31)::(strlit "cs",Hi 40)::with_q).
{ dec0. dec plus_nine. put_with Ygw. add_width. put_with u256_at. add_width. close. YGP. }
{ inside. }
close. close. YGP. }
{ inside. }
close.
dec ltac:(eapply YhvW;known).
bind_with ltac:(eapply Yhv9;known).
eapply(t_kept s1 hp rows R out Q records zones d0 _((strlit "rk",Keys 32)::base));[inside|member|inside|inside|inside|tidy].
seq ltac:(eapply t_call;eapply YhvH;known).
set_nine. set0.
loop with_q.
{ bind_with ltac:(apply Yhul). put_with u256_at. add_width. YGP. }
{ inside. }
close.
list_field BalanceList. cnt. dat. sort_list. set_nine. set0.
loop with_q.
{ dec0. dec plus_nine. put_with Ygw. add_width. put_with u256_at. add_width. close. YGP. }
{ inside. }
close.
list_field NonceList. cnt. dat. sort_list. set_nine. set0.
loop with_q.
{ dec0. dec plus_nine. put_with Ygw. add_width. put_with Ygw. add_width. close. YGP. }
{ inside. }
close.
list_field CodeList. cnt. dat. sort_list. set_nine. set0.
loop with_q.
{ dec0. dec plus_nine. put_with Ygw. add_width.
put_with ltac:(eapply(Yhuy s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply YhuX]).
add_width. close. YGP. }
{ inside. }
close.
seq ltac:(eapply t_call;eapply Yhv3;known).
dec0.
eapply(YhvS s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply YhvK;discriminate|].
apply(t_fits _ _ _[]);member.
Qed.
End Encoding.
End QcJD.
Module QcJE.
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
Import QN QT Qbb QfR QaZ Qae QaP QZ0.
Import alignment.
Import Qau Qa8.
Import QN QT QQ Qae Qab Qgb Qi7 QJ QaP QZ0.
Import SourceSemantics.
Import extra.
Import Qi7.
Import Qh5 Qa6 Qao Qgn QdL Qrl Q6M Q8y QXJ Qg7 QaBb QaT.
Import Qeg QmM Qhl Qgv Qj7 Qh7.
Import Base.
Import Qmk QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import Qak QbL.
Import QaM QaH Qfv Qo3 QsC Qfy.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdB Qau QBR QAN QQ.
Import QcIz QcIv Qw6.
Import QZ0.
Import QcJ3 QcJ4 QcJ6.
Import QcJ7 Qab Qae.
Import QcJ9 Q2f Qi7.
Import QcJA.
Import QcJB QcJC.
Import QcJD Qcv QT.
Definition access_tail:prog 64:=ltac:(let b:=eval hnf in(Yh guestFn_build_block_access_list_rlp)in lazymatch b with Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(Seq _ ?t)))))))=>exact t end).
Lemma encode_args {F}(s:state 64 F)(a b c d:panSem.v 64)p ls rt:mapped s ->lookup_code(code s)(strlit "bal_encode_account")[a;b;c;d]=Some(p,(ls,rt)) ->p=Yh guestFn_bal_encode_account/\FLOOKUP ls(strlit "dst")=Some a/\FLOOKUP ls(strlit "ad")=Some c.
Proof.
intros M Look.
enter M Look "bal_encode_account" [(strlit "dst",One);(strlit "addr",One);(strlit "ad",One);(strlit "tmp",One)](Yh guestFn_bal_encode_account)One.
repeat split.
Qed.
Lemma Yhve {F}(s:state 64 F)(a k:panSem.v 64)p ls rt:mapped s ->lookup_code(code s)(strlit "rlp_encode_list_header")[a;k]=Some(p,(ls,rt)) ->p=Yh guestFn_rlp_encode_list_header/\FLOOKUP ls(strlit "dst")=Some a/\exists w,FLOOKUP ls(strlit "payload_len")=Some(ValWord w).
Proof.
intros M Look.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->;split;[reflexivity|].
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- _|discriminate Look].
split;[reflexivity|destruct k as[[k]|ks|nm ks];[exists k;reflexivity| |]].
all:exfalso;apply andb_true_iff in Sh as(_&Sh);apply bool_decide_spec in Sh;inversion Sh;subst;repeat match goal with H:LIST_REL _(_::_)(_::_)|-_=>inversion H;clear H;subst end;cbn in*;discriminate.
Qed.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzW).
Hypothesis Rd:Ypz X s1 hp acc rows R out Q.
Hypothesis Wc:Yz7 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Y8b s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Lemma Yhvf E args e:args=[e] ->Calls E(strlit "rlp_list_header_len")args E(Some Small).
Proof.
intros ->s vs b ls rt v z S Args Look Body.
destruct(YhvR s1 hp rows R out Q records zones d0 E[e]s vs b ls rt v z S Args Look Body)as(Ez&h&H&Ho&_).
split;[exact Ez|exists h;split;[exact H|split;[exact Ho|]]].
cbn[extra.OPT_MMAP]in Args;destruct(eval s e)as[x|]in Args;[|discriminate Args];injection Args as<-.
pose proof(proj1(proj1 S))as M;destruct(YhvJ s x b ls rt M Look)as(n& ->).
enter M Look "rlp_list_header_len" [(strlit "payload_len",One)](Yh guestFn_rlp_list_header_len)One.
match type of Body with evaluate(_,?u0)=_=>destruct(Yhty u0 z n v M eq_refl Body)as(w& -> &W9)end.
exists w;exact(conj eq_refl W9).
Qed.
Lemma Yhvg E p c k e:List.In(p,c)E ->high c=Some k ->k<=4096 ->Calls E(strlit "rlp_encode_list_header")[Var Local p;e]E(Some(Step p)).
Proof.
intros In Hk K;refine(put_call s1 hp rows R out Q records zones d0 E p c k _ _ In Hk K _);intros s z vs b ls rt v d h es M H Hl Nr ->Es Look Run.
cbn[extra.OPT_MMAP]in Es;destruct(eval s e)as[x|]in Es;[|discriminate Es];injection Es as<-.
destruct(Yhve s _ _ _ _ _ M Look)as(-> &Ld&w&Lw).
exact(Yhuw s z _ d h v(Yhtv(set_locals ls(dec_clock s))z d w v M Ld Lw Nr Run)).
Qed.
  Lemma Yhvh E p k a m t:List.In(p,Hi k)E ->k<=64 ->List.In(m,GotAcct)E ->Calls E(strlit "bal_encode_account")[Var Local p;a;RField 1(Var Local m);t]E(Some(Step p)).
Proof.
intros Ip K Im s vs b ls rt v z S Args Look Run;pose proof S as(En&h&H&Ho).
destruct(Ho p _ Ip)as(pv&Lp& (d& -> &Bd));destruct(Ho m _ Im)as(mv&Lm& (f&l& -> &Al)).
assert(E0:eval s(Var Local p)=Some(ValWord d))by exact Lp.
assert(E2:eval s(RField 1(Var Local m))=Some(ValWord l))by(cbn[eval];rewrite Lm;reflexivity).
cbn[extra.OPT_MMAP]in Args;rewrite E0,E2 in Args;destruct(eval s a)as[av|]in Args;[|discriminate Args];destruct(eval s t)as[tv|]in Args;[|discriminate Args];injection Args as<-.
destruct(encode_args s _ _ _ _ _ _ _(proj1 En)Look)as(-> &Ld&La).
pose proof(Yhub s1 hp R out records zones s h En H)as Hh.
destruct(Yhvd X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d)as(E' &T).
assert(S0:sem s1 hp rows R out Q records zones d[(strlit "dst",Dst);(strlit "ad",Acct)](set_locals ls(dec_clock s))).
{ split;[exact(YhtZ s1 hp R out records zones s(set_locals ls(dec_clock s))eq_refl eq_refl En)|exists h;split;[exact H|]].
intros x c[Hd|[Hd|[]]];injection Hd as<- <-;eexists;(split;[eassumption|]);[split;[reflexivity|lia]|exists l;exact(conj eq_refl Al)]. }
destruct(proj2(T _ z _ S0 Run)v eq_refl)as(Ez& (w& -> &Bw)).
destruct(Yh2(Yh guestFn_bal_encode_account)(set_locals ls(dec_clock s))z(w2n h)_(proj1(proj1 En))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ h(conj H(conj(N.le_refl _)(proj2 Hh))))Run)as(h' &H' &B').
split;[exact Ez|exists h';split;[exact H'|split;[exact(Yhu4 s1 hp rows R Q records d0 E _ h h' ltac:(lia)Ho)|]]].
exists d,w;exact(conj Lp(conj eq_refl(conj(proj1 Bd)Bw))).
Qed.
Lemma Yhvi E b h:List.In(b,Hi 0)E ->List.In(h,Small)E ->forall(s:state 64 F)v h0,Sem E s ->eval s(Op asm.Sub[Op asm.Add[Var Local b;panLang.Const(n2w 9)];Var Local h])=Some v ->Yn s h0 ->Den(locals s)h0(Hi 9)v.
Proof.
intros Ib Ih s v h0 S Ev _;pose proof Yhts as He.
destruct(Yhuc s1 hp rows R out Q records zones d0 E s b _ S Ib)as(bv&h1&Lb&_& (d& -> &Bd));destruct(Yhuc s1 hp rows R out Q records zones d0 E s h _ S Ih)as(hv&h2&Lh&_& (w& -> &Bw)).
cbn[eval extra.OPT_MMAP]in Ev;rewrite Lb,Lh in Ev;cbn in Ev;injection Ev as<-;eexists;split;[reflexivity|].
rewrite YhuP.
assert(Up:w2n(d+n2w 9)%w=w2n d+9)by(rewrite YhuU;change(w2n(n2w 9:word 64))with 9;lia).
rewrite(QHP.YeTR(d+n2w 9)%w w ltac:(lia));lia.
Qed.
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(YhuG s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac Ygw:=eapply(Yhux s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply YhuX].
Local Ltac u256_at:=eapply(Yhuz s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(YhvS s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply YhvL;discriminate|eapply(YhvU s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac YGP:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac list_field k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply YhvE;known).
Local Ltac add_step:=add_width.
Definition True_value(v:panSem.v 64):=True.
Definition keysenv:env:=[(strlit "addrs",Keys 24)].
Lemma Yhvj:exists E',Triple[]access_tail E' True_value.
Proof.
unfold access_tail;eexists.
bind_with ltac:(eapply Yhv4;first[apply YhuY|known]).
bind_with ltac:(eapply YhvB;known).
seq ltac:(eapply t_call;eapply YhvG;[split;[reflexivity|vm_compute;discriminate]|member]).
dec0. set0.
loop([(strlit "addrs",Keys 24)]).
{ bind_with ltac:(eapply Yhus;known).
dec0. set0. set0. dec0. dec0. dec0.
loop([(strlit "addrs",Keys 24)]).
{ bind_with ltac:(apply Yhun).
seq ltac:(apply(t_if s1 hp rows R out Q records zones d0 _ _ _ _ keysenv); [refine(YhuE s1 hp rows R out Q records zones d0 _ keysenv _ keysenv(drop(strlit "total")keysenv)True_value _ _ _);[inside|eapply t_set0|inside] |refine(YhuE s1 hp rows R out Q records zones d0 _ keysenv _ keysenv keysenv True_value _ _ _);[inside|eapply t_skip|inside]]).
YGP. }
{ inside. }
set0. set0. dec0. dec0. dec0. set0.
loop([(strlit "addrs",Keys 24)]).
{ set0. YGP. }
{ inside. }
YGP. }
{ inside. }
bind_with ltac:(eapply Yhv4;first[apply YhvM|known]).
dec plus_nine. set0.
loop([(strlit "p",Hi 31);(strlit "buf",Hi 0);(strlit "addrs",Keys 24)]).
{ bind_with ltac:(eapply Yhus;known).
bind_with ltac:(eapply Yhvh;[member|vm_compute;discriminate|member]).
add_width. YGP. }
{ inside. }
dec0.
bind_with ltac:(eapply Yhvf;reflexivity).
dec ltac:(eapply Yhvi;member).
seq ltac:(eapply t_call;eapply Yhvg;[member|reflexivity|vm_compute;discriminate]).
apply(YhuC s1 hp rows R out Q records zones d0 _ _[]);intros;exact I.
Qed.
End Tail.
End QcJE.
Module QcJF.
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
Import QN QT QU Qbb QfR QaP Qat QZ0.
Import alignment.
Import Qau Qa8.
Import QG.
Import QN QT QU QQ Qab Qgb Qi7 QJ QaP Qat QZ0 Q3M.
Import SourceSemantics.
Import extra.
Import Qi7.
Import Qh5 QaB Qa6 Qao Qgn QdL Q7U Qrl Q6M Q8y QXJ Qg7 QaBb QaT.
Import Qeg QmM Qhl Qgv Qj7 Qh7 Ql0 Qoj QnE Qd6.
Import Base.
Import Qmk QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QaDu QbL.
Import QaM QaH Qfv Qo3 QsC Qfy.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdB QG Qau QBR QAN QQ.
Import QcIz QcIv QcIw Qey QaB Qw6 QnE Qd6 QdO Qart QcIy QcJ0.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
  Definition cataloging {F}(X Y:word 64->N->Prop)(u:state 64 F)(hp0 acc:word 64)R out(s:state 64 F):=mapped s/\memaddrs s=memaddrs u/\ (exists hp rows Q parts records zones,w2n hp0<=w2n hp/\Ypz X s hp acc rows R out Q/\ Yz7 X Y s hp acc rows R Q parts records zones) /\ forall b n a,X b n ->YC b n a ->memory s a=memory u a.
Lemma YNt {F}(X Y:word 64->N->Prop)(u s t:state 64 F)hp0 acc R out:code t=code s ->Yj t=Yj s ->cataloging X Y u hp0 acc R out s ->cataloging X Y u hp0 acc R out t.
Proof.
intros C E(M&D& (hp&rows&Q&parts&records&zones&Le&Rd&W) &Keep).
assert(Dt:memaddrs t=memaddrs s)by exact(f_equal(fun q:state 64 F=>memaddrs q)E).
split;[split;[rewrite C;exact(proj1 M)|rewrite Dt;exact(proj2 M)]|split;[rewrite Dt;exact D|split]].
- exists hp,rows,Q,parts,records,zones;split;[exact Le|split;[exact(YKF X s t hp acc rows R out Q E Rd)|exact(Yhsg X Y s t hp acc rows R Q parts records zones E W)]].
- intros b n a Xb Ca;rewrite(f_equal(fun q:state 64 F=>memory q a)E:memory t a=memory s a);exact(Keep b n a Xb Ca).
Qed.
  Lemma Yhvk {F}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)g body:ordinary_with_bytes body=true ->(forall s,P s ->P(dec_clock s)) -> (forall s t,reached root start body s ->P s ->evaluate(body,s)=(None,t) ->P t) ->forall s t,reached root start(While g body)s ->P s ->evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Ord Tick Step s;remember(clock s)as fuel eqn:Hf;revert s Hf.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->t At Live Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]|vs|nm fs]|]eqn:G;try discriminate Run.
destruct(bool_decide(w=n2w 0))eqn:Z0 in Run;cbn[negb]in Run;[injection Run as<-;exact Live|].
assert(Z:w<>n2w 0)by(intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in Z0;discriminate Z0).
destruct(clock s=?0)eqn:C in Run;[discriminate Run|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,dec_clock s))as[r u]eqn:B.
pose proof(YfF body Ord _ _ _ B)as Fl.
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
Theorem Yhvl {F}(X Y:word 64->N->Prop)(root:prog 64)(start u:state 64 F)hp0 hpr acc R out r src name f args:name<>src ->name<>strlit "i" ->src<>strlit "i" ->YaD u hpr r ->(forall b n,YV r b n ->X b n) ->ordinary_with_bytes(match record_loop src name f args with While _ p=>p|p=>p end)=true -> (forall s t key val,reached root start(Call(Some(None,None))f args)s ->cataloging X Y u hp0 acc R out s ->FLOOKUP(locals s)name=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;val]) ->Yca(Yau r)(YV r)key ->evaluate(Call(Some(None,None))f args,s)=(None,t) ->cataloging X Y u hp0 acc R out t) ->forall s t,reached root start(record_loop src name f args)s ->cataloging X Y u hp0 acc R out s ->Ya s src(Yq r) ->evaluate(record_loop src name f args,s)=(None,t) ->cataloging X Y u hp0 acc R out t/\Ya t src(Yq r).
Proof.
intros N1 N2 N3 Ready Sub Ord Step s t Root Inv T Run.
refine(Yhvk root start(fun z=>cataloging X Y u hp0 acc R out z/\Ya z src(Yq r))_ _ Ord _ _ s t Root(conj Inv T)Run).
{ intros z(Iz&Tz);split;[exact(YNt X Y u z(dec_clock z)hp0 acc R out eq_refl eq_refl Iz)|exact Tz]. }
clear s t Root Inv T Run;intros s t Root(Inv&T)Run.
pose proof Inv as(M&Dom&_&Same).
destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&w&Args&Look&Item&Tail& ->).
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
pose proof(Yhsn en z v(proj1 M)Item)as Fz.
assert(View:YblH en(Yq r)(Yca(Yau r)(YV r))).
{ apply(Ye4C u hpr r Ready en Dom);intros b0 n0 a0 Seg Ca;exact(Same b0 n0 a0(Sub b0 n0 Seg)Ca). }
pose proof(YblI en z(Yq r)i _ v eq_refl eq_refl View Item)as Cases.
set(s1:=set_var name v(set_locals(locals s)z))in*.
assert(Cz:code z=code en)by(destruct(evaluate_invariants _ _ _ _ Item)as(_&_&_&_&_&_&Ck&_);exact Ck).
assert(I1:cataloging X Y u hp0 acc R out s1)by(refine(YNt X Y u s s1 hp0 acc R out Cz _ Inv);transitivity(Yj z);[reflexivity|exact Fz]).
assert(V1:FLOOKUP(locals s1)name=Some v)by(unfold s1;apply YsL).
assert(T1:Ya s1 src(Yq r))by(unfold Ya,s1;rewrite YmT by congruence;exact T).
change(reached root start(Seq(If(Cmp NotEqual(RField 0(Var Local name))(Const(n2w 0)))(Call(Some(None,None))f args)panLang.Skip) (Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)])))s1)in Rt.
clearbody s1.
destruct(seq_none _ _ _ _ Tail)as(m&Guard&Next).
assert(Im:cataloging X Y u hp0 acc R out m/\Ya m src(Yq r)).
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
destruct(YER _ _ _ _ Next)as(iv&_& ->).
split;[exact(YNt X Y u m(YcU s(set_var(strlit "i")iv m)name)hp0 acc R out eq_refl eq_refl Im)|].
apply Ycy;[exact N1|unfold Ya;rewrite YmT by congruence;exact Tm].
Qed.
Local Lemma Yhvm {F}(X Y:word 64->N->Prop)(u s z t:state 64 F)hp0 acc R out(hp hp':word 64)rows' Q' parts' records' zones':w2n hp0<=w2n hp ->mapped s ->memaddrs s=memaddrs u -> (forall b n a,X b n ->YC b n a ->memory s a=memory u a) ->w2n hp<=w2n hp' ->Ypz X z hp' acc rows' R out Q' ->Yz7 X Y z hp' acc rows' R Q' parts' records' zones' -> (forall b n a,X b n ->YC b n a ->memory z a=memory s a) ->mapped z ->memaddrs z=memaddrs s ->cataloging X Y u hp0 acc R out(set_locals(locals t)z).
Proof.
intros Le M D Same Le' Rd W Keep Mz Dz;split;[exact Mz|split;[exact(eq_trans Dz D)|split]].
- exists hp',rows',Q',parts',records',zones';split;[lia|split;[exact(YKF X z(set_locals(locals t)z)hp' acc rows' R out Q' eq_refl Rd)|exact(Yhsg X Y z(set_locals(locals t)z)hp' acc rows' R Q' parts' records' zones' eq_refl W)]].
- intros b n a Xb Ca;exact(eq_trans(Keep b n a Xb Ca)(Same b n a Xb Ca)).
Qed.
Lemma Yhvn {F}(X Y:word 64->N->Prop)(start u s t:state 64 F)hp0 acc R out size owns key val:52<=size ->(forall b n,owns b n ->X b n/\Y b n) ->mapped start ->base_addr start=n2w sourceBase ->cataloging X Y u hp0 acc R out s ->FLOOKUP(locals s)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;val]) ->Yca size owns key ->reached QG.entry_call start(Call(Some(None,None))(strlit "add_storage_read")[RField 1(Var Local(strlit "s"));Op asm.Add[RField 1(Var Local(strlit "s"));Const(n2w 20)]])s ->evaluate(Call(Some(None,None))(strlit "add_storage_read")[RField 1(Var Local(strlit "s"));Op asm.Add[RField 1(Var Local(strlit "s"));Const(n2w 20)]],s)=(None,t) ->cataloging X Y u hp0 acc R out t.
Proof.
intros Size Sub Ms Bs(M&D& (hp&rows&Q&parts&records&zones&Le&Rd&Wc) &Same)L Own Root Run.
destruct(Yhso(fun b n=>X b n/\Y b n)size owns key 0 20 Own ltac:(lia)Sub)as(FitK&QK).
destruct(Yhso X size owns key 20 32 Own ltac:(lia)(fun b n H=>proj1(Sub b n H)))as(_&QS).
assert(K0:byte_offset key 0=key)by(apply word_eq_w2n;rewrite YAc;[lia|pose proof(w2n_lt key);lia]).
rewrite K0 in FitK,QK.
destruct(Yhse _ _ _ _ Run)as(vs&b&ls&sh&v&z&Args&Look&Ck0&Body&_& ->).
pose proof(reached_child _ _ _ _ _ _ Root(called_run _ _ _ _ _ _ sh(ex_intro _ vs(conj Args(conj Look Ck0)))))as Rb.
cbn[extra.OPT_MMAP eval]in Args;rewrite L in Args;cbn in Args.
injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "add_storage_read")=Some([(strlit "addr",One);(strlit "slot",One)],(Yh guestFn_add_storage_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as Eb El _;subst b ls|discriminate Look].
rewrite ?(proj1 WORD_ADD_0)in Body;rewrite ?(proj1 WORD_ADD_0)in Rb.
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ren:Ypz X en hp acc rows R out Q)by exact(YKF X s en hp acc rows R out Q eq_refl Rd).
assert(Wen:Yz7 X Y en hp acc rows R Q parts records zones)by exact(Yhsg X Y s en hp acc rows R Q parts records zones eq_refl Wc).
destruct(Yhsl X Y start en z hp acc rows R out Q parts records zones key(byte_offset key 20)v Ms Bs Rb Ren Wen eq_refl eq_refl QK FitK QS Body)as(hp' &rows' &Q' &parts' &records' &zones' &Le' &R' &W' &Keep).
exact(Yhvm X Y u s z s hp0 acc R out hp hp' rows' Q' parts' records' zones' Le M D Same Le' R' W' Keep(YI _ _ _ _ Body M) (proj1(evaluate_invariants _ _ _ _ Body))).
Qed.
Lemma Yhvo {F}(X Y:word 64->N->Prop)(start u s t:state 64 F)hp0 acc R out size owns key val:20<=size ->(forall b n,owns b n ->X b n/\Y b n) ->mapped start ->base_addr start=n2w sourceBase ->cataloging X Y u hp0 acc R out s ->FLOOKUP(locals s)(strlit "s2")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;val]) ->Yca size owns key ->reached QG.entry_call start(Call(Some(None,None))(strlit "add_touched_account")[RField 1(Var Local(strlit "s2"))])s ->evaluate(Call(Some(None,None))(strlit "add_touched_account")[RField 1(Var Local(strlit "s2"))],s)=(None,t) ->cataloging X Y u hp0 acc R out t.
Proof.
intros Size Sub Ms Bs(M&D& (hp&rows&Q&parts&records&zones&Le&Rd&Wc) &Same)L Own Root Run.
destruct(Yhso(fun b n=>X b n/\Y b n)size owns key 0 20 Own ltac:(lia)Sub)as(FitK&QK).
assert(K0:byte_offset key 0=key)by(apply word_eq_w2n;rewrite YAc;[lia|pose proof(w2n_lt key);lia]).
rewrite K0 in FitK,QK.
destruct(Yhse _ _ _ _ Run)as(vs&b&ls&sh&v&z&Args&Look&Ck0&Body&_& ->).
pose proof(reached_child _ _ _ _ _ _ Root(called_run _ _ _ _ _ _ sh(ex_intro _ vs(conj Args(conj Look Ck0)))))as Rb.
cbn[extra.OPT_MMAP eval]in Args;rewrite L in Args;cbn in Args.
injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "add_touched_account")=Some([(strlit "addr",One)],(Yh guestFn_add_touched_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as Eb El _;subst b ls|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ren:Ypz X en hp acc rows R out Q)by exact(YKF X s en hp acc rows R out Q eq_refl Rd).
assert(Wen:Yz7 X Y en hp acc rows R Q parts records zones)by exact(Yhsg X Y s en hp acc rows R Q parts records zones eq_refl Wc).
destruct(Yhsm X Y start en z hp acc rows R out Q parts records zones key v Ms Bs Rb Ren Wen eq_refl QK FitK Body)as(hp' &rows' &Q' &parts' &records' &zones' &Le' &R' &W' &Keep).
exact(Yhvm X Y u s z s hp0 acc R out hp hp' rows' Q' parts' records' zones' Le M D Same Le' R' W' Keep(YI _ _ _ _ Body M) (proj1(evaluate_invariants _ _ _ _ Body))).
Qed.
  Theorem Yhvp {F}(X Y:word 64->N->Prop)(start u:state 64 F)hp0 hpr acc R out r:YaD u hpr r ->Yau r=52 ->(forall b n,YV r b n ->X b n/\Y b n) ->mapped start ->base_addr start=n2w sourceBase ->forall s t,reached QG.entry_call start read_loop s ->cataloging X Y u hp0 acc R out s ->Ya s(strlit "sr")(Yq r) ->evaluate(read_loop,s)=(None,t) ->cataloging X Y u hp0 acc R out t.
Proof.
intros Ready Size Sub Ms Bs s t Root Inv T Run.
refine(proj1(Yhvl X Y QG.entry_call start u hp0 hpr acc R out r(strlit "sr")(strlit "s")(strlit "add_storage_read") [RField 1(Var Local(strlit "s"));Op asm.Add[RField 1(Var Local(strlit "s"));Const(n2w 20)]]ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ready(fun b n H=>proj1(Sub b n H))eq_refl _ s t Root Inv T Run)).
intros x y key val Rx Ix L Own Call1;rewrite Size in Own;exact(Yhvn X Y start u x y hp0 acc R out 52 _ key val ltac:(lia)Sub Ms Bs Ix L Own Rx Call1).
Qed.
Theorem Yhvq {F}(X Y:word 64->N->Prop)(start u:state 64 F)hp0 hpr acc R out r:YaD u hpr r ->Yau r=20 ->(forall b n,YV r b n ->X b n/\Y b n) ->mapped start ->base_addr start=n2w sourceBase ->forall s t,reached QG.entry_call start touched_loop s ->cataloging X Y u hp0 acc R out s ->Ya s(strlit "ar")(Yq r) ->evaluate(touched_loop,s)=(None,t) ->cataloging X Y u hp0 acc R out t.
Proof.
intros Ready Size Sub Ms Bs s t Root Inv T Run.
refine(proj1(Yhvl X Y QG.entry_call start u hp0 hpr acc R out r(strlit "ar")(strlit "s2")(strlit "add_touched_account") [RField 1(Var Local(strlit "s2"))]ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ready(fun b n H=>proj1(Sub b n H))eq_refl _ s t Root Inv T Run)).
intros x y key val Rx Ix L Own Call1;rewrite Size in Own;exact(Yhvo X Y start u x y hp0 acc R out 20 _ key val ltac:(lia)Sub Ms Bs Ix L Own Rx Call1).
Qed.
End QcJF.
Module QcJG.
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
Import QN QT Qbb QfR Qae QaP QZ0.
Import alignment.
Import Qau Qa8.
Import QN QT Qae Qab Qgb Qi7 QJ QaP QZ0.
Import SourceSemantics.
Import extra.
Import Qi7.
Import Qh5 Qa6 Qao Qgn QdL Qrl Q6M Q8y QaK QXJ Qg7 Qbh QaBb QaT.
Import Qeg QmM Qhl Qgv Qj7 Qh7.
Import Base.
Import Qmk QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbL.
Import QaM QaH Qfv Qo3 QsC Qfy.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdB Qau QBR QAN.
Import QcIz QcIv Qw6.
Import QZ0.
Import Qbl Qbh.
  Definition Yhvr {F}(s:state 64 F)(bs:word 64):=exists hp acc rows R out Q parts records zones X Y,Yn s hp/\ Ypz X s hp acc rows R out Q/\Yz7 X Y s hp acc rows R Q parts records zones/\ X(n2w 88)(w2n bs+80-88) /\ forall item row,List.In row(block_rows++[YaJ]) ->YaV s bs row item ->Ybi s hp item ->forall b n,YV item b n ->X b n/\Y b n.
End QcJG.
Module Qs1.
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
Import Qb4 QaR Qe7 QU Qaz QbZ Qap QT QN QQ Qbt QfA Qk3 QdX QhP.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
    Definition YOr:N:=2701131776.
Definition Ycp:N:=33806089704.
Definition wrap:N:=18446744073709551616.
Lemma Ykd(a:word 64):w2n a<wrap.
Proof. exact(w2n_lt a). Qed.
Lemma sum_value(a b:word 64):w2n a+w2n b<wrap ->w2n(a+b)%w=w2n a+w2n b.
Proof. intro H;unfold word_add;rewrite w2n_n2w;apply N.mod_small;exact H. Qed.
Lemma Yhvs(a b:word 64):w2n(a+b)%w=w2n a+w2n b \/w2n(a+b)%w+wrap=w2n a+w2n b.
Proof.
destruct(N.lt_ge_cases(w2n a+w2n b)wrap)as[L|G];[left;exact(sum_value a b L)|right].
pose proof(Ykd a);pose proof(Ykd b);unfold word_add;rewrite w2n_n2w;change(dimword 64)with wrap.
replace(w2n a+w2n b)with(w2n a+w2n b-wrap+1*wrap)at 1 by lia;rewrite N.Div0.mod_add,N.mod_small by lia;lia.
Qed.
Lemma Y1W k:k<wrap ->w2n(n2w k:word 64)=k.
Proof. intro H;rewrite w2n_n2w;apply N.mod_small;exact H. Qed.
Lemma Yhvt c:ordinaryDomain c ->YOr<=w2n c/\w2n c+8<=Ycp.
Proof. exact(YCD c). Qed.
Lemma Yhvu c:YrK c ->YOr<=w2n c/\w2n c+1<=Ycp.
Proof. intro H;pose proof(Ya24 c H)as[A B];split;[exact A|change(w2n c<Ycp)in B;lia]. Qed.
Lemma Ypa(a b:word 64):(a<+b)%w=(w2n a<?w2n b).
Proof. exact(word_lo_w2n a b). Qed.
  Definition Yhvv(p:prog 64):bool:=match p with While _ _=>true|_=>false end.
Lemma Yhvw T n p e0 w a kx kb kn kr:Yhvv p=false ->vc T(goes T n)p e0 w a kx kb kn kr ->goes T(Datatypes.S n)p e0 w a kx kb kn kr.
Proof. destruct p;cbn[Yhvv];intros L H;try discriminate L;exact H. Qed.
Lemma YeY(I:env ->world ->N ->Prop)T n e q e0 w a kx kb kn kr:I e0 w a -> (forall l w a,I l w a ->turn T(goes T n)e q I l w a kx kn kr) ->goes T(Datatypes.S n) (While e q)e0 w a kx kb kn kr.
Proof. intros H Sp;left;exists I;exact(conj H Sp). Qed.
Lemma Yhvx j(J:env ->world ->Prop)T n e q e0 w a kx kb kn kr:loop_price e q e0 w j ->(forall k,k<=a+j ->kx k) ->J e0 w -> (forall l w b,J l w ->turn T(goes T n)e q(fun l w _=>J l w)l w b(fun _=>True) (fun l w _=>forall k,k<=a+j ->kn l w k) (fun v w _=>forall k,k<=a+j ->kr v w k)) ->goes T(Datatypes.S n) (While e q)e0 w a kx kb kn kr.
Proof. intros P X H Sp;right;exists j,J;exact(conj P(conj X(conj H Sp))). Qed.
Global Opaque goes.
Ltac reduce:=lazy[vc turn panSem.ValWord ev evs word_of words_of op_word fresh Yd0 str_eqb Ascii.eqb Bool.eqb andb assoc upd drop_name entry_env Yh panLang.body ZIP map List.map fst snd List.app rev List.rev YhsE YdxF priced returns Yfg pcost ecost ecosts Pos.add Pos.succ Pos.add_carry].
Ltac open_step:=match goal with|- goes _ _ ?p _ _ _ _ _ _ _=>lazymatch p with While _ _=>fail|_=>apply Yhvw;[reflexivity|reduce]end end.
Ltac values:=repeat match goal with|H:shape_of ?v=One|- _=>is_var v;destruct v as[[?]|?|? ?];try discriminate H;clear H|H:[One]=[shape_of ?v] |- _=>is_var v;destruct v as[[?]|?|? ?];try discriminate H;clear H end.
Ltac shifts:=match goal with|- match wordLang.word_sh ?o ?a ?k with _=>_ end=>let R:=fresh "Sh" in destruct(wordLang.word_sh o a k)eqn:R end.
  Ltac unknown:=match goal with|- match ?x with _=>_ end=>let rec go t:=lazymatch t with match ?y with _=>_ end=>go y|_=>is_var t;destruct t as[[?]|?|? ?];cbv iota beta end in go x end.
  Ltac walk:=repeat first[exact I|progress intros|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Lemma sub_value(a b:word 64):w2n b<=w2n a ->w2n(a-b)%w=w2n a-w2n b.
Proof.
intro H;pose proof(Ykd(a-b)%w);destruct(Yhvs(a-b)%w b)as[E|E];rewrite WORD_SUB_ADD in E;lia.
Qed.
  Definition inside(d:word 64)k:=k=0 \/YOr<=w2n d/\w2n d+k<=Ycp.
Definition copied(vs:list(panSem.v 64)) (_:panSem.v 64):Prop:=match vs with[panSem.Val(Word d);panSem.Val(Word s);panSem.Val(Word n)]=>inside d(w2n n)|_=>True end.
Ltac word_facts:=unfold inside,YOr,Ycp,wrap in*.
Lemma copy_step d c j k:inside d(w2n c) ->j<32 ->j+1=k ->YrK(d+c)%w ->YrK(d+(c+n2w j))%w ->inside d(w2n c+k) /\w2n(c+n2w k)%w=w2n c+k.
Proof.
intros In J<- A B;apply Yhvu in A;apply Yhvu in B.
pose proof(Ykd d);pose proof(Ykd c).
pose proof(Y1W j ltac:(unfold wrap;lia))as Lj;pose proof(Y1W(j+1)ltac:(unfold wrap;lia))as Lk.
pose proof(Yhvs d c);pose proof(Yhvs c(n2w j));pose proof(Yhvs c(n2w(j+1)));pose proof(Yhvs d(c+n2w j)).
word_facts;rewrite ?Lj,?Lk in*;lia.
Qed.
Lemma Yhvy d c j k:inside d(w2n c) ->j<32 ->j+8=k ->ordinaryDomain(d+c)%w ->ordinaryDomain(d+(c+n2w j))%w ->inside d(w2n c+k) /\w2n(c+n2w k)%w=w2n c+k.
Proof.
intros In J<- A B;apply Yhvt in A;apply Yhvt in B.
pose proof(Ykd d);pose proof(Ykd c).
pose proof(Y1W j ltac:(unfold wrap;lia))as Lj;pose proof(Y1W(j+8)ltac:(unfold wrap;lia))as Lk.
pose proof(Yhvs d c);pose proof(Yhvs c(n2w j));pose proof(Yhvs c(n2w(j+8)));pose proof(Yhvs d(c+n2w j)).
word_facts;rewrite ?Lj,?Lk in*;lia.
Qed.
Definition copy_state(d s n:word 64) (l:env) (_:world) (_:N):Prop:=exists c,l=[(strlit "i",ValWord c);(strlit "dst",ValWord d);(strlit "src",ValWord s);(strlit "n",ValWord n)] /\ inside d(w2n c) /\w2n c<=w2n n.
Lemma YsW(b:bool):(if b then n2w 1 else n2w 0:word 64)<>n2w 0 ->b=true.
Proof. destruct b;congruence. Qed.
Lemma Yyi(b:bool):(if b then n2w 1 else n2w 0:word 64)=n2w 0 ->b=false.
Proof. destruct b;[intro H;apply(f_equal w2n)in H;discriminate H|reflexivity]. Qed.
Lemma Yhvz(n c:word 64)k:w2n(c+n2w k)%w=w2n c+k ->((if word_cmp asm.NotLower n(c+n2w k)%w then n2w 1 else n2w 0:word 64)<>n2w 0) ->w2n c+k<=w2n n.
Proof. intros E H;apply YsW in H;cbn[word_cmp]in H;rewrite Ypa in H;destruct(N.ltb_spec(w2n n) (w2n(c+n2w k)%w));[discriminate H|lia]. Qed.
Ltac copy_loop d s n Hx:=apply(YeY(copy_state d s n)); [first[eexists;split;[reflexivity|];split;[first[assumption|left;reflexivity]|first[assumption|apply N.le_0_l]]] |intros ? ? ? (?c& -> & ?In& ?Le);reduce;split;[apply Hx|split;intro]].
Ltac Yhw0 Hx:=match goal with In:inside ?d(w2n ?c),G:(if word_cmp asm.NotLower ?n(?c+n2w 32)%w then _ else _)<>_|- _=>walk;try apply Hx;match goal with A:ordinaryDomain(d+c)%w,B:ordinaryDomain(d+(c+n2w 24))%w|- _=>destruct(Yhvy d c 24 32 In eq_refl eq_refl A B)as[In' E'];eexists;split;[reflexivity|split;[|rewrite E';exact(Yhvz n c 32 E' G)]];rewrite E';exact In' end|In:inside ?d(w2n ?c),G:(if word_cmp asm.NotLower ?n(?c+n2w 8)%w then _ else _)<>_|- _=>walk;try apply Hx;first[match goal with A:YrK(d+c)%w,B:YrK(d+(c+n2w 7))%w|- _=>destruct(copy_step d c 7 8 In eq_refl eq_refl A B)as[In' E'];eexists;split;[reflexivity|split;[|rewrite E';exact(Yhvz n c 8 E' G)]];rewrite E';exact In' end|match goal with A:ordinaryDomain(d+c)%w|- _=>destruct(Yhvy d c 0 8 In eq_refl eq_refl A)as[In' E'];[rewrite(proj1 WORD_ADD_0);exact A|eexists;split;[reflexivity|split;[|rewrite E';exact(Yhvz n c 8 E' G)]];rewrite E';exact In']end]end.
Ltac copy_tail d s n Hx Hr:=copy_loop d s n Hx;[Yhw0 Hx|];copy_loop d s n Hx; [walk;try apply Hx;match goal with A:YrK(d+?c)%w,G:_<>_,In:inside d(w2n ?c) |- _=>destruct(copy_step d c 0 1 In eq_refl eq_refl A)as[In' E'];[rewrite(proj1 WORD_ADD_0);exact A|];eexists;split;[reflexivity|];rewrite E';split;[exact In'|];apply YsW in G;cbn[word_cmp]in G;rewrite Ypa in G;apply N.ltb_lt in G;lia end|walk;try apply Hx;apply Hr;unfold copied;match goal with G:_=n2w 0,In:inside d(w2n ?c) |- _=>apply Yyi in G;cbn[word_cmp]in G;rewrite Ypa in G;apply N.ltb_ge in G;replace(w2n n)with(w2n c)by lia;exact In end].
Theorem Yhw1 F:@spec_ok F(strlit "memcpy") (returns copied).
Proof.
apply(body_ok F[]30 _ _ _ _ _(specs_nil) (proj2 scan_code_lookup)eq_refl).
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[s]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_memcpy;open_step;walk;try apply Hx.
- copy_loop d s n Hx;[Yhw0 Hx|].
copy_loop d s n Hx;[Yhw0 Hx|].
copy_tail d s n Hx Hr.
- copy_tail d s n Hx Hr.
Qed.
  Definition Yg9:N:=31104957928.
Lemma Y3N d k:inside d k ->k<=Yg9.
Proof. unfold inside,YOr,Ycp,Yg9;lia. Qed.
Definition Yhw2:N:=700.
Definition Yhw3:N:=35.
Definition Y33(size:N):N:=Yhw2+Yhw3*N.min size Yg9.
Definition Yhw4(h:N) (d s n:word 64) (l:env) (_:world) (a:N):Prop:=exists c,l=[(strlit "i",ValWord c);(strlit "a",ValWord d);(strlit "b",ValWord s);(strlit "n",ValWord n)] /\ (inside d(w2n c) /\w2n c<=w2n n) /\a<=h+Yhw3*w2n c.
Ltac to_bound:=try match goal with|- _ _ _(after _ _)=>match goal with Hr:forall v w' k,_ ->_|- _=>apply Hr end|Hx:forall k,_ ->?K k|- ?K _=>apply Hx end.
Ltac equal_bound:=to_bound;unfold after in*;match goal with I:inside ?d(w2n ?c),L:w2n ?c<=w2n ?n,A:_<=_+Yhw3*w2n ?c|- _<=Y33(w2n ?n)=>pose proof(Y3N d _ I);unfold Y33,Yhw2,Yhw3,Yg9 in*;lia end.
Ltac equal_loop h d s n:=apply(YeY(Yhw4 h d s n)); [first[eexists;split;[reflexivity|split;[split;[first[assumption|left;reflexivity]|first[assumption|apply N.le_0_l]]|unfold after in*;unfold Yhw3 in*;first[lia|change(w2n(n2w 0:word 64))with 0;lia]]]] |intros ? ? ? (?c& -> & (?In& ?Le) & ?Co);reduce;split;[equal_bound|split;intro]].
Ltac equal_next:=match goal with G:(if word_cmp asm.NotLower ?n(?c+n2w ?z)%w then _ else _)<>_,E:w2n(?c+n2w ?z)%w=_,I:inside ?d(w2n ?c+?z),Co:_<=_+_*_|- _=>eexists;split;[reflexivity|split;[split;[rewrite E;exact I|rewrite E;exact(Yhvz n c z E G)]|rewrite E;unfold after,Yhw3 in*;lia]]end.
Ltac equal_round:=walk;try solve[equal_bound];try solve[match goal with Hr:forall v w' k,_ ->_|- _=>apply Hr;equal_bound end];match goal with I:inside ?d(w2n ?c) |- _=>first[match goal with A:ordinaryDomain(d+c)%w,B:ordinaryDomain(d+(c+n2w 24))%w|- _=>destruct(Yhvy d c 24 32 I eq_refl eq_refl A B)as[?In' ?E']end|match goal with A:YrK(d+c)%w,B:YrK(d+(c+n2w 7))%w|- _=>destruct(copy_step d c 7 8 I eq_refl eq_refl A B)as[?In' ?E']end|match goal with A:ordinaryDomain(d+c)%w|- _=>destruct(Yhvy d c 0 8 I eq_refl eq_refl A)as[?In' ?E'];[rewrite(proj1 WORD_ADD_0);exact A|]end]end;equal_next.
Ltac equal_last d s n:=equal_loop 130 d s n; [walk;try solve[equal_bound];try solve[match goal with Hr:forall v w' k,_ ->_|- _=>apply Hr;equal_bound end];match goal with A:YrK(d+?c)%w,G:_<>_,In:inside d(w2n ?c),Co:_<=_+_*_|- _=>destruct(copy_step d c 0 1 In eq_refl eq_refl A)as[In' E'];[rewrite(proj1 WORD_ADD_0);exact A|];apply YsW in G;cbn[word_cmp]in G;rewrite Ypa in G;apply N.ltb_lt in G;eexists;split;[reflexivity|rewrite E';split;[split;[exact In'|lia]|unfold after,Yhw3 in*;lia]]end|walk;try solve[equal_bound];match goal with Hr:forall v w' k,_ ->_|- _=>apply Hr;equal_bound end].
Theorem Yhw5 a b n w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=Y33(w2n n) ->kx k) ->(forall v w' k,k<=Y33(w2n n) ->kr v w' k) ->goes[]30(Yh guestFn_memeq) [(strlit "a",ValWord a);(strlit "b",ValWord b);(strlit "n",ValWord n)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold guestFn_memeq.
open_step. walk.
all:try solve[apply Hx;unfold after,Y33,Yhw2;lia]. all:try solve[apply Hr;unfold after,Y33,Yhw2;lia].
- equal_loop 100 a b n;[equal_round|].
equal_loop 110 a b n;[equal_round|].
equal_loop 120 a b n;[equal_round|].
equal_last a b n.
- equal_loop 120 a b n;[equal_round|].
equal_last a b n.
Qed.
Lemma Yhw6:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Yhw7:N:=Y33 Yg9.
Lemma Yhw8 n:Y33 n<=Yhw7.
Proof. unfold Yhw7,Y33,Yhw3;lia. Qed.
Theorem Yhw9 F:@spec_ok F(strlit "memeq") (priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Y33(w2n n)|_=>0 end) (fun _ _=>True)).
Proof.
apply(body_ok F[]30 _ _ _ _ _(specs_nil)Yhw6 eq_refl).
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
exact(Yhw5 a b n w kx kr Hx(fun v w' k L=>Hr v w' k L I)).
Qed.
Theorem YhwA {F} (s:state 64 F)a b n:mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "n")n ->Qb4.Ybr s(Yh guestFn_memeq) (Y33(w2n n)).
Proof.
intros M A B N0;refine(goes_work F[]30 _ s[(strlit "a",ValWord a);(strlit "b",ValWord b);(strlit "n",ValWord n)]_ specs_nil M _(fun w _=>Yhw5 a b n w _ _(fun _ H=>H) (fun _ _ _ H=>H))).
intros x v u;cbn[assoc];unfold Ya in*.
destruct(Ydr x(strlit "a"))as[->|_];[congruence|destruct(Ydr x(strlit "b"))as[->|_];[congruence|destruct(Ydr x(strlit "n"))as[->|_];[congruence|discriminate]]].
Qed.
  Ltac dead_loop:=match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YeY(fun l' _ a'=>l'=l/\a'=a));[split;reflexivity|intros ? ? ? [-> ->];reduce;split;[|exact I]]end.
Ltac close_paid:=unfold after,Yhw7,Y33,Yhw2,Yhw3,Yg9;lia.
Theorem Ya59 {F}:@Yb7 F YE(Yh guestFn_memeq)Yhw7.
Proof.
refine(Ypu F[]30 _[strlit "a";strlit "b";strlit "n"]_ specs_nil _).
intros vs w L;destruct vs as[|a[|b[|n[|? ?]]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[destruct n as[[n]|?|? ?]; [refine(Yhw5 a b n w _ _ _ _);[intros k H|intros _ _ k H];exact(N.le_trans _ _ _ H(Yhw8(w2n n)))| |]| |]| |].
all:unfold guestFn_memeq;repeat first[progress walk|dead_loop];try close_paid.
Qed.
  Theorem YhwB {F} (s:state 64 F)n:mapped s ->Ya s(strlit "n")n ->w2n n+32<wrap ->Qb4.Ybr s(Yh guestFn_memcpy) (scan_steps 38 96(w2n n)).
Proof.
intros M N0 L;refine(YaXF guestFn_memcpy 38 96 s(w2n n) (proj1 actual_scans) (f_equal snd checked_scan_calibrations)M L _).
rewrite n2w_w2n;exact N0.
Qed.
Theorem YhwC {F} (s:state 64 F)n:mapped s ->Ya s(strlit "n")n ->w2n n+32<wrap ->Qb4.Ybr s(Yh guestFn_memzero) (scan_steps 36 65(w2n n)).
Proof.
intros M N0 L;refine(YaXF guestFn_memzero 36 65 s(w2n n) (proj2 actual_scans) (f_equal fst checked_scan_calibrations)M L _).
rewrite n2w_w2n;exact N0.
Qed.
End Qs1.
Module QrJ.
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
Import Qe7.
Import Ast.
Import string.
Import panProps.
Import QT QN QQ.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Import Qap QaR QdL.
Import Qbf Qaz Qa3H QKD Qxa Q7x Qa07 QeI Qbt.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
    Definition unread(p:mlstring) (e:exp 64):bool:=negb(MEM p(var_exp e)).
Fixpoint quiet(p:mlstring) (q:prog 64):bool:=match q with|panLang.Skip|panLang.Break|panLang.Continue=>true|Assign Local _ e=>unread p e|Dec x _ e q=>andb(negb(bool_decide(x=p))) (andb(unread p e) (quiet p q)) |Seq a b=>andb(quiet p a) (quiet p b) |If e a b=>andb(unread p e) (andb(quiet p a) (quiet p b)) |While e a=>andb(unread p e) (quiet p a) |_=>false end.
Definition twin {F} p(s s':state 64 F):=exists a b,FLOOKUP(panSem.locals s)p=Some(ValWord a) /\s'=set_var p(ValWord b)s.
Lemma YhwD {F} p e(s:state 64 F)b:unread p e=true ->eval(set_var p b s)e=eval s e.
Proof. intro U;apply update_locals_not_vars_eval_eq_eq;[exact(ValWord(n2w 0))|unfold unread in U;destruct(MEM p(var_exp e));[discriminate U|intro H;discriminate H]]. Qed.
Lemma word_shape(v:panSem.v 64):shape_of v=One ->exists c,v=ValWord c.
Proof. destruct v as[[c]|vs|nm fs];intro H;try discriminate H;exists c;reflexivity. Qed.
Lemma YhwE {F} p a b(s:state 64 F):set_var p a(set_var p b s)=set_var p a s.
Proof. change(panSem.set_locals(panSem.locals s|+ (p,b) |+ (p,a))s=panSem.set_locals(panSem.locals s|+ (p,a))s);f_equal;apply FUPDATE_EQ. Qed.
Lemma YhwF {F} p x a b(s:state 64 F):x<>p ->set_var x a(set_var p b s)=set_var p b(set_var x a s).
Proof.
intro D;change(panSem.set_locals(panSem.locals s|+ (p,b) |+ (x,a))s=panSem.set_locals(panSem.locals s|+ (x,a) |+ (p,b))s);f_equal.
apply fmap_eq_flookup;intro y;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
Lemma YhwG {F} p x b old(s:state 64 F):x<>p ->panSem.set_locals(res_var(panSem.locals(set_var p b s)) (x,old)) (set_var p b s)=set_var p b(panSem.set_locals(res_var(panSem.locals s) (x,old))s).
Proof.
intro D;change(panSem.set_locals(res_var(panSem.locals s|+ (p,b)) (x,old))s=panSem.set_locals(res_var(panSem.locals s) (x,old) |+ (p,b))s);f_equal.
apply fmap_eq_flookup;intro y;rewrite FLOOKUP_UPDATE,!FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
Theorem YhwH {F} p q:quiet p q=true ->forall(s s' t:state 64 F)r,twin p s s' ->evaluate(q,s)=(r,t) ->r<>Some TimeOut ->exists t',evaluate(q,s')=(r,t') /\twin p t t'.
Proof.
revert q;fix IH 1;intros q Q s s' t r T E Good.
destruct q as[|x sh e q|vk x e|x op es|d e|d e|d e|q1 q2|e q1 q2|e q| | |kind f args|x sh f args q|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];cbn[quiet]in Q;try discriminate Q.
6:{   apply andb_true_iff in Q as[U Q];pose proof(IH q Q)as Body;clear IH.
remember(panSem.clock s)as n eqn:Cl;revert s s' t r T E Good Cl;induction n as[n JH]using(well_founded_induction N.lt_wf_0);intros s s' t r T E Good Cl.
destruct T as(a&b&A& ->);rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite(YhwD p e s(ValWord b)U).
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
rewrite(YhwD p e s(ValWord b)U);destruct(eval s e)as[v|];[|injection E as<- <-;eexists;split;[reflexivity|exists a,b;split;[exact A|reflexivity]]].
destruct(bool_decide _);[|injection E as<- <-;eexists;split;[reflexivity|exists a,b;split;[exact A|reflexivity]]].
change(panSem.set_locals(panSem.locals s|+ (x,v))s)with(set_var x v s)in E.
change(panSem.set_locals(panSem.locals(set_var p(ValWord b)s) |+ (x,v)) (set_var p(ValWord b)s))with(set_var x v(set_var p(ValWord b)s));rewrite(YhwF p x v(ValWord b)s D).
destruct(evaluate(q,set_var x v s))as[o u]eqn:B;injection E as<- <-.
assert(A1:FLOOKUP(panSem.locals(set_var x v s))p=Some(ValWord a))by(cbn[set_var panSem.set_locals panSem.locals];rewrite FLOOKUP_UPDATE;clear IH;destruct(decide _);[congruence|exact A]).
destruct(IH q Q(set_var x v s)_ u o(ex_intro _ a(ex_intro _ b(conj A1 eq_refl)))B Good)as(u' &B' &a' &b' &A' & ->);rewrite B'.
assert(O:FLOOKUP(panSem.locals(set_var p(ValWord b)s))x=FLOOKUP(panSem.locals s)x)by(cbn[set_var panSem.set_locals panSem.locals];rewrite FLOOKUP_UPDATE;clear IH;destruct(decide _);congruence);rewrite O.
eexists;split;[reflexivity|];exists a',b';split;[|exact(YhwG p x(ValWord b')_ u D)].
cbn[panSem.set_locals panSem.locals];destruct(FLOOKUP(panSem.locals s)x);cbn[res_var];clear IH;rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence;exact A'.
- clear IH;destruct vk;[|discriminate Q];rewrite(YhwD p e s(ValWord b)Q);destruct(eval s e)as[v|];[|injection E as<- <-;eexists;split;[reflexivity|exists a,b;split;[exact A|reflexivity]]].
unfold is_valid_value in E|-*;cbn[lookup_kvar set_kvar]in E|-*;cbn[set_var panSem.set_locals panSem.locals]in|-*;rewrite FLOOKUP_UPDATE;destruct(decide(p=x))as[->|D].
+rewrite A in E;destruct(bool_decide(shape_of v=shape_of(ValWord a)))eqn:Sh.
*apply bool_decide_spec in Sh;destruct(word_shape v Sh)as(c& ->);rewrite(proj2(bool_decide_spec(shape_of(ValWord c)=shape_of(ValWord b)))eq_refl).
injection E as<- <-;eexists;split;[reflexivity|exists c,c;split;[cbn[set_var panSem.set_locals panSem.locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|]].
change(set_var x(ValWord c) (set_var x(ValWord b)s)=set_var x(ValWord c) (set_var x(ValWord c)s));rewrite !YhwE;reflexivity.
*change(shape_of(ValWord b))with(shape_of(ValWord a));rewrite Sh;injection E as<- <-;eexists;split;[reflexivity|exists a,b;split;[exact A|reflexivity]].
+destruct(FLOOKUP(panSem.locals s)x)as[old|];[destruct(bool_decide _)|];injection E as<- <-;eexists;(split;[reflexivity|]);exists a,b;(split;[|try reflexivity]);try exact A.
*cbn[set_var panSem.set_locals panSem.locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact A].
*exact(YhwF p x v(ValWord b)s(fun H=>D(eq_sym H))).
- apply andb_true_iff in Q as[Q1 Q2];destruct(evaluate(q1,s))as[o u]eqn:B.
assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(IH q1 Q1 s _ u o(ex_intro _ a(ex_intro _ b(conj A eq_refl)))B No)as(u' &B' &Tu);rewrite B'.
destruct o;[injection E as<- <-;exists u';split;[reflexivity|exact Tu]|exact(IH q2 Q2 u u' t r Tu E Good)].
- apply andb_true_iff in Q as[U Q];apply andb_true_iff in Q as[Q1 Q2];rewrite(YhwD p e s(ValWord b)U).
destruct(eval s e)as[[[c]|vs|nm fs]|];try solve[injection E as<- <-;eexists;split;[reflexivity|exists a,b;split;[exact A|reflexivity]]].
destruct(negb _);[exact(IH q1 Q1 s _ t r(ex_intro _ a(ex_intro _ b(conj A eq_refl)))E Good)|exact(IH q2 Q2 s _ t r(ex_intro _ a(ex_intro _ b(conj A eq_refl)))E Good)].
- injection E as<- <-;eexists;split;[reflexivity|exists a,b;split;[exact A|reflexivity]].
- injection E as<- <-;eexists;split;[reflexivity|exists a,b;split;[exact A|reflexivity]].
Qed.
  Local Abbreviation nv:= (strlit "n").
Local Abbreviation pv:= (strlit "p").
Lemma YhwI:quiet pv YsI=true.
Proof. vm_compute;reflexivity. Qed.
Definition hidden:prog 64:=Dec pv One(panLang.Const(n2w 0))YsI.
Definition YhwJ {F} (s:state 64 F)i:=if i=?0 then s else set_var nv(panSem.Val(panSem.memory s(YaYG(i-1))))s.
Lemma YhwK {F} (s:state 64 F)r t:evaluate(hidden,s)=(r,t) <->exists u,evaluate(YsI,set_var pv(ValWord(n2w 0))s)=(r,u) /\t=panSem.set_locals(res_var(panSem.locals u) (pv,FLOOKUP(panSem.locals s)pv))u.
Proof.
unfold hidden;rewrite evaluate_eqn;cbn[evaluate_body eval].
change(bool_decide(shape_of(ValWord(n2w 0:word 64))=One))with(bool_decide(One=One));rewrite(proj2(bool_decide_spec(One=One))eq_refl).
change(panSem.set_locals(panSem.locals s|+ (pv,ValWord(n2w 0)))s)with(set_var pv(ValWord(n2w 0))s).
destruct(evaluate(YsI,_))as[o u];split;[intros[= <- <-];exists u;split;reflexivity|intros(u' & [= <- <-] & ->);reflexivity].
Qed.
Lemma forget {F} p b old(u:state 64 F):panSem.set_locals(res_var(panSem.locals(set_var p b u)) (p,old)) (set_var p b u)=panSem.set_locals(res_var(panSem.locals u) (p,old))u.
Proof.
change(panSem.set_locals(res_var(panSem.locals u|+ (p,b)) (p,old))u=panSem.set_locals(res_var(panSem.locals u) (p,old))u);f_equal.
apply fmap_eq_flookup;intro y;rewrite !FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
Lemma YhwL {F} (s:state 64 F)old v r u:evaluate(YsI,set_var nv v(set_var pv(ValWord old)s))=(r,u) ->r<>Some TimeOut ->evaluate(hidden,set_var nv v s)=(r,panSem.set_locals(res_var(panSem.locals u) (pv,FLOOKUP(panSem.locals s)pv))u).
Proof.
intros E Good;assert(D:nv<>pv)by discriminate.
rewrite(YhwF pv nv v(ValWord old)s D)in E.
assert(Tw:twin pv(set_var pv(ValWord old) (set_var nv v s)) (set_var pv(ValWord(n2w 0)) (set_var nv v s))).
{ exists old,(n2w 0);split;[cbn[set_var panSem.set_locals panSem.locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|symmetry;apply YhwE]. }
destruct(YhwH pv YsI YhwI _ _ u r Tw E Good)as(u' &E' &a&b&_& ->).
apply YhwK;eexists;split;[exact E'|].
rewrite forget;f_equal;f_equal;f_equal;cbn[set_var panSem.set_locals panSem.locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma YhwM {F} (s:state 64 F)r t:evaluate(hidden,s)=(r,t) ->r<>Some TimeOut ->panSem.clock s<=1+panSem.clock t \/exists addr,panSem.memaddrs s addr/\0<panSem.clock s/\evaluate(hidden,set_var nv(panSem.Val(panSem.memory s addr)) (dec_clock s))=(r,t).
Proof.
intros E Good;apply YhwK in E as(u&E& ->).
destruct(YafP _ _ _ E)as[Stop|(old&addr&_&Dom&Pos&Next)];[left;exact Stop|right].
exists addr;split;[exact Dom|split;[exact Pos|]].
change(YNm nv pv(ValWord old) (panSem.Val(panSem.memory(set_var pv(ValWord(n2w 0))s)addr)) (dec_clock(set_var pv(ValWord(n2w 0))s)))with(set_var nv(panSem.Val(panSem.memory s addr)) (set_var pv(ValWord old) (set_var pv(ValWord(n2w 0)) (dec_clock s))))in Next.
rewrite YhwE in Next;exact(YhwL(dec_clock s)old _ r u Next Good).
Qed.
Theorem YhwN {F}:@YtV F hidden(2+YCz).
Proof.
intros s r t M Run Good.
assert(Advance:forall i k o u,i<1+YCz ->evaluate(hidden,set_clock k(YhwJ s i))=(o,u) ->o<>Some TimeOut ->k<=1+panSem.clock u \/exists j,j<1+YCz/\0<k/\evaluate(hidden,set_clock(k-1) (YhwJ s j))=(o,u)).
{ intros i k o u _ E G;destruct(YhwM _ _ _ E G)as[Stop|(addr&In&Pos&Next)];[left;exact Stop|].
assert(D:ordinaryDomain addr).
{ change(panSem.memaddrs(YhwJ s i)addr)in In;unfold YhwJ in In;destruct(i=?0);change(panSem.memaddrs s addr)in In;rewrite(proj2 M)in In;exact In. }
destruct(YaYH _ D)as(j&Small& ->);right;exists(1+j);split;[lia|split;[exact Pos|]].
unfold YhwJ in*;replace(1+j=?0)with false by(symmetry;apply N.eqb_neq;lia).
replace(1+j-1)with j by lia;destruct(i=?0);[exact Next|].
change(evaluate(hidden,set_var nv(panSem.Val(panSem.memory s(YaYG j))) (set_var nv(panSem.Val(panSem.memory s(YaYG(i-1)))) (set_clock(k-1)s)))=(o,u))in Next.
rewrite YhwE in Next;exact Next. }
eapply(Ya4m hidden(YhwJ s) (1+YCz)Advance(panSem.clock s)0);[unfold YCz;lia| |exact Good].
change(evaluate(hidden,set_clock(panSem.clock s)s)=(r,t));replace(set_clock(panSem.clock s)s)with s by(destruct s;reflexivity);exact Run.
Qed.
Theorem YhwO {F}:@YtV F YsI(3+YCz).
Proof.
intros s r t M E Good;destruct(YafP _ _ _ E)as[Stop|(old&addr&_&Dom&Pos&Next)];[lia|].
change(evaluate(YsI,set_var nv(panSem.Val(panSem.memory s addr)) (set_var pv(ValWord old) (dec_clock s)))=(r,t))in Next.
pose proof(YhwN _ _ _(M:mapped(set_var nv(panSem.Val(panSem.memory s addr)) (dec_clock s))) (YhwL(dec_clock s)old _ r t Next Good)Good)as B.
cbn[set_var panSem.set_locals dec_clock set_clock panSem.clock]in B;lia.
Qed.
Definition YhwP:N:=4+46*(3+YCz).
Theorem YhwQ {F}:@Yb7 F YE YsI YhwP.
Proof.
intros s r t k M E good W.
destruct(Ya4d YE(YCX nv)YJ0 42(proj2 insert_prices)s)as(j&Loop&Bound).
pose proof(YaDR _ _ _ _ _ Loop)as Work.
change(source_work YE YsI s=Some j)in Work;rewrite W in Work;injection Work as<-.
rewrite<-insert_shape in Bound;rewrite(proj1 insert_prices),E in Bound;cbn[snd]in Bound;pose proof(YhwO s r t M E good);unfold YhwP;lia.
Qed.
  Import Qkk Qbf Qs1 Qyx.
Definition YhwR(_:exp 64) (_:prog 64):=Some(46*(3+YCz)).
Lemma YhwS {F}:@loop_obligations YhwR F(Yh guestFn_htab_set).
Proof.
cbn[Yh guestFn_htab_set panLang.body loop_obligations];repeat split;intros extra H;injection H as<-.
change(@Yb7 F YE YsI(4+46*(3+YCz)));exact YhwQ.
Qed.
Definition YhwT f:=if bool_decide(f=strlit "memeq")then Some Yhw7 else YtL f.
Lemma YhwU {F}:@Yds F YhwT.
Proof.
intros f ps p sh n D;unfold YhwT;destruct(bool_decide _)eqn:E;[|exact(Yaud _ _ _ _ _ D)].
apply bool_decide_spec in E;subst f;rewrite Yhw6 in D;injection D as _<- _;intros[= <-];exact Ya59.
Qed.
Definition YhwV:=normal_quote_using YhwR YhwT(Yh guestFn_htab_set).
Definition YhwW:N:=YbsH YhwV.
Lemma YhwX:YhwV=Some YhwW.
Proof. vm_compute;reflexivity. Qed.
Theorem YhwY {F}:@Yb7 F YE(Yh guestFn_htab_set)YhwW.
Proof. exact(YBK _ _ YhwU _ _ YhwS YhwX). Qed.
End QrJ.
Module QsA.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QQ Qbt QdX QhP Qs1 Qa7u Qa7w Q7T QEs.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Ltac found:=vm_compute;reflexivity.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
  Lemma YhwZ F f ps body sh(P:list(panSem.v 64) ->panSem.v 64 ->Prop):FLOOKUP Yi f=Some(ps,(body,sh)) ->distinct(map fst ps)=true -> (forall(s t:state 64 F)vs v,mapped s ->env_is s(entry_env ps vs) ->(forall x u,assoc x(entry_env ps vs)=Some u ->FLOOKUP(locals s)x=Some u) ->List.map snd ps=List.map(shape_of(a:=64))vs ->evaluate(body,s)=(Some(panSem.Return v),t) ->P vs v) ->spec_ok F f(returns P).
Proof.
intros D Nd H ps' body' sh' D' s w vs kx kr M W L Sh[Hx Hr]r t k E Nt K.
rewrite D in D';injection D' as<- <- <-.
destruct r as[[]|];try exact(Hx k).
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEl|].
assert(A:forall x u,assoc x(entry_env ps vs)=Some u ->FLOOKUP(locals s)x=Some u).
{ intros x u Q;rewrite L;apply list_env;[|exact Q];unfold entry_env;rewrite zip_names;[exact Nd|].
rewrite length_map;pose proof(f_equal(@length _)Sh)as Z;rewrite !length_map in Z;exact Z. }
refine(Hr _ _ _(H s t vs _ M _ A Sh E)).
intros x u z Q R;pose proof(A x u Q);congruence.
Qed.
  Lemma Yhwa F f ps body sh n P:FLOOKUP Yi f=Some(ps,(body,sh)) ->@Yb7 F YE body n ->spec_ok F f(returns P) ->spec_ok F f(priced(fun _=>n)P).
Proof. intros D B R;apply YhsU;[|exact R];intros ps' body' sh' D' s vs M _ _ r t k;rewrite D in D';injection D' as<- <- <-;exact(B s r t k M). Qed.
Definition YEP lo hi(v:panSem.v 64):=match v with panSem.Val(Word c)=>lo<=w2n c/\w2n c<=hi|_=>False end.
Lemma Yhwb lo hi k:lo<=k ->k<=hi ->hi<wrap ->YEP lo hi(ValWord(n2w k)).
Proof. intros A B C;cbn[YEP ValWord];rewrite Y1W by lia;lia. Qed.
Theorem Yhwc F:spec_ok F(strlit "rlp_be_len") (priced(fun _=>113) (fun _=>YEP 0 8)).
Proof.
eapply Yhwa;[found|apply length_price|].
eapply YhwZ;[found|reflexivity|].
intros s t vs v M _ A Sh E;destruct vs as[|[[c]|?|? ?] [|? ?]];try discriminate Sh.
rewrite(YbHS s t c v(A(strlit "v")_ eq_refl)E).
pose proof(YbHZ 8 c);apply Yhwb;unfold wrap;lia.
Qed.
Lemma Yhwd {F}:@Yb7 F YE(Yh guestFn_rlp_list_header_len)128.
Proof.
refine(Ypu F[(strlit "rlp_header_len",Yfg 126)]5 _[strlit "payload_len"]_ _ _).
- apply specs_cons;[|exact specs_nil].
eapply YuX;[found|].
intros s r t k M E G W;refine((_:@Yb7 F YE(Yh guestFn_rlp_header_len)126)s r t k M E G W).
refine(Ypu F[(strlit "rlp_be_len",Yfg 113)]5 _[strlit "n"]_ _ _).
+apply specs_cons;[|exact specs_nil];eapply YuX;[found|apply length_price].
+intros vs w L;destruct vs as[|v[|? ?]];try discriminate L;unfold guestFn_rlp_header_len;walk;unfold after in*;lia.
- intros vs w L;destruct vs as[|v[|? ?]];try discriminate L;unfold guestFn_rlp_list_header_len;walk;unfold after in*;lia.
Qed.
Theorem Yhwe F:spec_ok F(strlit "rlp_list_header_len") (priced(fun _=>128) (fun _=>YEP 1 9)).
Proof.
eapply Yhwa;[found| |].
2:{ eapply YhwZ;[found|reflexivity|].
intros s t vs v M _ A Sh E;destruct vs as[|[[c]|?|? ?] [|? ?]];try discriminate Sh.
rewrite(YbHU s t c v(proj1 M) (A(strlit "payload_len")_ eq_refl)E).
pose proof(YbHa c);apply Yhwb;unfold wrap;lia. }
exact(@Yhwd F).
Qed.
Ltac paid:=unfold after,wrap in*;try lia.
Definition Yhwf n:N:=30+22*n.
Theorem Yhwg F:spec_ok F(strlit "rlp_put_be") (priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yhwf(w2n n)|_=>0 end) (fun _ _=>True)).
Proof.
eapply(body_ok F[]10);[exact(specs_nil)|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[v]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_put_be;walk;try solve[apply Hx;unfold Yhwf;paid].
apply(YeY(fun l _ a=>exists c v,l=[(strlit "i",ValWord c);(strlit "dst",ValWord d);(strlit "v",ValWord v);(strlit "n",ValWord n)] /\w2n c<=w2n n/\a+22*w2n c<=22*w2n n+10)).
- exists n,v;split;[reflexivity|paid].
- intros l w' a(c&u& -> &L&A);reduce;split;[apply Hx;unfold Yhwf;paid|split;intro G].
+walk;try solve[apply Hx;unfold Yhwf;paid].
all:apply YsW in G;cbn[word_cmp]in G;rewrite Ypa in G;apply N.ltb_lt in G;change(w2n(n2w 0:word 64))with 0 in G;assert(Q:w2n(c-n2w 1)%w=w2n c-1)by(apply sub_value;change(w2n(n2w 1:word 64))with 1;lia).
exists(c-n2w 1)%w;eexists;split;[reflexivity|rewrite Q;paid].
+walk;try solve[apply Hx;unfold Yhwf;paid];apply Hr;[unfold Yhwf;paid|exact I].
Qed.
  Ltac numbers:=unfold after,wrap,Yhwf,YOr,Ycp in*;lazy beta iota delta[YEP panSem.ValWord]in*.
Ltac spend Hx:=try solve[apply Hx;numbers;lia].
Definition written lo hi(d:word 64) (v:panSem.v 64):=w2n d<Ycp/\YEP lo hi v.
Lemma Yhwh(x:word 64)hi:w2n x<=hi ->hi+1<wrap ->1<=w2n(n2w 1+x)%w/\w2n(n2w 1+x)%w<=hi+1.
Proof. intros H L;rewrite sum_value;change(w2n(n2w 1:word 64))with 1;unfold wrap in*;lia. Qed.
Ltac tables:=repeat(apply specs_cons;[|]);[..|exact specs_nil].
Ltac below_top:=match goal with|- w2n ?x<_=>match goal with H:YrK x|- _=>pose proof(proj2(Yhvu x H));numbers;lia end end.
Definition YAL(vs:list(panSem.v 64)):word 64:=match vs with panSem.Val(Word d)::_=>d|_=>n2w 0 end.
Theorem Yhwi F:spec_ok F(strlit "rlp_write_header") (priced(fun _=>380) (fun vs v=>written 1 9(YAL vs)v)).
Proof.
eapply(body_ok F[(strlit "rlp_be_len",_);(strlit "rlp_put_be",_)]10);[tables;[exact(Yhwc F)|exact(Yhwg F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_write_header;walk;spend Hx.
all:apply Hr;[numbers;lia|unfold written,YAL;split;[below_top|]].
- refine(Yhwb 1 9 1 _ _ _);unfold wrap;lia.
- refine(Yhwh _ 8 _ _);[numbers;lia|unfold wrap;lia].
Qed.
Theorem Yhwj F:spec_ok F(strlit "rlp_encode_word") (priced(fun _=>380) (fun vs v=>written 1 9(YAL vs)v)).
Proof.
eapply(body_ok F[(strlit "rlp_be_len",_);(strlit "rlp_put_be",_)]10);[tables;[exact(Yhwc F)|exact(Yhwg F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_encode_word;walk;spend Hx.
all:apply Hr;[numbers;lia|unfold written,YAL;split;[below_top|]].
1,2:refine(Yhwb 1 9 1 _ _ _);unfold wrap;lia.
refine(Yhwh _ 8 _ _);[numbers;lia|unfold wrap;lia].
Qed.
Theorem Yhwk F:spec_ok F(strlit "rlp_encode_list_header") (priced(fun _=>390) (fun vs v=>written 1 9(YAL vs)v)).
Proof.
eapply(body_ok F[(strlit "rlp_write_header",_)]10);[tables;exact(Yhwi F)|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_encode_list_header;walk;spend Hx.
apply Hr;[numbers;lia|assumption].
Qed.
  Definition YiN(n:N):N:=300+20*N.min n Yg9.
Definition paid_copy(h:N) (d s n:word 64) (l:env) (w:world) (a:N):Prop:=exists c,l=[(strlit "i",ValWord c);(strlit "dst",ValWord d);(strlit "src",ValWord s);(strlit "n",ValWord n)] /\ (inside d(w2n c) /\w2n c<=w2n n) /\a<=h+20*w2n c.
Ltac Y1f:=to_bound;unfold after in*;match goal with I:inside ?d(w2n ?c),L:w2n ?c<=w2n ?n,A:_<=_+20*w2n ?c|- _<=YiN(w2n ?n)=>pose proof(Y3N d _ I);unfold YiN,Yg9 in*;lia end.
Ltac Yhwl h d s n:=apply(YeY(paid_copy h d s n)); [first[eexists;split;[reflexivity|split;[split;[first[assumption|left;reflexivity]|first[assumption|apply N.le_0_l]]|unfold after in*;first[lia|change(w2n(n2w 0:word 64))with 0;lia]]]] |intros ? ? ? (?c& -> & (?In& ?Le) & ?Co);reduce;split;[Y1f|split;intro]].
Ltac paid_next:=match goal with G:(if word_cmp asm.NotLower ?n(?c+n2w ?z)%w then _ else _)<>_,E:w2n(?c+n2w ?z)%w=_,I:inside ?d(w2n ?c+?z),Co:_<=_+_*_|- _=>eexists;split;[reflexivity|split;[split;[rewrite E;exact I|rewrite E;exact(Yhvz n c z E G)]|rewrite E;unfold after in*;lia]]end.
Ltac paid_round:=walk;try solve[Y1f];match goal with I:inside ?d(w2n ?c) |- _=>first[match goal with A:ordinaryDomain(d+c)%w,B:ordinaryDomain(d+(c+n2w 24))%w|- _=>destruct(Yhvy d c 24 32 I eq_refl eq_refl A B)as[?In' ?E']end|match goal with A:YrK(d+c)%w,B:YrK(d+(c+n2w 7))%w|- _=>destruct(copy_step d c 7 8 I eq_refl eq_refl A B)as[?In' ?E']end|match goal with A:ordinaryDomain(d+c)%w|- _=>destruct(Yhvy d c 0 8 I eq_refl eq_refl A)as[?In' ?E'];[rewrite(proj1 WORD_ADD_0);exact A|]end]end;paid_next.
Ltac paid_last d s n:=Yhwl 90 d s n; [walk;try solve[Y1f];match goal with A:YrK(d+?c)%w,G:_<>_,In:inside d(w2n ?c),Co:_<=_+_*_|- _=>destruct(copy_step d c 0 1 In eq_refl eq_refl A)as[In' E'];[rewrite(proj1 WORD_ADD_0);exact A|];apply YsW in G;cbn[word_cmp]in G;rewrite Ypa in G;apply N.ltb_lt in G;eexists;split;[reflexivity|rewrite E';split;[split;[exact In'|lia]|unfold after in*;lia]]end|walk;try solve[Y1f];match goal with Hr:forall v w' k,_ ->_ ->_|- _=>apply Hr end; [Y1f|unfold copied;match goal with G:_=n2w 0,In:inside d(w2n ?c) |- _=>apply Yyi in G;cbn[word_cmp]in G;rewrite Ypa in G;apply N.ltb_ge in G;replace(w2n n)with(w2n c)by lia;exact In end]].
Theorem Y8m F:spec_ok F(strlit "memcpy") (priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiN(w2n n)|_=>0 end)copied).
Proof.
apply(body_ok F[]30 _ _ _ _ _(specs_nil) (proj2 scan_code_lookup)eq_refl).
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[s]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_memcpy;open_step;walk;try solve[apply Hx;unfold after,YiN;lia].
- Yhwl 40 d s n;[paid_round|].
Yhwl 60 d s n;[paid_round|].
Yhwl 75 d s n;[paid_round|].
paid_last d s n.
- Yhwl 75 d s n;[paid_round|].
paid_last d s n.
Qed.
  Definition YNd(vs:list(panSem.v 64)) (v:panSem.v 64):=match vs with[panSem.Val(Word d);_;panSem.Val(Word n)]=>w2n d<Ycp/\match v with panSem.Val(Word c)=>1<=w2n c/\w2n n<=w2n c/\w2n c<=w2n n+9/\w2n d+w2n c<=Ycp+31|_=>False end|_=>False end.
Lemma equal_test(a b:word 64):(if word_cmp asm.Equal a b then n2w 1 else n2w 0:word 64)<>n2w 0 ->a=b.
Proof. intro H;apply YsW in H;exact(proj1(bool_decide_spec _)H). Qed.
Definition YsB(n:N):N:=800+20*N.min n Yg9.
Lemma Yhwm(d h n:word 64):w2n d<Ycp ->1<=w2n h ->w2n h<=9 ->inside(d+h)%w(w2n n) ->1<=w2n(h+n)%w/\w2n n<=w2n(h+n)%w/\w2n(h+n)%w<=w2n n+9/\w2n d+w2n(h+n)%w<=Ycp+31.
Proof.
intros D A B I;pose proof(Y3N _ _ I)as Sz;unfold Yg9 in Sz;rewrite(sum_value h n)by(unfold wrap;lia).
pose proof(sum_value d h ltac:(unfold wrap,Ycp in*;lia))as E;unfold inside in I;rewrite E in I;unfold YOr,Ycp in*;lia.
Qed.
Lemma one_byte(d:word 64):w2n d<Ycp ->1<=w2n(n2w 1:word 64) /\w2n(n2w 1:word 64)<=w2n(n2w 1:word 64) /\w2n(n2w 1:word 64)<=w2n(n2w 1:word 64)+9/\w2n d+w2n(n2w 1:word 64)<=Ycp+31.
Proof. change(w2n(n2w 1:word 64))with 1;lia. Qed.
Ltac base_known:=match goal with|- ?A/\_=>let D:=fresh "Dom" in assert(D:A)by first[below_top|assumption];split;[exact D|]end.
Ltac use_equal:=match goal with G:(if word_cmp asm.Equal ?n _ then _ else _)<>_|- _=>apply equal_test in G;subst n end.
Theorem Yhwn F:spec_ok F(strlit "rlp_encode_bytes") (priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsB(w2n n)|_=>0 end)YNd).
Proof.
eapply(body_ok F[(strlit "rlp_write_header",_);(strlit "memcpy",_)]10);[tables;[exact(Yhwi F)|exact(Y8m F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[s]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_encode_bytes;walk;try solve[apply Hx;unfold YsB,YiN in*;numbers;lia].
all:apply Hr;[unfold YsB,YiN in*;numbers;lia|unfold YNd].
all:try match goal with H:written _ _ _ _|- _=>unfold written,YAL in H;destruct H as[? H];lazy beta iota delta[YEP panSem.ValWord]in H;destruct H end.
all:base_known.
all:try solve[match goal with C:copied _ _|- _=>unfold copied in C;apply Yhwm;assumption end].
all:use_equal;refine(one_byte _ _);assumption.
Qed.
End QsA.
Module QcJH.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QdX QhP Qs1 QsA Qkk Qbt.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
  Definition half:N:=9223372036854775808.
Lemma Yhwo(a b:word 64):w2n a<half ->w2n b<half ->word_cmp asm.Less a b=(w2n a<?w2n b).
Proof.
intros A B;cbn[word_cmp];rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with half.
destruct(N.leb_spec half(w2n a));[lia|];destruct(N.leb_spec half(w2n b));[lia|].
destruct(N.ltb_spec(w2n a) (w2n b)),(Z.ltb_spec(Z.of_N(w2n a)) (Z.of_N(w2n b)));try reflexivity;lia.
Qed.
Lemma Yhwp(a b:word 64):w2n a<half ->half<=w2n b ->word_cmp asm.Less a b=false.
Proof.
intros A B;pose proof(Ykd b)as W;cbn[word_cmp];rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with half;change(dimword 64)with wrap.
destruct(N.leb_spec half(w2n a));[lia|];destruct(N.leb_spec half(w2n b));[|lia].
apply Z.ltb_ge;lia.
Qed.
Ltac numbers:=unfold after,wrap,half in*.
Lemma add_one(c:word 64):w2n c+1<wrap ->w2n(c+n2w 1)%w=w2n c+1.
Proof. intro H;rewrite sum_value;change(w2n(n2w 1:word 64))with 1;[reflexivity|exact H]. Qed.
Definition YVw:N:=1700.
Theorem Yhwq {F}:@Yb7 F YE(Yh guestFn_bal_sort_gt)YVw.
Proof.
refine(Ypu F[]12 _[strlit "a";strlit "b";strlit "kind"]_ specs_nil _).
intros vs w L;destruct vs as[|a[|b[|kind[|? ?]]]];try discriminate L;clear L.
assert(Loop:forall(len:word 64)w1 h kn,w2n len<=32 ->h<=60 ->(forall c w2 a0,a0<=70+45*w2n len ->kn[(strlit "k",ValWord c);(strlit "len",ValWord len);(strlit "a",a);(strlit "b",b);(strlit "kind",kind)]w2 a0) ->goes[]11(match Yh guestFn_bal_sort_gt with Seq _(Dec _ _ _(Seq _(Dec _ _ _(Seq q _))))=>q|_=>panLang.Skip end) [(strlit "k",ValWord(n2w 0));(strlit "len",ValWord len);(strlit "a",a);(strlit "b",b);(strlit "kind",kind)]w1 h(fun k=>k<=YVw) (fun _ _ k=>k<=YVw)kn(fun _ _ k=>k<=YVw)).
{ intros len w1 h kn Lb Hh Kn;unfold guestFn_bal_sort_gt,Yh,panLang.body.
apply(YeY(fun l _ a0=>exists c:word 64,l=[(strlit "k",ValWord c);(strlit "len",ValWord len);(strlit "a",a);(strlit "b",b);(strlit "kind",kind)] /\w2n c<=w2n len/\a0<=62+45*w2n c)).
- eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;numbers;lia].
- intros l w2 a0(c& -> &Lc&Co);reduce;split;[unfold YVw;numbers;lia|split;intro G].
+apply YsW in G;rewrite Yhwo in G by(unfold half;lia);apply N.ltb_lt in G.
walk;try solve[unfold YVw;numbers;lia].
assert(E:=add_one c ltac:(unfold wrap;lia)).
exists(c+n2w 1)%w;split;[reflexivity|rewrite E;numbers;lia].
+apply Kn;numbers;lia. }
unfold guestFn_bal_sort_gt;walk;try solve[unfold YVw;numbers;lia].
all:apply Loop;[vm_compute;discriminate|numbers;lia|intros c w2 a0 Q].
all:walk;unfold YVw;match type of Q with _<=70+45*w2n ?x=>change(w2n x)with 20 in Q||change(w2n x)with 32 in Q end;numbers;lia.
Qed.
Definition Yhwr:prog 64:=match Yh guestFn_sort_elems with Seq _(DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ q)_))))))=>q|_=>panLang.Skip end.
  Lemma Yhws(a b:bool):word_and(if word_cmp asm.NotEqual(n2w 0) (if a then n2w 1 else n2w 0:word 64)then n2w 1 else n2w 0) (word_and(if word_cmp asm.NotEqual(n2w 0) (if b then n2w 1 else n2w 0:word 64)then n2w 1 else n2w 0:word 64) (word_1comp(n2w 0)))<>n2w 0 ->a=true/\b=true.
Proof. destruct a,b;intro H;try(split;reflexivity);exfalso;apply H;apply w2n_11;vm_compute;reflexivity. Qed.
Definition Yhwt(v:panSem.v 64):N:=match v with panSem.Val(Word n)=>YiN(w2n n)|_=>0 end.
Definition Yhwu:specs:=[(strlit "bal_sort_gt",Yfg YVw);(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiN(w2n n)|_=>0 end)copied)].
Definition step_price(m:N):N:=m+YVw+100.
Definition YtX(m:N):N:=step_price m+200.
Definition YTi(m n:N):N:=YtX m*n+300.
Definition merge_state(base:env) (m:N) (Lf mid right:word 64) (h:N) (l:env) (_:world) (a:N):Prop:=exists i j k:word 64,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::(strlit "right",ValWord right)::(strlit "mid",ValWord mid)::(strlit "left",ValWord Lf)::base/\ (w2n Lf<=w2n i<=w2n mid/\w2n mid<=w2n j<=w2n right) /\a<=h+step_price m*(w2n i-w2n Lf+(w2n j-w2n mid)).
Definition YBN(n W:word 64) (src dst e kind:panSem.v 64):env:=[(strlit "width",ValWord W);(strlit "n",ValWord n);(strlit "src",src);(strlit "dst",dst);(strlit "esz",e);(strlit "kind",kind)].
Lemma lower_test(a b:word 64):(if word_cmp asm.Lower a b then n2w 1 else n2w 0:word 64)<>n2w 0 ->w2n a<w2n b.
Proof. intro H;apply YsW in H;cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_lt;exact H. Qed.
Lemma Yhwv(a b:word 64):(if word_cmp asm.Lower a b then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n b<=w2n a.
Proof. intro H;apply Yyi in H;cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_ge;exact H. Qed.
Ltac clamps:=repeat match goal with H:_<>n2w 0|- _=>apply lower_test in H|H:(if word_cmp asm.Lower _ _ then _ else _)=n2w 0|- _=>apply Yhwv in H end.
Ltac less_test:=match goal with G:(if word_cmp asm.Less _ _ then _ else _)<>_|- _=>apply YsW in G;rewrite Yhwo in G by(unfold half in*;lia);apply N.ltb_lt in G end.
Ltac paid_step:=match goal with Paid:?a<=_+?s*?x,T1:_+?s*?y+200<=_|- _=>assert(P1:s*x<=s*y)by(apply N.mul_le_mono_l;lia)end;unfold YTi,step_price,Yhwt,after in*;lia.
Ltac paid_more:=match goal with Paid:?a<=_+?s*?x,T1:_+?s*?y+200<=_|- _=>assert(P1:s*x+s<=s*y)by(rewrite<-N.mul_succ_r;apply N.mul_le_mono_l;lia)end.
Ltac Yhww:=unfold after in*;cbn[Yhwt]in*;unfold YTi,step_price in*;lia.
Ltac up1 c:=let E:=fresh "Up" in assert(E:=add_one c ltac:(unfold half,wrap in*;lia)).
Ltac placed:=match goal with|- merge_state _ _ _ _ _ _((_,panSem.Val(Word ?k'))::(_,panSem.Val(Word ?j'))::(_,panSem.Val(Word ?i'))::_)_ _=>try match i' with(?c+_)%w=>up1 c end;try match j' with(?c+_)%w=>up1 c end;exists i',j',k';split;[reflexivity|split;[split;lia|]]end;match goal with P1:?s*?x+?s<=_|- _<=_+?s*?z=>assert(Z:s*z=s*x+s)by(rewrite<-N.mul_succ_r;f_equal;lia);rewrite Z;clear Z end;Yhww.
Ltac merges base m L mid right n:=let h:=match goal with|- goes _ _ _ _ _ ?a _ _ _ _=>a end in apply(YeY(merge_state base m L mid right h)); [first[eexists _,_,_;split;[reflexivity|split;[split;lia|unfold after;lia]]|let F0:=fresh in idtac] |let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in let Co:=fresh "Paid" in intros ? ? ? (i&j&k& -> & ((? & ?) & (? & ?)) &Co);unfold YBN;reduce].
Ltac merges_again base m L n:=lazymatch goal with Paid:_<= ?h+step_price m*(w2n ?i-w2n L+(w2n ?j-w2n ?mid)),Hj:w2n ?j<=w2n ?right,T1:_+step_price m*(w2n ?right-w2n L)+200<=_|- _=>apply(YeY(merge_state base m L mid right(h+20))); [eexists _,_,_;split;[reflexivity|split;[split;split;assumption|unfold after in*;lia]] |clear dependent i;clear dependent j;let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in let Co:=fresh "Paid" in intros ? ? ? (i&j&k& -> & ((? & ?) & (? & ?)) &Co);unfold YBN;reduce;split;[paid_step|split;[intro;less_test;paid_more;walk;subst m;first[solve[Yhww]|placed]|intros _]]]end.
Theorem Yhwx(n W:word 64) (src dst e kind:panSem.v 64)w:w2n n<half ->0<w2n W<=half ->let m:=Yhwt e in goes Yhwu 40 Yhwr(YBN n W src dst e kind)w 0(fun k=>k<=YTi m(w2n n)) (fun _ _ k=>k<=YTi m(w2n n)) (fun l _ k=>k<=YTi m(w2n n) /\exists src' dst',l=YBN n(W*n2w 2)%w src' dst' e kind) (fun _ _ k=>k<=YTi m(w2n n)).
Proof.
intros Small Wide m.
unfold YBN,Yhwu;cbv beta iota delta[Yhwr guestFn_sort_elems Yh panLang.body].
open_step;split;[unfold YTi;numbers;lia|].
apply(YeY(fun l _ a=>exists L:word 64,l=(strlit "left",ValWord L)::YBN n W src dst e kind/\w2n L<=w2n n/\a<=20+YtX m*w2n L)).
- exists(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;numbers;lia].
- intros l w1 a(L& -> &Ln&Co);unfold YBN;reduce.
assert(Cn:a<=20+YtX m*w2n n)by nia.
split;[unfold YTi;numbers;lia|split;intro G].
+apply YsW in G;rewrite Yhwo in G by(unfold half in*;lia);apply N.ltb_lt in G.
assert(Tn:YtX m*w2n L+YtX m<=YtX m*w2n n)by nia.
walk.
all:try solve[unfold YTi;numbers;lia].
all:assert(S1:=sum_value L W ltac:(unfold half,wrap in*;lia));assert(S2:=sum_value n W ltac:(unfold half,wrap in*;lia)).
all:try assert(S3:=sum_value(L+W)%w W ltac:(clamps;unfold half,wrap in*;lia)).
all:clamps.
all:lazymatch goal with|- goes _ _ _((_,ValWord ?r)::_::_::(_,_)::(_,ValWord ?q)::_)_ _ _ _ _ _=>idtac|_=>idtac end.
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>assert(O1:w2n L<w2n mid)by lia;assert(O2:w2n mid<=w2n right)by lia;assert(O3:w2n right<=w2n n)by lia;clear S1 S2;try clear S3;assert(T1:YtX m*w2n L+step_price m*(w2n right-w2n L)+200<=YtX m*w2n right)by(unfold YtX;replace(w2n right)with(w2n L+(w2n right-w2n L))at 2 by lia;nia);assert(T2:YtX m*w2n right<=YtX m*w2n n)by(apply N.mul_le_mono_l;lia);merges(YBN n W src dst e kind)m L mid right n end end.
all:split;[try paid_step|split;[intro G2;apply Yhws in G2;destruct G2 as[G2 G3];rewrite Yhwo in G2,G3 by(unfold half in*;lia);apply N.ltb_lt in G2,G3|intros _]].
all:lazymatch goal with|- goes _ _ _ _ _ _ _ _ _ _=>idtac| |- _=>paid_more;walk;subst m;first[solve[Yhww]|placed]end.
all:merges_again(YBN n W src dst e kind)m L n.
all:merges_again(YBN n W src dst e kind)m L n.
all:walk;first[paid_step|eexists;split;[reflexivity|split;[assumption|paid_step]]].
+walk;first[unfold YTi;numbers;lia|eexists _,_;reflexivity].
Qed.
End QcJH.
Module QcJI.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QsA Qkk QcJH.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
    Definition rows_cap:N:=3888119741.
Definition few(n:word 64):Prop:=w2n n<=rows_cap \/half<=w2n n.
Lemma signed_true(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)<>n2w 0 ->w2n c<w2n n/\w2n n<half.
Proof.
intros C G;apply YsW in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[|rewrite Yhwp in G by assumption;discriminate G].
rewrite Yhwo in G by assumption;apply N.ltb_lt in G;split;assumption.
Qed.
Lemma signed_false(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n n<=w2n c \/half<=w2n n.
Proof.
intros C G;apply Yyi in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[left|right;exact H].
rewrite Yhwo in G by assumption;apply N.ltb_ge in G;exact G.
Qed.
Lemma prefix_step(d k e:word 64):inside d(w2n k*w2n e) ->15<w2n e ->inside(d+k*e)%w(w2n e) ->inside d((w2n k+1)*w2n e).
Proof.
intros P Pos In;destruct P as[Z|[Lo Hi]].
- assert(Zk:w2n k=0)by nia;assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In.
- destruct(N.eq_dec(w2n k)0)as[Zk|Nk].
{ assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In. }
assert(Ek:w2n(k*e)%w=w2n k*w2n e)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with wrap;unfold Ycp,wrap in*;lia).
assert(Ed:w2n(d+k*e)%w=w2n d+w2n k*w2n e)by(rewrite sum_value;rewrite Ek;[reflexivity|unfold Ycp,wrap in*;lia]).
right;unfold inside in In;rewrite Ed in In;split;[exact Lo|lia].
Qed.
Definition far_price:N:=190*Yg9+10000.
Lemma prefix_price(d k e:word 64):inside d(w2n k*w2n e) ->15<w2n e ->YtX(YiN(w2n e))*w2n k<=164*Yg9/\YiN(w2n e)<=300+20*Yg9.
Proof.
intros P Pos;apply Y3N in P;unfold YtX,step_price,YiN,YVw,Yg9 in*.
split;[|lia];assert(16*w2n k<=w2n k*w2n e)by nia.
assert(20*N.min(w2n e)31104957928*w2n k<=20*(w2n k*w2n e))by nia.
nia.
Qed.
  Definition far_state(base:env) (m:N) (dst e Lf lo mid right:word 64) (h:N) (l:env) (_:world) (a:N):Prop:=exists i j k:word 64,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::(strlit "right",ValWord right)::(strlit "mid",ValWord mid)::(strlit "left",ValWord Lf)::base/\ (w2n lo<=w2n i<=w2n mid/\w2n mid<=w2n j<=w2n right) /\(w2n k+w2n mid=w2n i+w2n j/\inside dst(w2n k*w2n e)) /\a<=h+YtX m*w2n Lf+step_price m*(w2n k-w2n Lf).
Lemma placed_one m h l a b k:a<=h+YtX m*l+step_price m*(k-l) ->l<=k ->b<=a+m+YVw+90 ->b<=h+YtX m*l+step_price m*(k+1-l).
Proof. intros A L B;replace(k+1-l)with(k-l+1)by lia;rewrite N.mul_add_distr_l,N.mul_1_r;unfold step_price in*;lia. Qed.
Lemma turn_cost m h l a k:a<=h+YtX m*l+step_price m*(k-l) ->l<=k ->a<=h+YtX m*k.
Proof.
intros A L;assert(step_price m*(k-l)<=YtX m*(k-l))by(apply N.mul_le_mono_r;unfold YtX;lia).
assert(YtX m*k=YtX m*l+YtX m*(k-l))by(rewrite<-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Lemma turn_done m h l a b k:a<=h+YtX m*l+step_price m*(k-l) ->l<k ->b<=a+10 ->h<=200 ->b<=20+YtX m*k.
Proof.
intros A L B Hh;assert(YtX m*(k-l)=step_price m*(k-l)+200*(k-l))by(unfold YtX;lia).
assert(YtX m*k=YtX m*l+YtX m*(k-l))by(rewrite<-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Ltac far_cost:=match goal with P:inside ?d(w2n ?k*w2n ?e),Pos:15<w2n ?e|- _=>let U:=fresh in let V:=fresh in destruct(prefix_price d k e P Pos)as[U V];try match goal with Pd:_<=_+YtX _*w2n ?l+step_price _*(w2n k-w2n ?l) |- _=>let Q:=fresh in assert(Q:=turn_cost _ _ _ _ _ Pd ltac:(lia));clear Pd end;unfold after in*;unfold far_price,Yg9,YVw in*;lia end.
Ltac far_placed:=match goal with|- far_state _ _ ?d ?e _ _ _ _ _((_,panSem.Val(Word(?k+_)%w))::(_,panSem.Val(Word ?j'))::(_,panSem.Val(Word ?i'))::_)_ _=>match goal with P:inside d(w2n k*w2n e),Pos:15<w2n e,In:copied _ _,Ek:w2n k+_=_+_|- _=>let Q:=fresh in let U:=fresh in assert(Q:=prefix_step d k e P Pos In);assert(U:=add_one k ltac:(unfold half,wrap in*;lia));try match i' with(?c+_)%w=>up1 c end;try match j' with(?c+_)%w=>up1 c end;exists i',j',(k+n2w 1)%w;split;[reflexivity|split;[split;lia|split;[rewrite U;split;[lia|exact Q]|rewrite U;eapply placed_one;[eassumption|lia|unfold after,YVw in*;lia]]]]end end.
Ltac far_round:=walk;first[solve[far_cost]|far_placed].
Ltac far_loop base m dst e L lo mid right h:=apply(YeY(far_state base m dst e L lo mid right h)); [first[eexists _,_,_;split;[reflexivity|split;[split;split;first[assumption|lia]|split;[split;[first[assumption|lia]|assumption]|first[unfold after in*;lia|rewrite N.sub_diag,N.mul_0_r;unfold after in*;lia]]]]] |repeat match goal with H:_<=_+YtX m*_+step_price m*_|- _=>clear H end;let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in let Co:=fresh "Paid" in intros ? ? ? (i&j&k& -> & ((? & ?) & (? & ?)) & (? & ?) &Co);unfold YBN;reduce;split;[far_cost|split]].
Theorem far_goes(n W:word 64) (src:panSem.v 64) (dst e:word 64) (kind:panSem.v 64)w:w2n n<half ->0<w2n W<=half ->15<w2n e ->goes Yhwu 40 Yhwr(YBN n W src(ValWord dst) (ValWord e)kind)w 0(fun k=>k<=far_price) (fun _ _ k=>k<=far_price) (fun l _ k=>k<=far_price/\inside dst(w2n n*w2n e) /\l=YBN n(W*n2w 2)%w(ValWord dst)src(ValWord e)kind) (fun _ _ k=>k<=far_price).
Proof.
intros Small Wide Pos.
unfold YBN,Yhwu;cbv beta iota delta[Yhwr guestFn_sort_elems Yh panLang.body].
open_step;split;[unfold far_price;numbers;lia|].
apply(YeY(fun l _ a=>exists L:word 64,l=(strlit "left",ValWord L)::YBN n W src(ValWord dst) (ValWord e)kind/\w2n L<=w2n n/\inside dst(w2n L*w2n e) /\a<=20+YtX(YiN(w2n e))*w2n L)).
- exists(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[lia|split;[left;reflexivity|numbers;lia]]].
- intros l w1 a(L& -> &Ln&InL&Co);unfold YBN;reduce.
split;[far_cost|split;intro G].
+less_test.
walk.
all:try solve[far_cost].
all:assert(S1:=sum_value L W ltac:(unfold half,wrap in*;lia));assert(S2:=sum_value n W ltac:(unfold half,wrap in*;lia)).
all:try assert(S3:=sum_value(L+W)%w W ltac:(clamps;unfold half,wrap in*;lia)).
all:clamps.
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>assert(O1:w2n L<w2n mid)by lia;assert(O2:w2n mid<=w2n right)by lia;assert(O3:w2n right<=w2n n)by lia;clear S1 S2;try clear S3;far_loop(YBN n W src(ValWord dst) (ValWord e)kind) (YiN(w2n e))dst e L L mid right(20+60)end end.
all:idtac "A".
all:try(intro G2;apply Yhws in G2;destruct G2 as[G2 G3];rewrite Yhwo in G2,G3 by(unfold half in*;lia);apply N.ltb_lt in G2,G3).
all:lazymatch goal with|- _ ->_=>intros _| |- _=>far_round end.
all:idtac "B".
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>far_loop(YBN n W src(ValWord dst) (ValWord e)kind) (YiN(w2n e))dst e L L mid right(20+60+20)end end.
all:lazymatch goal with|- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in*;lia]|unfold half in*;lia]end.
all:idtac "C".
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>far_loop(YBN n W src(ValWord dst) (ValWord e)kind) (YiN(w2n e))dst e L mid mid right(20+60+20+20)end end.
all:lazymatch goal with|- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in*;lia]|unfold half in*;lia]end.
all:idtac "D".
all:walk.
all:first[solve[far_cost]|match goal with|- exists L0:word 64,(_,panSem.Val(Word ?r))::_=_/\_=>exists r;split;[reflexivity|split;[assumption|]]end;match goal with Ek:w2n ?k+_=_+_,P:inside ?d(w2n ?k*_) |- inside ?d(w2n ?r*_) /\_=>assert(Er:w2n k=w2n r)by lia;rewrite<-Er;split;[exact P|eapply turn_done;[eassumption|lia|unfold after;lia|lia]]end].
+assert(Size:inside dst(w2n n*w2n e)).
{ assert(D:w2n n<=w2n L)by(apply signed_false in G;[lia|lia]).
replace(w2n n)with(w2n L)by lia;exact InL. }
walk;first[exact Size|far_cost|reflexivity].
Qed.
End QcJI.
Module QcJJ.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QsA Qkk QcJH.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
    Definition rows_cap:N:=3888119741.
Definition few(n:word 64):Prop:=w2n n<=rows_cap \/half<=w2n n.
Lemma signed_true(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)<>n2w 0 ->w2n c<w2n n/\w2n n<half.
Proof.
intros C G;apply YsW in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[|rewrite Yhwp in G by assumption;discriminate G].
rewrite Yhwo in G by assumption;apply N.ltb_lt in G;split;assumption.
Qed.
Lemma signed_false(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n n<=w2n c \/half<=w2n n.
Proof.
intros C G;apply Yyi in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[left|right;exact H].
rewrite Yhwo in G by assumption;apply N.ltb_ge in G;exact G.
Qed.
Lemma prefix_step(d k e:word 64):inside d(w2n k*w2n e) ->0<w2n e ->inside(d+k*e)%w(w2n e) ->inside d((w2n k+1)*w2n e).
Proof.
intros P Pos In;destruct P as[Z|[Lo Hi]].
- assert(Zk:w2n k=0)by nia;assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In.
- destruct(N.eq_dec(w2n k)0)as[Zk|Nk].
{ assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In. }
assert(Ek:w2n(k*e)%w=w2n k*w2n e)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with wrap;unfold Ycp,wrap in*;lia).
assert(Ed:w2n(d+k*e)%w=w2n d+w2n k*w2n e)by(rewrite sum_value;rewrite Ek;[reflexivity|unfold Ycp,wrap in*;lia]).
right;unfold inside in In;rewrite Ed in In;split;[exact Lo|lia].
Qed.
Definition far_price:N:=2400*Yg9+10000.
Lemma prefix_price(d k e:word 64):inside d(w2n k*w2n e) ->0<w2n e ->YtX(YiN(w2n e))*w2n k<=2320*Yg9/\YiN(w2n e)<=300+20*Yg9.
Proof.
intros P Pos;apply Y3N in P;unfold YtX,step_price,YiN,YVw,Yg9 in*.
split;[|lia];assert(w2n k<=w2n k*w2n e)by nia.
assert(20*N.min(w2n e)31104957928*w2n k<=20*(w2n k*w2n e))by nia.
nia.
Qed.
  Definition far_state(base:env) (m:N) (dst e Lf lo mid right:word 64) (h:N) (l:env) (_:world) (a:N):Prop:=exists i j k:word 64,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::(strlit "right",ValWord right)::(strlit "mid",ValWord mid)::(strlit "left",ValWord Lf)::base/\ (w2n lo<=w2n i<=w2n mid/\w2n mid<=w2n j<=w2n right) /\(w2n k+w2n mid=w2n i+w2n j/\inside dst(w2n k*w2n e)) /\a<=h+YtX m*w2n Lf+step_price m*(w2n k-w2n Lf).
Lemma placed_one m h l a b k:a<=h+YtX m*l+step_price m*(k-l) ->l<=k ->b<=a+m+YVw+90 ->b<=h+YtX m*l+step_price m*(k+1-l).
Proof. intros A L B;replace(k+1-l)with(k-l+1)by lia;rewrite N.mul_add_distr_l,N.mul_1_r;unfold step_price in*;lia. Qed.
Lemma turn_cost m h l a k:a<=h+YtX m*l+step_price m*(k-l) ->l<=k ->a<=h+YtX m*k.
Proof.
intros A L;assert(step_price m*(k-l)<=YtX m*(k-l))by(apply N.mul_le_mono_r;unfold YtX;lia).
assert(YtX m*k=YtX m*l+YtX m*(k-l))by(rewrite<-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Lemma turn_done m h l a b k:a<=h+YtX m*l+step_price m*(k-l) ->l<k ->b<=a+10 ->h<=200 ->b<=20+YtX m*k.
Proof.
intros A L B Hh;assert(YtX m*(k-l)=step_price m*(k-l)+200*(k-l))by(unfold YtX;lia).
assert(YtX m*k=YtX m*l+YtX m*(k-l))by(rewrite<-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Ltac far_cost:=match goal with P:inside ?d(w2n ?k*w2n ?e),Pos:0<w2n ?e|- _=>let U:=fresh in let V:=fresh in destruct(prefix_price d k e P Pos)as[U V];try match goal with Pd:_<=_+YtX _*w2n ?l+step_price _*(w2n k-w2n ?l) |- _=>let Q:=fresh in assert(Q:=turn_cost _ _ _ _ _ Pd ltac:(lia));clear Pd end;unfold after in*;unfold far_price,Yg9,YVw in*;lia end.
Ltac far_placed:=match goal with|- far_state _ _ ?d ?e _ _ _ _ _((_,panSem.Val(Word(?k+_)%w))::(_,panSem.Val(Word ?j'))::(_,panSem.Val(Word ?i'))::_)_ _=>match goal with P:inside d(w2n k*w2n e),Pos:0<w2n e,In:copied _ _,Ek:w2n k+_=_+_|- _=>let Q:=fresh in let U:=fresh in assert(Q:=prefix_step d k e P Pos In);assert(U:=add_one k ltac:(unfold half,wrap in*;lia));try match i' with(?c+_)%w=>up1 c end;try match j' with(?c+_)%w=>up1 c end;exists i',j',(k+n2w 1)%w;split;[reflexivity|split;[split;lia|split;[rewrite U;split;[lia|exact Q]|rewrite U;eapply placed_one;[eassumption|lia|unfold after,YVw in*;lia]]]]end end.
Ltac far_round:=walk;first[solve[far_cost]|far_placed].
Ltac far_loop base m dst e L lo mid right h:=apply(YeY(far_state base m dst e L lo mid right h)); [first[eexists _,_,_;split;[reflexivity|split;[split;split;first[assumption|lia]|split;[split;[first[assumption|lia]|assumption]|first[unfold after in*;lia|rewrite N.sub_diag,N.mul_0_r;unfold after in*;lia]]]]] |repeat match goal with H:_<=_+YtX m*_+step_price m*_|- _=>clear H end;let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in let Co:=fresh "Paid" in intros ? ? ? (i&j&k& -> & ((? & ?) & (? & ?)) & (? & ?) &Co);unfold YBN;reduce;split;[far_cost|split]].
Theorem far_goes(n W:word 64) (src:panSem.v 64) (dst e:word 64) (kind:panSem.v 64)w:w2n n<half ->0<w2n W<=half ->0<w2n e ->goes Yhwu 40 Yhwr(YBN n W src(ValWord dst) (ValWord e)kind)w 0(fun k=>k<=far_price) (fun _ _ k=>k<=far_price) (fun l _ k=>k<=far_price/\l=YBN n(W*n2w 2)%w(ValWord dst)src(ValWord e)kind) (fun _ _ k=>k<=far_price).
Proof.
intros Small Wide Pos.
unfold YBN,Yhwu;cbv beta iota delta[Yhwr guestFn_sort_elems Yh panLang.body].
open_step;split;[unfold far_price;numbers;lia|].
apply(YeY(fun l _ a=>exists L:word 64,l=(strlit "left",ValWord L)::YBN n W src(ValWord dst) (ValWord e)kind/\w2n L<=w2n n/\inside dst(w2n L*w2n e) /\a<=20+YtX(YiN(w2n e))*w2n L)).
- exists(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[lia|split;[left;reflexivity|numbers;lia]]].
- intros l w1 a(L& -> &Ln&InL&Co);unfold YBN;reduce.
split;[far_cost|split;intro G].
+less_test.
walk.
all:try solve[far_cost].
all:assert(S1:=sum_value L W ltac:(unfold half,wrap in*;lia));assert(S2:=sum_value n W ltac:(unfold half,wrap in*;lia)).
all:try assert(S3:=sum_value(L+W)%w W ltac:(clamps;unfold half,wrap in*;lia)).
all:clamps.
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>assert(O1:w2n L<w2n mid)by lia;assert(O2:w2n mid<=w2n right)by lia;assert(O3:w2n right<=w2n n)by lia;clear S1 S2;try clear S3;far_loop(YBN n W src(ValWord dst) (ValWord e)kind) (YiN(w2n e))dst e L L mid right(20+60)end end.
all:idtac "A".
all:try(intro G2;apply Yhws in G2;destruct G2 as[G2 G3];rewrite Yhwo in G2,G3 by(unfold half in*;lia);apply N.ltb_lt in G2,G3).
all:lazymatch goal with|- _ ->_=>intros _| |- _=>far_round end.
all:idtac "B".
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>far_loop(YBN n W src(ValWord dst) (ValWord e)kind) (YiN(w2n e))dst e L L mid right(20+60+20)end end.
all:lazymatch goal with|- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in*;lia]|unfold half in*;lia]end.
all:idtac "C".
all:match goal with|- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>far_loop(YBN n W src(ValWord dst) (ValWord e)kind) (YiN(w2n e))dst e L mid mid right(20+60+20+20)end end.
all:lazymatch goal with|- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in*;lia]|unfold half in*;lia]end.
all:idtac "D".
all:walk.
all:first[solve[far_cost]|match goal with|- exists L0:word 64,(_,panSem.Val(Word ?r))::_=_/\_=>exists r;split;[reflexivity|split;[assumption|]]end;match goal with Ek:w2n ?k+_=_+_,P:inside ?d(w2n ?k*_) |- inside ?d(w2n ?r*_) /\_=>assert(Er:w2n k=w2n r)by lia;rewrite<-Er;split;[exact P|eapply turn_done;[eassumption|lia|unfold after;lia|lia]]end].
+walk;first[far_cost|reflexivity].
Qed.
End QcJJ.
Module Qpi.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QdX QhP Qs1 QsA Qkk Qbt QsG.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
  Lemma add_one(c:word 64):w2n c+1<wrap ->w2n(c+n2w 1)%w=w2n c+1.
Proof. intro H;rewrite sum_value;change(w2n(n2w 1:word 64))with 1;[reflexivity|exact H]. Qed.
Lemma lower_test(a b:word 64):(if word_cmp asm.Lower a b then n2w 1 else n2w 0:word 64)<>n2w 0 ->w2n a<w2n b.
Proof. intro H;apply YsW in H;cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_lt;exact H. Qed.
Lemma fixed_spec F f ps body sh k n:FLOOKUP Yi f=Some(ps,(body,sh)) ->YtL f=Some k ->k<=n ->spec_ok F f(Yfg n).
Proof.
intros D Q L;eapply YuX;[exact D|].
intros s r t j M E Nt W;exact(N.le_trans _ _ _(Yaud _ _ _ _ _ D Q s r t j M E Nt W)L).
Qed.
Ltac arena:=eapply fixed_spec;[found|found|vm_compute;discriminate].
Lemma Yhwy F:spec_ok F(strlit "bswap64") (Yfg 200).
Proof. arena. Qed.
Lemma Yhwz F:spec_ok F(strlit "u256_limb") (Yfg 100).
Proof. arena. Qed.
Lemma YQi F:spec_ok F(strlit "alloc") (Yfg 100).
Proof. arena. Qed.
Lemma Yhx0 F:spec_ok F(strlit "heap_mark") (Yfg 100).
Proof. arena. Qed.
Lemma Yhx1 F:spec_ok F(strlit "heap_release") (Yfg 100).
Proof. arena. Qed.
Definition YRK(vs:list(panSem.v 64)):N:=match vs with[_;panSem.Val(Word n)]=>1000+200*w2n n|_=>1000 end.
Theorem Yhx2 F:spec_ok F(strlit "u256_from_be") (priced YRK(fun _ _=>True)).
Proof.
eapply(body_ok F[(strlit "bswap64",_)]40 _ _ _(Yh guestFn_u256_from_be));[tables;exact(Yhwy F)|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;cbn[YRK]in Hx,Hr.
unfold guestFn_u256_from_be;walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
all:apply(YeY(fun l _ a=>exists c x3 x2 x1 x0:word 64,l=[(strlit "i",ValWord c);(strlit "l3",ValWord x3);(strlit "l2",ValWord x2);(strlit "l1",ValWord x1);(strlit "l0",ValWord x0);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=w2n n/\a<=100+200*w2n c)); [eexists _,_,_,_,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold after;lia]|].
all:intros l w2 a(c&x3&x2&x1&x0& -> &Le&Co);reduce;split;[apply Hx;unfold after;lia|split;intro G].
all:try(apply lower_test in G;assert(E:=add_one c ltac:(pose proof(Ykd n);lia))).
all:walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;unfold after;lia].
Qed.
Lemma Yhx3 F:@Yb7 F YE(Yh guestFn_u256_byte_length)500.
Proof.
intros s r t j M E Nt W;refine(N.le_trans _ _ _(Yaud(strlit "u256_byte_length")_ _ _ 458 _ _ s r t j M E Nt W)_);[found|found|discriminate].
Qed.
Theorem Yhx4 F:spec_ok F(strlit "u256_byte_length") (priced(fun _=>500) (fun _=>YEP 0 32)).
Proof.
eapply(Yhwa F _ _(Yh guestFn_u256_byte_length));[found|apply Yhx3|].
eapply(YhwZ F _ _(Yh guestFn_u256_byte_length));[found|reflexivity|].
intros s t vs v M _ A Sh E;destruct(YbEY s t v(proj1 M)E)as(c& -> &L);unfold YEP,panSem.ValWord;lia.
Qed.
  Definition Yhx5:N:=10000.
Theorem Yhx6 F:spec_ok F(strlit "u256_to_be_min") (priced(fun _=>Yhx5) (fun _=>YEP 0 32)).
Proof.
eapply(body_ok F[(strlit "u256_byte_length",_);(strlit "u256_limb",_)]20 _ _ _(Yh guestFn_u256_to_be_min));[tables;[exact(Yhx4 F)|exact(Yhwz F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr];unfold Yhx5 in Hx,Hr.
destruct vs as[|a[|o[|? ?]]];try discriminate Sh.
assert(So:shape_of o=One)by(injection Sh;intros;congruence);destruct o as[[o]|?|? ?];try discriminate So;clear Sh So.
unfold guestFn_u256_to_be_min;walk;try solve[apply Hx;unfold after;lia].
match goal with H:YEP 0 32(panSem.Val(Word ?len)) |- goes _ _ _ _ ?w _ _ _ _ _=>unfold YEP in H;apply(YeY(fun l _ a0=>exists c:word 64,l=[(strlit "i",ValWord c);(strlit "len",ValWord len);(strlit "a",a);(strlit "out",ValWord o)] /\w2n c<=w2n len/\a0<=600+250*w2n c))end.
- eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold after;lia].
- intros l w2 a0(c& -> &Le&Co);reduce;split;[apply Hx;unfold after;lia|split;intro G].
+apply lower_test in G;assert(E:=add_one c ltac:(unfold wrap;lia)).
walk;try solve[apply Hx;unfold after;lia].
all:eexists;split;[reflexivity|rewrite E;unfold after;lia].
+walk;first[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|unfold YEP,panSem.ValWord;assumption]].
Qed.
Definition Yhx7:N:=13000.
Theorem Yhx8 F:spec_ok F(strlit "rlp_put_u256") (priced(fun _=>Yhx7) (fun vs v=>written 1 41(YAL vs)v)).
Proof.
eapply(body_ok F[(strlit "heap_mark",_);(strlit "alloc",_);(strlit "u256_to_be_min",_);(strlit "rlp_encode_bytes",_);(strlit "heap_release",_)]20 _ _ _(Yh guestFn_rlp_put_u256)); [tables;[exact(Yhx0 F)|exact(YQi F)|exact(Yhx6 F)|exact(Yhwn F)|exact(Yhx1 F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr];unfold Yhx7 in Hx,Hr.
destruct vs as[|[[d]|?|? ?] [|a[|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_put_u256;walk.
all:repeat match goal with H:YEP 0 32 _|- _=>unfold YEP in H end;repeat match goal with H:YNd _ _|- _=>unfold YNd in H;destruct H as(? & ? & ? & ? & ?)end.
all:first[apply Hx|apply Hr];unfold Yhx5,YsB,after in*;try lia.
unfold written,YEP,YAL,panSem.ValWord;split;[assumption|lia].
Qed.
End Qpi.
Module QcJK.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QsA Qkk QcJH QcJJ Qpi.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
  Lemma Yhx9(d k e:word 64):inside d(w2n k*w2n e) ->inside(d+k*e)%w(w2n e) ->inside d((w2n k+1)*w2n e).
Proof.
intros P In;destruct(N.eq_dec(w2n e)0)as[Z|Z];[left;rewrite Z;lia|].
destruct P as[Zk|[Lo Hi]].
- assert(Z0:w2n k=0)by nia;assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Z0;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Z0;replace((0+1)*w2n e)with(w2n e)by lia;exact In.
- destruct(N.eq_dec(w2n k)0)as[Zk|Nk].
{ assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In. }
assert(Ek:w2n(k*e)%w=w2n k*w2n e)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with wrap;unfold Ycp,wrap in*;lia).
assert(Ed:w2n(d+k*e)%w=w2n d+w2n k*w2n e)by(rewrite sum_value;rewrite Ek;[reflexivity|unfold Ycp,wrap in*;lia]).
destruct In as[Q|[_ In]];[contradiction|];rewrite Ed in In;right;split;[exact Lo|lia].
Qed.
Lemma YhxA c:ordinaryDomain c ->inside c 8.
Proof. intro H;right;exact(Yhvt c H). Qed.
Lemma YhxB(d c:word 64):inside d(w2n c*w2n(n2w 8:word 64)) ->w2n c<=rows_cap.
Proof. intro P;apply Y3N in P;change(w2n(n2w 8:word 64))with 8 in P;unfold Yg9,rows_cap in*;lia. Qed.
Definition key_rows(v:panSem.v 64):Prop:=match v with panSem.RStruct[panSem.Val(Word _);panSem.Val(Word n)]=>few n|_=>False end.
Definition YKX:N:=4000000000000.
Theorem YhxC F:spec_ok F(strlit "htab_keys") (priced(fun _=>YKX) (fun _=>key_rows)).
Proof.
eapply(body_ok F[(strlit "alloc",_);(strlit "memcpy",_)]20 _ _ _(Yh guestFn_htab_keys));[tables;[exact(YQi F)|exact(Y8m F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_htab_keys;walk;try solve[apply Hx;unfold YKX;numbers;lia].
match goal with|- goes _ _(While _ _) (_::(_,panSem.Val(Word ?ord))::(_,panSem.Val(Word ?ks))::(_,panSem.Val(Word ?out))::(_,panSem.Val(Word ?n))::(_,panSem.Val(Word ?st))::_) ?w1 _ _ _ _ _=>apply(YeY(fun l _ a=>exists c:word 64,l=[(strlit "i",ValWord c);(strlit "order",ValWord ord);(strlit "keys",ValWord ks);(strlit "out",ValWord out);(strlit "n",ValWord n);(strlit "stride",ValWord st);(strlit "t",ValWord t)] /\ (inside ord(w2n c*w2n(n2w 8:word 64)) /\inside out(w2n c*w2n st)) /\a<=200+(YiN(w2n st)+60)*w2n c)); [eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[split;left;reflexivity|unfold after;lia]]|generalize ord ks out n st;clear w H H0 H1 H2 H3;clear dependent w1;intros od kb ou m sd]end.
intros l w2 a(c& -> & (Io&Iu) &Co).
assert(Rc:=YhxB od c Io).
assert(Cu:(YiN(w2n sd)+60)*w2n c<=360*w2n c+20*Yg9).
{ apply Y3N in Iu;unfold YiN;assert(N.min(w2n sd)Yg9*w2n c<=w2n c*w2n sd)by nia;nia. }
assert(Cs:YiN(w2n sd)<=300+20*Yg9)by(unfold YiN;lia).
unfold rows_cap,YKX,Yg9 in*.
reduce;split;[apply Hx;unfold after;lia|split;intro G].
- walk;try solve[apply Hx;unfold after;lia].
match goal with A:ordinaryDomain _,B:copied _ _|- _=>assert(Io':=Yhx9 od c(n2w 8)Io(YhxA _ A));assert(Iu':=Yhx9 ou c sd Iu B)end.
assert(E:=add_one c ltac:(unfold wrap;lia)).
exists(c+n2w 1)%w;split;[reflexivity|rewrite E;split;[split;assumption|]].
rewrite N.mul_add_distr_l,N.mul_1_r;unfold after;lia.
- apply signed_false in G;[|unfold half;lia].
walk;first[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|unfold key_rows,few,rows_cap,half in*;lia]].
Qed.
End QcJK.
Module QcJL.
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
Import QaR Qe7 Qaz Qap QT QN QdX QhP QaFA Qmv QpF QaFD Qs1 QsA Qkk Qbf Qbt Qyx QcJH QyD QJ QU QaFG QaFH Qa6D QaEz QbZ Qb4 QQ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
  Definition YLw(r:N):N:=QaEz.row_cost Qa6D.YtH r 65.
Section Widths.
Context {F:Type}.
Lemma table_ok:@specs_ok F Yhwu.
Proof.
tables;[|exact(Y8m F)].
refine(YuX F(strlit "bal_sort_gt")_ _ _ _ _(Yhwq(F:=F)));vm_compute;reflexivity.
Qed.
Lemma YhxD(s:state 64 F)l x(w:word 64):env_is s l ->assoc x l=Some(ValWord w) ->(exists v,FLOOKUP(locals s)x=Some v) ->Ya s x w.
Proof. intros E A(v&U);unfold Ya;rewrite U;f_equal;exact(E _ _ _ A U). Qed.
Lemma YhxE(s:state 64 F)b:eval s(fst Qa6D.YtH)=Some b ->(exists v,FLOOKUP(locals s) (strlit "width")=Some v) /\(exists v,FLOOKUP(locals s) (strlit "n")=Some v).
Proof.
change(fst Qa6D.YtH)with(Cmp asm.Less(Var Local(strlit "width")) (Var Local(strlit "n")):exp 64);cbn[eval].
destruct(FLOOKUP(locals s) (strlit "width"));[|discriminate];destruct(FLOOKUP(locals s) (strlit "n"));[|destruct v as[[]|?|? ?];discriminate].
intros _;split;eexists;reflexivity.
Qed.
Theorem YhxF(s:state 64 F)n x src dst e kind:mapped s ->env_is s(YBN n(QaFG.YWs x)src dst e kind) ->w2n n<half ->x<=64 ->Qb4.Ybr s(Qa6D.YAu Qa6D.YtH) (YLw(YTi(Yhwt e) (w2n n))).
Proof.
intros M En Small Ex r t k E Nt K.
set(R:=YTi(Yhwt e) (w2n n)).
set(inv:=fun(st:state 64 F)d=>mapped st/\exists y a b,y<=64/\env_is st(YBN n(QaFG.YWs y)a b e kind) /\d=65-y).
eapply N.le_trans with(m:=QaEz.row_cost Qa6D.YtH R(65-x));[|unfold YLw,QaEz.row_cost;nia].
eapply(Yn7 YE(fst Qa6D.YtH) (snd Qa6D.YtH)inv R); [|split;[exact M|exists x,src,dst;auto]|exact E|exact Nt|exact K].
intros st d bit res u(Map&y&a&b&Bound&Env& ->)G Nz Fuel Run Good.
destruct(YhxE _ _ G)as[Dw Dn].
assert(Hw:=YhxD st _(strlit "width")_ Env eq_refl Dw);assert(Hn:=YhxD st _(strlit "n")_ Env eq_refl Dn).
destruct(N.eq_dec y 64)as[->|Ne].
{ change(QaFG.YWs 64)with(n2w 0:word 64)in Hw.
exfalso;apply Good;exact(QaFG.Ybsi(dec_clock st)u n bit res Hw Hn G Nz Run). }
destruct(YaB YE(snd Qa6D.YtH) (dec_clock st))as(h&Hh).
assert(Map':mapped(dec_clock st))by exact Map.
assert(W0:=YEl F(dec_clock st)).
pose proof(Yhwx n(YWs y)a b e kind {|wm:=memory(dec_clock st);wg:=FLOOKUP(globals(dec_clock st))|} Small(Ybsd y ltac:(lia)))as Step;cbv zeta in Step.
pose proof(goes_sound _ _ table_ok _ _ _ _ _ _ _ _ _ Map' Env W0 Step res u h Run Good Hh)as Out;rewrite N.add_0_l in Out.
split.
- intros h' Hh';rewrite Hh in Hh';injection Hh' as<-;destruct res as[[]|];cbn[outcome]in Out;try exact Out;try contradiction.
+destruct Out as(l' &w' &_&_&Q);exact Q.
+destruct Out as(w' &_&Q);exact Q.
+destruct Out as(l' &w' &_&_&Q&_);exact Q.
- destruct res as[[]|];cbn[outcome]in Out;try contradiction;try lia.
destruct Out as(l' &w' &E' &_&_&a' &b' & ->).
exists(65-N.succ y);split;[lia|split;[exact(YI _ _ _ _ Run Map')|]].
exists(N.succ y),a',b';split;[lia|split;[rewrite<-QaFG.Ybse;exact E'|reflexivity]].
Qed.
End Widths.
Definition YbTK:N:=YiN Yg9.
Definition YhxG:N:=YLw(YTi YbTK half).
Lemma YhxH v:Yhwt v<=YbTK.
Proof. destruct v as[[c]|?|? ?];cbn[Yhwt];unfold YbTK,YiN,Yg9;lia. Qed.
Lemma YhxI a b:a<=b ->YLw a<=YLw b.
Proof. unfold YLw,QaEz.row_cost;lia. Qed.
Lemma YhxJ a b n m:a<=b ->n<=m ->YTi a n<=YTi b m.
Proof. intros A B;unfold YTi,YtX,step_price;assert((a+YVw+100+200)*n<=(b+YVw+100+200)*m)by(apply N.mul_le_mono;lia);lia. Qed.
Section Whole.
Context {F:Type}.
Lemma YhxK(s:state 64 F):mapped s ->Ya s(strlit "width") (n2w 1) ->Qb4.Ybr s(Qa6D.YAu Qa6D.YtH)YhxG.
Proof.
intros M Wd.
destruct(FLOOKUP(locals s) (strlit "n"))as[v|]eqn:Nn;[destruct v as[a|?|? ?];[destruct a as[n]| |]|].
2-4:assert(G:eval s(fst YtH)=None)by(change(fst YtH)with(Cmp asm.Less(Var Local(strlit "width"))(Var Local(strlit "n")):exp 64);cbn[eval];rewrite Wd,Nn;reflexivity).
2-4:intros r t k E Nt W;unfold YAu in W;rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W;rewrite G in W;change(Some(YE(YAu YtH)+0)=Some k)in W;injection W as<-;unfold YhxG,YLw,row_cost;lia.
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- destruct(YhsT F s[strlit "src";strlit "dst";strlit "esz";strlit "kind"])as(vs&L&En);destruct vs as[|a[|b[|e[|kd[|? ?]]]]];try discriminate L.
assert(En':env_is s(YBN n(YWs 0)a b e kd)).
{ intros x v u A U;unfold YBN in A;cbn[assoc]in A.
destruct(Ydr x(strlit "width"))as[->|];[injection A as<-;unfold Ya in Wd;rewrite Wd in U;injection U as<-;reflexivity|].
destruct(Ydr x(strlit "n"))as[->|];[injection A as<-;rewrite Nn in U;injection U as<-;reflexivity|exact(En x v u A U)]. }
intros r t k E Nt W;eapply N.le_trans;[exact(YhxF s n 0 a b e kd M En' Small ltac:(discriminate)r t k E Nt W)|].
apply YhxI,YhxJ;[apply YhxH|lia].
- intros r t k E NT W;unfold YAu in W;rewrite YaR in W;cbn[work_layer]in W.
unfold Yan in W;rewrite(Ybsh s n _ Wd Nn),(Ybsl n Large)in W.
change(Some(YE(YAu YtH)+0)=Some k)in W;injection W as<-;unfold YhxG,YLw,row_cost;lia.
Qed.
Lemma YhxL:@Ybso F(Dec(strlit "width")One(Const(n2w 1))YbsE) (2+(1+(YhxG+3825909825659))).
Proof.
intros s r t k M E Nt W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V z o h;injection V as<-;set(st:=set_var(strlit "width")(ValWord(n2w 1))s).
apply(Yr7 st(YAu YtH)YbsD YhxG 3825909825659).
- apply YhxK;[exact M|unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros u Run out fin cost;refine(leaf_budget YbsD u YbsD 3825909825659 _ u out fin cost(reached_root _ _)_).
+vm_compute;reflexivity.
+exact(YI _ st _ _ Run M).
Qed.
Definition YhxM:=normal_quote_using(fun(_:exp 64) (_:prog 64)=>Some(YhxG-YE(YAu YtH)))YtL YbsC.
Definition YhxN:=YbsH YhxM.
Theorem YhxO:@Yb7 F YE(Yh guestFn_sort_elems)YhxN.
Proof.
change(@Ybso F YbsC YhxN);eapply Ybsv.
- unfold YbsC,Yh;cbn[guestFn_sort_elems panLang.body].
eapply Ybss;[exact YbsI|].
eapply Ybsr;[exact(ltac:(vm_compute;reflexivity):YtL(strlit "heap_mark")=Some 2)|].
eapply Ybsr;[exact(ltac:(vm_compute;reflexivity):YtL(strlit "alloc")=Some 84)|].
do 2 eapply Ybsq;exact YhxL.
- vm_compute;reflexivity.
Qed.
End Whole.
End QcJL.
Module QcJM.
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
Import QaR Qe7 Qaz QT QN QdX QhP QaFD Qs1 QsA Qkk QcJH QJ QU QbZ QcJL Qpi QcJK.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
Import Qad.
Definition YhxP(vs:list(panSem.v 64))(v:panSem.v 64):Prop:=match vs,v with[panSem.Val(Word n)],panSem.Val(Word p)=>w2n(Yab p n)<=w2n Yy|_,_=>False end.
Lemma YhxQ F:spec_ok F(strlit "alloc") (priced(fun _=>100)YhxP).
Proof.
intros ps body sh D s w vs kx kr M W L Sh[Hx Hr]r t k E Nt K.
assert(Le:k<=100).
{ pose proof(YQi F ps body sh D s w vs(fun k=>k<=100) (fun _ _ k=>k<=100)M W L Sh(conj(fun k H=>H) (fun _ _ k H _=>H))r t k E Nt K)as Out.
destruct r as[[]|];try exact Out;destruct Out as(? &_&H);exact H. }
destruct r as[[]|];try exact(Hx k Le).
pose proof D as D2;vm_compute in D2;injection D2 as Eps Eb _;subst ps;change(Yh guestFn_alloc=body)in Eb;subst body.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:Ya s(strlit "n")n).
{ unfold Ya;rewrite L,FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(YdX s t n _(proj1 M)N0 E)as(p&_&_&Bound& -> &_).
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEl|apply Hr;[exact Le|exact Bound]].
Qed.
Lemma YhxR(p n e:word 64):w2n(Yab p(n*e)%w)<=w2n Yy ->inside p(w2n n*w2n e) ->w2n n*w2n e<=251658240.
Proof.
intros Bound[Z|(L&U)];[lia|].
unfold YOr,Ycp in*.
change(w2n Yy)with 2952790016 in Bound;unfold Yab in Bound;rewrite w2n_align in Bound.
assert(E:w2n(n*e)%w=w2n n*w2n e).
{ rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
unfold word_add in Bound;rewrite !w2n_n2w,E in Bound;change(w2n(n2w 7:word 64))with 7 in Bound;change(dimword 64)with 18446744073709551616 in Bound.
rewrite !N.mod_small in Bound by lia;change(2^3)with 8 in Bound;pose proof(N.div_mod(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));lia.
Qed.
End QcJM.
Module QcJN.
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
Import QaR Qe7 Qaz Qap QT QN QdX QhP QaFD Qs1 QsA Qkk Qbt QcJH QJ QaFG Qa6D QaEz QbZ Qb4 QQ QcJL QcJI Qpi QcJK.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
Import Qad QcJM.
Definition short_price(r:N):N:=6000000000000.
Section Far.
Context {F:Type}.
Theorem widths_far(s:state 64 F)n x(src dst e:word 64)kind:mapped s ->env_is s(YBN n(YWs x) (ValWord src) (ValWord dst) (ValWord e)kind) ->w2n n<half ->x=0 ->w2n(Yab dst(n*e)%w)<=w2n Yy ->15<w2n e ->Qb4.Ybr s(Qa6D.YAu Qa6D.YtH) (short_price far_price).
Proof.
intros M En Small Ex Alloc Pos r t k E Nt K;subst x.
destruct(N.le_gt_cases(w2n n*w2n e)251658240)as[Fits|Large].
{ pose proof(YhxF(F:=F)s n 0(ValWord src) (ValWord dst) (ValWord e)kind M En Small ltac:(discriminate)r t k E Nt K)as B.
change(Yhwt(ValWord e))with(YiN(w2n e))in B.
refine(N.le_trans _ _ _ B _).
unfold YLw,QaEz.row_cost,YTi,YtX,step_price,YVw,YiN,short_price.
change(YE(Qa6D.YAu Qa6D.YtH))with 4.
pose proof(N.le_min_l(w2n e)Yg9);nia. }
set(R:=far_price).
set(inv:=fun(st:state 64 F) (d:N)=>st=s/\d=1).
eapply N.le_trans with(m:=QaEz.row_cost Qa6D.YtH R 1);[|vm_compute;discriminate].
eapply(Yn7 YE(fst Qa6D.YtH) (snd Qa6D.YtH)inv R); [|split;reflexivity|exact E|exact Nt|exact K].
intros st d bit res u(-> & ->)G Nz Fuel Run Good.
destruct(YaB YE(snd Qa6D.YtH) (dec_clock s))as(h&Hh).
assert(Map':mapped(dec_clock s))by exact M.
assert(W0:=YEl F(dec_clock s)).
pose proof(far_goes n(YWs 0) (ValWord src)dst e kind {|wm:=memory(dec_clock s);wg:=FLOOKUP(globals(dec_clock s))|} Small(Ybsd 0 ltac:(lia))Pos)as Step;cbv zeta in Step.
pose proof(goes_sound _ _ table_ok _ _ _ _ _ _ _ _ _ Map' En W0 Step res u h Run Good Hh)as Out;rewrite N.add_0_l in Out.
split.
- intros h' Hh';rewrite Hh in Hh';injection Hh' as<-;destruct res as[[]|];cbn[outcome]in Out;try exact Out;try contradiction.
+destruct Out as(l' &w' &_&_&Q);exact Q.
+destruct Out as(w' &_&Q);exact Q.
+destruct Out as(l' &w' &_&_&Q&_);exact Q.
- destruct res as[[]|];cbn[outcome]in Out;try contradiction;try lia.
destruct Out as(l' &w' &E' &_&_&Size& ->).
pose proof(YhxR _ _ _ Alloc Size);lia.
Qed.
End Far.
Lemma far_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->15<w2n e ->w2n(Yab dst(n*e)%w)<=w2n Yy ->loop_price(fst Qa6D.YtH) (snd Qa6D.YtH) [(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w(short_price far_price).
Proof.
intros Small Pos Alloc G s M En _.
assert(En':env_is s(YBN n(YWs 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YBN;cbn[assoc].
destruct(Ydr x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(Ydr x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(Ydr x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(Ydr x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(Ydr x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(Ydr x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
exact(widths_far(F:=G)s n 0 src dst e kind M En' Small eq_refl Alloc Pos).
Qed.
Definition far_sort:N:=short_price far_price+YiN Yg9+1000.
Definition sort_need(vs:list(panSem.v 64)):Prop:=match vs with[_;_;panSem.Val(Word e);_;_]=>15<w2n e|_=>True end.
Definition sort_table_full:specs:=[(strlit "heap_mark",Yfg 100);(strlit "alloc",priced(fun _=>100)YhxP);(strlit "heap_release",Yfg 100);(strlit "bal_sort_gt",Yfg YVw); (strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiN(w2n n)|_=>0 end)copied)].
Lemma sort_table_full_ok F:@specs_ok F sort_table_full.
Proof.
unfold sort_table_full;tables;[exact(Yhx0 F)|exact(YhxQ F)|exact(Yhx1 F)| |exact(Y8m F)].
refine(YuX F(strlit "bal_sort_gt")_ _ _ _ _(Yhwq(F:=F)));vm_compute;reflexivity.
Qed.
Definition loop_env(width dst src aux mark:panSem.v 64) (p n e:word 64) (kind tmp:panSem.v 64):env:= [(strlit "width",width);(strlit "dst",dst);(strlit "src",src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)].
Ltac free_loop:=match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(YeY(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base)); [eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i&j&k& ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs/\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yh guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
assert(Fs:exists C,C=short_price far_price)by(eexists;reflexivity);destruct Fs as(C&EC).
assert(Hc:forall c,YiN c<=YiN Yg9)by(intro c;unfold YiN;lia).
unfold far_sort in Hx,Hr;rewrite<-EC in Hx,Hr.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- apply(Yhvx C(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+rewrite EC;apply far_loop_price;cbn[YhxP]in*;assumption.
+intros h Hk;apply Hx;unfold after in*;lia.
+eexists _,_,_;reflexivity.
+intros l w2 b(x&y&z& ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
*walk.
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(YeY(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L& ->);reduce;split;[exact I|split;intro]]end.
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
*walk;repeat match goal with H:_<=YiN ?c|- _=>lazymatch c with Yg9=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
- apply(YeY(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp/\a<=800)).
+split;[reflexivity|unfold after;lia].
+intros l w2 a(-> &Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
*exfalso;apply YsW in G;rewrite Yhwp in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
*walk;repeat match goal with H:_<=YiN ?c|- _=>lazymatch c with Yg9=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
Qed.
Definition skeys_price:N:=YKX+far_sort+100.
Theorem sorted_keys_spec F:spec_ok F(strlit "sorted_keys32") (priced(fun _=>skeys_price) (fun _=>key_rows)).
Proof.
eapply(body_ok F[(strlit "htab_keys",_);(strlit "sort_elems",_)]20 _ _ _(Yh guestFn_sorted_keys32));[tables;[exact(YhxC F)|exact(sort_spec F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|tmp[|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_sorted_keys32;walk;try solve[apply Hx;unfold skeys_price,after;lia].
- exact(eq_refl:(15?=32)=Lt).
- apply Hr;[unfold skeys_price,after;lia|assumption].
Qed.
End QcJN.
Module QcJO.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QdX QhP Qs1 QrJ QsA Qkk Qbf Qbt QcJH QfO.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
  Definition with_price(l:decname ->option N)f0 q:decname ->option N:=fun f=>if bool_decide(f=f0)then q else l f.
Definition body_of f:=match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Lemma with_price_sound {F} l f0 q:@Yds F l ->(forall n,q=Some n ->@Yb7 F YE(body_of f0)n) ->@Yds F(with_price l f0 q).
Proof.
intros E H f ps p sh n D;unfold with_price;destruct(bool_decide _)eqn:B;[|exact(E _ _ _ _ _ D)].
apply bool_decide_spec in B;subst f;intro Q;pose proof(H n Q)as R;unfold body_of in R;rewrite D in R;exact R.
Qed.
Lemma set_body:body_of(strlit "htab_set")=Yh guestFn_htab_set.
Proof. vm_compute;reflexivity. Qed.
Definition set_literal:N:=51638118288547.
Lemma set_literal_sound {F}:@Yb7 F YE(Yh guestFn_htab_set)set_literal.
Proof. assert(E:YhwW=set_literal)by(vm_compute;reflexivity);rewrite<-E;exact YhwY. Qed.
Definition table_lookup:=with_price YhwT(strlit "htab_set") (Some set_literal).
Lemma table_lookup_sound {F}:@Yds F table_lookup.
Proof. apply with_price_sound;[exact YhwU|intros n[= <-];rewrite set_body;exact set_literal_sound]. Qed.
Definition ensure_price:N:=56906520540301.
Lemma ensure_checked:YmB table_lookup 2(Yh guestFn_bal_ensure_account)=Some ensure_price.
Proof. vm_compute;reflexivity. Qed.
Definition ensure_lookup:=with_price table_lookup(strlit "bal_ensure_account") (Some ensure_price).
Lemma ensure_body:body_of(strlit "bal_ensure_account")=Yh guestFn_bal_ensure_account.
Proof. vm_compute;reflexivity. Qed.
Lemma ensure_lookup_sound {F}:@Yds F ensure_lookup.
Proof. apply with_price_sound;[exact table_lookup_sound|intros n[= <-];rewrite ensure_body;exact(Y9M _ 2 table_lookup_sound _ _ ensure_checked)]. Qed.
Lemma counted_spec F f ps body sh k n:FLOOKUP Yi f=Some(ps,(body,sh)) ->YmB ensure_lookup 2 body=Some k ->k<=n ->spec_ok F f(Yfg n).
Proof.
intros D Q L;eapply YuX;[exact D|].
intros s r t j M E Nt W;exact(N.le_trans _ _ _(Y9M _ 2 ensure_lookup_sound _ _ Q s r t j M E Nt W)L).
Qed.
Ltac counted b:=eapply(counted_spec _ _ _(Yh b));[found|found|vm_compute;discriminate].
Definition get_price:N:=2000000000000.
Theorem YhxS F:spec_ok F(strlit "htab_get") (Yfg get_price).
Proof. counted guestFn_htab_get. Qed.
Theorem YhxT F:spec_ok F(strlit "htab_has") (Yfg get_price).
Proof. counted guestFn_htab_has. Qed.
Theorem add_read_spec F:spec_ok F(strlit "add_storage_read") (Yfg 200000000000000).
Proof. counted guestFn_add_storage_read. Qed.
Theorem add_touched_spec F:spec_ok F(strlit "add_touched_account") (Yfg 100000000000000).
Proof. counted guestFn_add_touched_account. Qed.
End QcJO.
Module QcJP.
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
Import QaR Qe7 Qaz Qap QT QN QdX QhP QaFD Qs1 QsA Qkk Qbt QcJH QJ QaFG Qa6D QaEz QbZ Qb4 QQ QcJL QcJJ Qpi QcJK.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
Section Far.
Context {F:Type}.
Theorem widths_far(s:state 64 F)n x(src dst e:word 64)kind:mapped s ->env_is s(YBN n(YWs x) (ValWord src) (ValWord dst) (ValWord e)kind) ->w2n n<half ->x<=64 ->0<w2n e ->Qb4.Ybr s(Qa6D.YAu Qa6D.YtH) (YLw far_price).
Proof.
intros M En Small Ex Pos r t k E Nt K.
set(R:=far_price).
set(inv:=fun(st:state 64 F)d=>mapped st/\exists y(a b:word 64),y<=64/\env_is st(YBN n(YWs y) (ValWord a) (ValWord b) (ValWord e)kind) /\d=65-y).
eapply N.le_trans with(m:=QaEz.row_cost Qa6D.YtH R(65-x));[|unfold YLw,QaEz.row_cost;nia].
eapply(Yn7 YE(fst Qa6D.YtH) (snd Qa6D.YtH)inv R); [|split;[exact M|exists x,src,dst;auto]|exact E|exact Nt|exact K].
intros st d bit res u(Map&y&a&b&Bound&Env& ->)G Nz Fuel Run Good.
destruct(YhxE _ _ G)as[Dw Dn].
assert(Hw:=YhxD st _(strlit "width")_ Env eq_refl Dw);assert(Hn:=YhxD st _(strlit "n")_ Env eq_refl Dn).
destruct(N.eq_dec y 64)as[->|Ne].
{ change(YWs 64)with(n2w 0:word 64)in Hw.
exfalso;apply Good;exact(Ybsi(dec_clock st)u n bit res Hw Hn G Nz Run). }
destruct(YaB YE(snd Qa6D.YtH) (dec_clock st))as(h&Hh).
assert(Map':mapped(dec_clock st))by exact Map.
assert(W0:=YEl F(dec_clock st)).
pose proof(far_goes n(YWs y) (ValWord a)b e kind {|wm:=memory(dec_clock st);wg:=FLOOKUP(globals(dec_clock st))|} Small(Ybsd y ltac:(lia))Pos)as Step;cbv zeta in Step.
pose proof(goes_sound _ _ table_ok _ _ _ _ _ _ _ _ _ Map' Env W0 Step res u h Run Good Hh)as Out;rewrite N.add_0_l in Out.
split.
- intros h' Hh';rewrite Hh in Hh';injection Hh' as<-;destruct res as[[]|];cbn[outcome]in Out;try exact Out;try contradiction.
+destruct Out as(l' &w' &_&_&Q);exact Q.
+destruct Out as(w' &_&Q);exact Q.
+destruct Out as(l' &w' &_&_&Q&_);exact Q.
- destruct res as[[]|];cbn[outcome]in Out;try contradiction;try lia.
destruct Out as(l' &w' &E' &_&_& ->).
exists(65-N.succ y);split;[lia|split;[exact(YI _ _ _ _ Run Map')|]].
exists(N.succ y),b,a;split;[lia|split;[rewrite<-Ybse;exact E'|reflexivity]].
Qed.
End Far.
Lemma far_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->0<w2n e ->loop_price(fst Qa6D.YtH) (snd Qa6D.YtH) [(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w(YLw far_price).
Proof.
intros Small Pos G s M En _.
assert(En':env_is s(YBN n(YWs 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YBN;cbn[assoc].
destruct(Ydr x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(Ydr x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(Ydr x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(Ydr x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(Ydr x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(Ydr x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
exact(widths_far(F:=G)s n 0 src dst e kind M En' Small ltac:(discriminate)Pos).
Qed.
Definition far_sort:N:=YLw far_price+YiN Yg9+1000.
Definition sort_need(vs:list(panSem.v 64)):Prop:=match vs with[_;_;panSem.Val(Word e);_;_]=>0<w2n e|_=>True end.
Definition sort_table_full:specs:=[(strlit "heap_mark",Yfg 100);(strlit "alloc",Yfg 100);(strlit "heap_release",Yfg 100);(strlit "bal_sort_gt",Yfg YVw); (strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiN(w2n n)|_=>0 end)copied)].
Lemma sort_table_full_ok F:@specs_ok F sort_table_full.
Proof.
unfold sort_table_full;tables;[exact(Yhx0 F)|exact(YQi F)|exact(Yhx1 F)| |exact(Y8m F)].
refine(YuX F(strlit "bal_sort_gt")_ _ _ _ _(Yhwq(F:=F)));vm_compute;reflexivity.
Qed.
Definition loop_env(width dst src aux mark:panSem.v 64) (p n e:word 64) (kind tmp:panSem.v 64):env:= [(strlit "width",width);(strlit "dst",dst);(strlit "src",src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)].
Ltac free_loop:=match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(YeY(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base)); [eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i&j&k& ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs/\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yh guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
assert(Fs:exists C,C=YLw far_price)by(eexists;reflexivity);destruct Fs as(C&EC).
assert(Hc:forall c,YiN c<=YiN Yg9)by(intro c;unfold YiN;lia).
unfold far_sort in Hx,Hr;rewrite<-EC in Hx,Hr.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- apply(Yhvx C(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+rewrite EC;apply far_loop_price;assumption.
+intros h Hk;apply Hx;unfold after in*;lia.
+eexists _,_,_;reflexivity.
+intros l w2 b(x&y&z& ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
*walk.
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(YeY(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L& ->);reduce;split;[exact I|split;intro]]end.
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
*walk;repeat match goal with H:_<=YiN ?c|- _=>lazymatch c with Yg9=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
- apply(YeY(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp/\a<=800)).
+split;[reflexivity|unfold after;lia].
+intros l w2 a(-> &Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
*exfalso;apply YsW in G;rewrite Yhwp in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
*walk;repeat match goal with H:_<=YiN ?c|- _=>lazymatch c with Yg9=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in*;lia.
Qed.
Definition skeys_price:N:=YKX+far_sort+100.
Theorem sorted_keys_spec F:spec_ok F(strlit "sorted_keys32") (priced(fun _=>skeys_price) (fun _=>key_rows)).
Proof.
eapply(body_ok F[(strlit "htab_keys",_);(strlit "sort_elems",_)]20 _ _ _(Yh guestFn_sorted_keys32));[tables;[exact(YhxC F)|exact(sort_spec F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|tmp[|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_sorted_keys32;walk;try solve[apply Hx;unfold skeys_price,after;lia].
- exact(eq_refl:(0?=32)=Lt).
- apply Hr;[unfold skeys_price,after;lia|assumption].
Qed.
End QcJP.
Module QcJQ.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QsA Qkk QcJH QcJJ QcJK Qpi QcJP QcJO.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
  Definition item_rate:N:=20000.
Definition slot_rate:N:=5000000000000000.
Definition list_rate:N:=slot_rate+100.
Definition account_rate:N:=slot_rate+200.
Definition account_base:N:=8000000000000000000000.
Definition account_cap:N:=account_base+2*account_rate*(Ycp+300).
Definition account_out(d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val(Word c)=>w2n d<Ycp/\1<=w2n c/\w2n d+w2n c<=Ycp+50/\k<=account_base+account_rate*w2n c|_=>False end.
Definition far_sort_cost:N:=4852995536578124.
Lemma far_sort_literal:far_sort=far_sort_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_affine n:YiN n<=300+20*n.
Proof. unfold YiN;lia. Qed.
Lemma string_affine n:YsB n<=800+20*n.
Proof. unfold YsB;lia. Qed.
Lemma string_cap n:YsB n<=800+20*31104957928.
Proof. unfold YsB,Yg9;lia. Qed.
Definition encode_table:specs:=[ (strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsB(w2n n)|_=>0 end)YNd); (strlit "rlp_encode_word",priced(fun _=>380) (fun vs v=>written 1 9(YAL vs)v)); (strlit "rlp_put_u256",priced(fun _=>Yhx7) (fun vs v=>written 1 41(YAL vs)v)); (strlit "rlp_list_header_len",priced(fun _=>128) (fun _=>YEP 1 9)); (strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YAL vs)v)); (strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiN(w2n n)|_=>0 end)copied); (strlit "heap_mark",Yfg 100);(strlit "heap_release",Yfg 100); (strlit "sorted_keys32",priced(fun _=>skeys_price) (fun _=>key_rows)); (strlit "htab_keys",priced(fun _=>YKX) (fun _=>key_rows)); (strlit "htab_get",Yfg get_price);(strlit "htab_has",Yfg get_price); (strlit "u256_from_be",priced YRK(fun _ _=>True)); (strlit "sort_elems",fun vs w kx kr=>sort_need vs/\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr)].
Lemma encode_table_ok F:@specs_ok F encode_table.
Proof.
unfold encode_table;tables;[exact(Yhwn F)|exact(Yhwj F)|exact(Yhx8 F)|exact(Yhwe F)|exact(Yhwk F)|exact(Y8m F) |exact(Yhx0 F)|exact(Yhx1 F)|exact(sorted_keys_spec F)|exact(YhxC F)|exact(YhxS F)|exact(YhxT F)|exact(Yhx2 F)|exact(sort_spec F)].
Qed.
  Definition near(x:word 64):Prop:=w2n x<=Ycp+100.
Lemma small_add(x:word 64)k:w2n x<=Ycp+1000 ->k<=1000 ->w2n(x+n2w k)%w=w2n x+k.
Proof. intros H K;rewrite sum_value;rewrite Y1W;unfold wrap,Ycp in*;lia. Qed.
Lemma cursor_add(x y:word 64):w2n x<=Ycp+1000 ->w2n y<=Ycp+1000 ->w2n(x+y)%w=w2n x+w2n y.
Proof. intros H K;apply sum_value;unfold wrap,Ycp in*;lia. Qed.
  Lemma close_list(b c h:word 64):w2n b<Ycp ->1<=w2n h<=9 ->w2n b+9<=w2n c ->w2n c<=Ycp+1000 ->let l:=(c-(b+n2w 9))%w in inside(b+h)%w(w2n l) ->w2n l=w2n c-w2n b-9/\w2n(b+(h+l))%w=w2n b+w2n h+(w2n c-w2n b-9) /\w2n(b+(h+l))%w<=Ycp+9.
Proof.
intros B H L C l In;assert(E9:=small_add b 9 ltac:(unfold Ycp in*;lia)ltac:(lia)).
assert(El:w2n l=w2n c-w2n b-9)by(unfold l;rewrite sub_value;rewrite E9;lia).
assert(Eh:w2n(b+h)%w=w2n b+w2n h)by(apply cursor_add;unfold Ycp in*;lia).
assert(Es:w2n(h+l)%w=w2n h+w2n l)by(apply cursor_add;unfold Ycp in*;lia).
assert(Et:w2n(b+(h+l))%w=w2n b+(w2n h+w2n l))by(rewrite<-Es;apply sum_value;rewrite Es;unfold wrap,Ycp in*;lia).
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
Ltac plain:=repeat match goal with|H:written _ _ _ ?v|- _=>is_var v;unfold written,YAL in H;destruct H as(? &_) |H:written _ _ _ _|- _=>unfold written,YAL,YEP,panSem.ValWord in H;destruct H as(? & ? & ?) |H:YEP _ _ _|- _=>unfold YEP,panSem.ValWord in H;destruct H as(? & ?) |H:YNd _ _|- _=>unfold YNd in H;destruct H as(? & ? & ? & ? & ?) |H:_<=YsB ?x|- _=>pose proof(N.le_trans _ _ _ H(string_cap x));apply(fun G=>N.le_trans _ _ _ G(string_affine x))in H|H:_<=YiN ?x|- _=>apply(fun G=>N.le_trans _ _ _ G(copy_affine x))in H end.
Ltac numerals:=rewrite ?skeys_literal in*;unfold after,account_cap,account_base,account_rate,list_rate,slot_rate,item_rate,Yhx7,get_price,YKX,far_sort_cost,Ycp in*.
Ltac paid Hx:=apply Hx;plain;numerals;lia.
Lemma steps_20:YsB(w2n(n2w 20:word 64))=1200.
Proof. vm_compute;reflexivity. Qed.
Lemma be_steps_32 x:YRK[x;ValWord(n2w 32)]=7400.
Proof. vm_compute;reflexivity. Qed.
  Fixpoint whiles(p:prog 64):list(prog 64):=match p with While _ _=>[p]|Seq a b=>whiles a++whiles b|If _ a b=>whiles a++whiles b|Dec _ _ _ q=>whiles q|DecCall _ _ _ _ q=>whiles q|_=>[]end.
Definition loop_at k p:=nth k(whiles p)panLang.Skip.
Definition inner k p:=match p with While _ q=>loop_at k q|_=>panLang.Skip end.
Definition account_loop k:=loop_at k(Yh guestFn_bal_encode_account).
Ltac show_loop:=cbv beta iota zeta delta[account_loop inner loop_at whiles List.app List.nth guestFn_bal_encode_account Yh panLang.body].
Ltac sums:=repeat match goal with| |- context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)by(sums;unfold Ycp in*;lia) | |- context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)by(sums;unfold Ycp in*;lia)end.
Ltac payload:=repeat match goal with H:_<=300+20*w2n(?c-(?b+n2w 9))%w|- _=>let E:=fresh "Lp" in assert(E:w2n(c-(b+n2w 9))%w=w2n c-(w2n b+9))by(rewrite sub_value;sums;lia);rewrite E in H;clear E;try match c with(_+_)%w=>let E2:=fresh "Lc" in eassert(E2:w2n c=_)by(sums;reflexivity);rewrite E2 in H;clear E2 end end.
Ltac closing b c h In:=let L1:=fresh "Len" in let L2:=fresh "New" in let L3:=fresh "Top" in destruct(close_list b c h ltac:(assumption)ltac:(lia)ltac:(sums;lia)ltac:(sums;unfold Ycp in*;lia)In)as(L1&L2&L3);try match c with(_+_)%w=>let E:=fresh "Sum" in eassert(E:w2n c=_)by(sums;reflexivity);rewrite E in L2 end.
Ltac norm:=repeat match goal with|H:w2n(?x+n2w ?k)%w<_|- _=>rewrite(small_add x k)in H by(sums;unfold Ycp in*;lia) |H:w2n(?x+?y)%w<_|- _=>rewrite(cursor_add x y)in H by(sums;unfold Ycp in*;lia)end.
Ltac norm_sum:=repeat match goal with H:?A<=Ycp+_|- _=>match A with|context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)in H by(sums;unfold Ycp in*;lia) |context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)in H by(sums;unfold Ycp in*;lia)end end.
Ltac close_one:=norm;norm_sum;match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_|- _=>unfold copied in In;closing b c h In;clear In end;match goal with N:w2n ?x=_+_+_,T:w2n ?x<=Ycp+9|- _=>generalize dependent x;intros end;try payload.
End QcJQ.
Module QcJR.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QsA Qkk QcJH QcJJ QcJK Qpi QcJP QcJO QcJQ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
  Definition YhxU(t o:word 64) (w:world):Prop:=w2n(Ygw w(t+n2w 24)%w)<=w2n o \/ordinaryDomain(Ygw w(t+n2w 48)+o*n2w 8)%w.
Definition item_result(v:panSem.v 64):Prop:=exists a b c:word 64,v=panSem.RStruct[panSem.Val(Word a);panSem.Val(Word b);panSem.Val(Word c)].
Definition YhxV:spec:=fun vs w kx kr=>(forall k,k<=100 ->kx k) /\forall v k,k<=100 ->item_result v ->(match vs with[panSem.Val(Word t);panSem.Val(Word o)]=>YhxU t o w|_=>True end) ->kr v w k.
Theorem item_ok F:spec_ok F(strlit "htab_item")YhxV.
Proof.
eapply(body_ok F[]20 _ _ _(Yh guestFn_htab_item));[exact specs_nil|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|[[o]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_htab_item;walk;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|eexists _,_,_;reflexivity|].
- left;match goal with H:_<>_|- _=>apply YsW in H;cbn[word_cmp]in H;rewrite Ypa in H end.
destruct(N.ltb_spec(w2n o) (w2n(Ygw w(t+n2w 24)%w)));[discriminate|assumption].
- right;assumption.
Qed.
  Definition laid(d:word 64) (k:N):Prop:=k=0 \/YOr<=w2n d/\w2n d+24*(k-1)+8<=Ycp.
Lemma YhxW(d c:word 64):laid d(w2n c) ->w2n c<1000000000000 ->ordinaryDomain(d+c*n2w 24)%w ->laid d(w2n c+1).
Proof.
intros L Small A;apply Yhvt in A.
assert(Ec:w2n(c*n2w 24)%w=w2n c*24)by(unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 24:word 64))with 24;apply N.mod_small;change(dimword 64)with wrap;unfold wrap;lia).
right;destruct L as[Z|[Lo Hi]].
- assert(E0:(c*n2w 24)%w=n2w 0)by(apply w2n_11;rewrite Ec,Z;reflexivity).
rewrite E0,(proj1 WORD_ADD_0)in A;rewrite Z;lia.
- assert(Es:w2n(d+c*n2w 24)%w=w2n d+w2n c*24)by(rewrite sum_value;rewrite Ec;[reflexivity|unfold wrap,Ycp in*;lia]).
rewrite Es in A;lia.
Qed.
Lemma YhxX d k:laid d k ->k<=rows_cap.
Proof. unfold laid,YOr,Ycp,rows_cap;lia. Qed.
End QcJR.
Module QcJS.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QsA Qkk QcJH QcJJ QcJK Qpi QcJP QcJO QcJQ QcJR.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
  Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_cap ->kx k) /\forall v w' k,account_out(YAL vs)v k ->kr v w' k.
Definition read_cost:N:=200000000000000.
Definition touch_cost:N:=100000000000000.
Definition list_table:specs:=[ (strlit "htab_item",YhxV);(strlit "add_storage_read",Yfg read_cost);(strlit "add_touched_account",Yfg touch_cost);(strlit "alloc",Yfg 100); (strlit "htab_keys",priced(fun _=>YKX) (fun _=>key_rows)); (strlit "sort_elems",fun vs w kx kr=>sort_need vs/\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr); (strlit "htab_get",Yfg get_price);(strlit "bal_encode_account",account_spec); (strlit "rlp_list_header_len",priced(fun _=>128) (fun _=>YEP 1 9)); (strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YAL vs)v))].
Definition list_loop k:=loop_at k(Yh guestFn_build_block_access_list_rlp).
Ltac show_list:=cbv beta iota zeta delta[list_loop inner loop_at whiles List.app List.nth guestFn_build_block_access_list_rlp Yh panLang.body].
Ltac titem:=match goal with H:item_result ?v|- _=>is_var v;destruct H as(? & ? & ? & ->)end.
Ltac third:=match goal with|- context[EL 2(?x::?y::?z::?l)]=>change(EL 2(x::y::z::l))with z;cbv beta iota end.
Ltac lwalk:=repeat first[third|match goal with|- YhxV _ _ _ _=>unfold YhxV;cbv beta iota| |- account_spec _ _ _ _=>unfold account_spec;cbv beta iota end|progress intros|titem|wstep].
Lemma YTz(c:word 64):w2n c<half ->w2n(c+n2w 1)%w=w2n c+1.
Proof. intro H;apply add_one;unfold half,wrap in*;lia. Qed.
Definition scan_rate:N:=300000000000000.
  Definition YnN(addrs tmp ar i cap sr:panSem.v 64):env:=[(strlit "addrs",addrs);(strlit "tmp",tmp);(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)].
  Theorem YhxY n t(ad m:panSem.v 64)total(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h -> (forall k,k<=h+400*(rows_cap+1) ->kx k) -> (forall j total' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "j",ValWord j)::(strlit "scap",ValWord(Ygw w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YnN va vt vr vi vc vs)w k) ->goes list_table(Nat.add 20 n) (inner 0(list_loop 2)) ((strlit "j",ValWord(n2w 0))::(strlit "scap",ValWord(Ygw w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::YnN va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn[Nat.add].
apply(YeY(fun l0 w0 a0=>w0=w/\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord(Ygw w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YnN va vt vr vi vc vs/\ inside(Ygw w(t+n2w 48)%w) (w2n j*w2n(n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0(-> &j&total' & -> &In&Co);unfold list_table,YnN;reduce.
pose proof(YhxB _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QcJJ.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=YTz j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:YhxU _ _ _|- _=>destruct R as[R|R];[exfalso;lia|apply YhxA in R;pose proof(Yhx9 _ _ _ In R)as In']end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Lemma YhxZ(d x y:word 64):(d+(x+y))%w=((d+y)+x)%w.
Proof. rewrite(proj1 WORD_ADD_COMM x y)||rewrite(WORD_ADD_COMM x y);rewrite ?WORD_ADD_ASSOC;reflexivity. Qed.
Theorem Yhxa n cp cnt(cl scap sc ad m:panSem.v 64)total j0(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h -> (forall k,k<=h+400*(rows_cap+1) ->kx k) -> (forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YnN va vt vr vi vc vs)w' k) ->w2n j0=0 ->goes list_table(Nat.add 20 n) (inner 1(list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::YnN va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn[Nat.add].
apply(YeY(fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YnN va vt vr vi vc vs/\ laid(cp+n2w 16)%w(w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0(j&total' & -> &In&Co);unfold list_table,YnN;reduce.
pose proof(YhxX _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QcJJ.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=YTz j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:ordinaryDomain(?c+(_+_))%w|- _=>rewrite YhxZ in R;pose proof(YhxW _ _ In ltac:(unfold rows_cap in*;lia)R)as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
End QcJS.
Module QcJT.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QdX QhP Qs1 QsA Qpi Qkk Qe4 Qbt.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
  Definition Yhxb:N:=13000.
Definition word_cost:N:=380.
Definition Yhxc:N:=622099159360.
Definition header_cost:N:=390.
Lemma Yhxd x k:k<=YsB x ->k<=622099159360.
Proof. unfold YsB,Yg9;lia. Qed.
Lemma Yhxe x k:k<=YiN x ->k<=622099158860.
Proof. unfold YiN,Yg9;lia. Qed.
Lemma Yhxf(x:word 64)k:0<=w2n x/\w2n x<=32 ->k<=YsB(w2n x) ->k<=1440.
Proof. unfold YsB,Yg9;lia. Qed.
Ltac closes:=match goal with Hx:forall k,k<=_ ->_ k|- _=>apply Hx end;repeat match goal with W:YEP 0 32(panSem.Val(Word ?x)),H:_<=YsB(w2n ?x) |- _=>apply(Yhxf x _ W)in H end;repeat match goal with H:_<=YsB _|- _=>apply Yhxd in H|H:_<=YiN _|- _=>apply Yhxe in H end;repeat match goal with H:YEP _ _(panSem.Val(Word _)) |- _=>lazy beta iota delta[YEP]in H end;unfold Yhwf,after,Yhx5 in*;lia.
Lemma Yhxg {F} T d p xs n:@QdX.specs_ok F T -> (forall vs w kx,length vs=length xs ->(forall k,k<=n ->kx k) ->goes T d p(ZIP(xs,vs))w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx)) ->@Yb7 F YE p n.
Proof. intros Ts H;apply(Ypu F T d p xs n Ts);intros vs w L;exact(H vs w(fun k=>k<=n)L(fun k K=>K)). Qed.
Lemma Yhxh F:@Yb7 F YE(Yh guestFn_rlp_put_u256)Yhxb.
Proof.
refine(Yhxg[(strlit "heap_mark",_);(strlit "alloc",_);(strlit "u256_to_be_min",_);(strlit "rlp_encode_bytes",_);(strlit "heap_release",_)]20 _[strlit "dst";strlit "v"]_ _ _);[tables;[exact(Yhx0 F)|exact(YQi F)|exact(Yhx6 F)|exact(Yhwn F)|exact(Yhx1 F)]|].
intros[|dst[|a[|? ?]]]w kx L Hx;try discriminate L;clear L;unfold Yhxb in Hx.
destruct dst as[[?]|?|? ?];unfold guestFn_rlp_put_u256;walk.
all:try closes.
Qed.
Lemma Yhxi F:@Yb7 F YE(Yh guestFn_rlp_encode_word)word_cost.
Proof.
refine(Yhxg[(strlit "rlp_be_len",_);(strlit "rlp_put_be",_)]20 _[strlit "dst";strlit "w"]_ _ _);[tables;[exact(Yhwc F)|exact(Yhwg F)]|].
intros[|dst[|a[|? ?]]]w kx L Hx;try discriminate L;clear L;unfold word_cost in Hx.
destruct dst as[[?]|?|? ?],a as[[?]|?|? ?];unfold guestFn_rlp_encode_word;walk.
all:try closes.
Qed.
Lemma Yhxj F:@Yb7 F YE(Yh guestFn_rlp_encode_list_header)header_cost.
Proof.
refine(Yhxg[(strlit "rlp_write_header",_)]20 _[strlit "dst";strlit "payload_len"]_ _ _);[tables;exact(Yhwi F)|].
intros[|dst[|a[|? ?]]]w kx L Hx;try discriminate L;clear L;unfold header_cost in Hx.
destruct dst as[[?]|?|? ?],a as[[?]|?|? ?];unfold guestFn_rlp_encode_list_header;walk.
all:try closes.
Qed.
Lemma Yhxk F:@Yb7 F YE(Yh guestFn_rlp_encode_bytes)Yhxc.
Proof.
refine(Yhxg[(strlit "rlp_write_header",_);(strlit "memcpy",_)]20 _[strlit "dst";strlit "src";strlit "n"]_ _ _);[tables;[exact(Yhwi F)|exact(Y8m F)]|].
intros[|dst[|a[|b[|? ?]]]]w kx L Hx;try discriminate L;clear L;unfold Yhxc in Hx.
destruct dst as[[?]|?|? ?],a as[[?]|?|? ?],b as[[?]|?|? ?];unfold guestFn_rlp_encode_bytes;walk.
all:try closes.
Qed.
End QcJT.
Module QcJU.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QsA Qkk QcJH QcJJ QcJK Qpi QcJP QcJO QcJQ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
Local Opaque YsB YRK.
  Definition items_env(j cs r w1 lp cnt:word 64) (sv l m slot i q slots sc mark p d ad acc tmp:panSem.v 64):env:= [(strlit "j",ValWord j);(strlit "cs",ValWord cs);(strlit "sv",sv);(strlit "r",ValWord r);(strlit "lp",ValWord lp);(strlit "n",ValWord cnt);(strlit "l",l);(strlit "m",m);(strlit "slot",slot);(strlit "i",i);(strlit "q",q); (strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem items_goes n lp cnt sv l m slot i q slots sc mark p d ad acc tmp cs0 r w0 w a(kx:N ->Prop)kb kn kr h:w2n r<=Ycp+60 ->w2n cs0=w2n r+9 ->a<=h -> (forall k,k<=h+item_rate*(Ycp+200) ->kx k) -> (forall j cs w1 w' k,w2n r+9<=w2n cs<=Ycp+100 ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->kn(items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (inner 0(account_loop 0)) (items_env(n2w 0)cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YeY(fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp/\w2n r+9<=w2n cs<=Ycp+100/\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold Ycp in*;lia|rewrite Hc,N.sub_diag;lia]].
- intros l0 w2 a0(j&cs&w1& -> &Fc&Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold item_rate,Ycp in*;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_|- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End QcJU.
Module QcJV.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QsA Qkk QcJH QcJJ QcJK Qpi QcJP QcJO QcJQ QcJU.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
Local Opaque YsB YRK.
  Definition slots_env(i q w1:word 64) (slots:panSem.v 64) (sc mark p:word 64) (d ad acc tmp:panSem.v 64):env:= [(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",ValWord sc);(strlit "mark",ValWord mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem slots_goes n ks cnt sc mark p d ad acc tmp q0 w0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Ycp+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Ycp+200) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Ycp+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn(slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w' k) ->goes encode_table(Nat.add 80 n) (account_loop 0) (slots_env(n2w 0)q0 w0(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YeY(fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp/\w2n p+9<=w2n q<=Ycp+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Ycp in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold slots_env,encode_table;rewrite far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,Ycp in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+wwalk.
all:rewrite ?be_steps_32 in*.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with|- sort_need _=>exact(eq_refl:(0?=40)=Lt)end).
all:idtac "left".
all:norm.
refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(a0+4860000000000000)_ _ _ _ _).
*sums;unfold Ycp in*;lia.
*sums;reflexivity.
*numerals;lia.
*intros k9 Hk;apply Hp;numerals;lia.
*idtac "after items";match goal with|- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=Ycp+41)by(sums;unfold Ycp in*;lia);generalize r1 Fr end.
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
End QcJV.
Module QcJW.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QsA Qkk QcJH QcJJ QcJK Qpi QcJP QcJO QcJQ QcJU QcJV.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
Local Opaque YsB YRK.
  Definition tail_env(kept:word 64) (rk sr hl4:panSem.v 64) (i q:word 64) (slots sc mark:panSem.v 64) (w1 p:word 64) (d ad acc tmp:panSem.v 64):env:= [(strlit "kept",ValWord kept);(strlit "rk",rk);(strlit "sr",sr);(strlit "hl4",hl4);(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Definition read_rate:N:=2000000000200.
Theorem reads_goes n ks cnt sr hl4 q slots sc mark w1 p d ad acc tmp w a(kx:N ->Prop)kb kn kr h:few cnt ->a<=h -> (forall k,k<=h+read_rate*(rows_cap+1) ->kx k) -> (forall i kept w' k,w2n kept<=rows_cap ->k<=h+10+read_rate*rows_cap ->kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 1) (tail_env(n2w 0) (panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q slots(ValWord sc)mark w1 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YeY(fun l0 _ a0=>exists i kept:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp/\w2n kept<=w2n i<=rows_cap/\a0<=h+read_rate*w2n i)).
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
Theorem kept_goes n ks cnt sr hl4 kept slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Ycp+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Ycp+200) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Ycp+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 2) (tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YeY(fun l0 _ a0=>exists i q w1:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp/\w2n p+9<=w2n q<=Ycp+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Ycp in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,Ycp in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+wwalk.
all:rewrite ?be_steps_32 in*.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:eexists _,_,_;split;[reflexivity|sums;split;[unfold Ycp in*;lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem balances_goes n lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Ycp+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Ycp+200) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Ycp+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 3) ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YeY(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=Ycp+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Ycp in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,Ycp in*;lia|split;intro G].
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
Theorem nonces_goes n lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Ycp+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Ycp+200) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Ycp+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 4) ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YeY(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=Ycp+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Ycp in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,Ycp in*;lia|split;intro G].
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
Theorem codes_goes n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Ycp+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Ycp+200) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Ycp+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 5) ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YeY(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=Ycp+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Ycp in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,Ycp in*;lia|split;intro G].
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
End QcJW.
Module QcJX.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QsA Qkk QcJH QcJJ QcJK Qpi QcJP QcJO QcJQ QcJU QcJV QcJW.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac runs Hx:=wwalk;try needs;rewrite ?be_steps_32 in*;plain;try payload;try solve[apply Hx;numerals;lia];try close_one;try solve[apply Hx;numerals;lia].
Lemma last_header(d np h st9:word 64):st9=(d+n2w 9)%w ->w2n d<Ycp ->1<=w2n h ->w2n h<=9 ->w2n st9+1<=w2n np ->w2n np<=Ycp+9 ->inside(d+h)%w(w2n(np-(d+n2w 9))%w) ->w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n st9) /\w2n d+w2n(h+(np-(d+n2w 9)))%w<=Ycp+9.
Proof.
intros ->D H1 H9 L T In;assert(E9:=small_add d 9 ltac:(unfold Ycp in*;lia)ltac:(lia)).
destruct(close_list d np h D(conj H1 H9)ltac:(lia)ltac:(unfold Ycp in*;lia)In)as(El&Et&Top).
cbv zeta in El,Et,Top.
assert(Eh:w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n(d+n2w 9)%w))by(rewrite(cursor_add h(np-(d+n2w 9))%w)by(unfold Ycp in*;lia);lia).
split;[exact Eh|rewrite Et in Top;rewrite Eh;lia].
Qed.
Ltac ending_with d np h st9 Ep In D H1 H9 Hr:=let E:=fresh "Eh" in let T:=fresh "Td" in unfold copied in In;destruct(last_header d np h st9 eq_refl D H1 H9 ltac:(lia)ltac:(lia)In)as(E&T);apply Hr;unfold account_out;rewrite E in*.
Ltac ending Hr:=lazymatch goal with D:w2n ?d<Ycp,Ep:w2n(?np-(?d+n2w 9))%w=w2n ?np-w2n ?st9,In:copied[panSem.Val(Word(?d+?h)%w);_;_]_,H1:1<=w2n ?h,H9:w2n ?h<=9|- _=>ending_with d np h st9 Ep In D H1 H9 Hr end.
Lemma vc_open T n p e0 w a kx kb kn kr:Yhvv p=false ->goes T(Datatypes.S n)p e0 w a kx kb kn kr ->QdX.vc T(goes T n)p e0 w a kx kb kn kr.
Proof. destruct p;cbn[Yhvv];intros L H;try discriminate L;exact H. Qed.
Ltac old_costs:=repeat match goal with H:?k<=_|- _=>is_var k;clear H end.
  Ltac stage base p a HP HA:=match goal with st9:=_:word 64|- _=>match goal with N:w2n ?np=_+_+_,T:w2n ?np<=Ycp+9|- goes _ _ _ _ _ ?a0 _ _ _ _=>assert(HP:w2n st9+1<=w2n np<=Ycp+9)by lia;assert(HA:a0<=base+list_rate*(w2n np-w2n st9))by(numerals;lia);clear N T;old_costs;revert HP HA;generalize a0;generalize np;intros p a HP HA end end.
Ltac seg thm Hx:=match goal with|- goes _ _ _ _ _ ?a0 _ _ _ _=>eapply thm with(h:=a0)end;[lia|sums;reflexivity|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
  Fixpoint after_loops(n:nat) (p:prog 64):prog 64:=match p with|Seq(While _ _)q=>match n with O=>q|S n=>after_loops n q end|Seq _ q=>after_loops n q|Dec _ _ _ q=>after_loops n q|DecCall _ _ _ _ q=>after_loops n q|_=>panLang.Skip end.
Definition codes_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 5(Yh guestFn_bal_encode_account))in exact p).
Definition kept_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 2(Yh guestFn_bal_encode_account))in exact p).
Definition reads_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 1(Yh guestFn_bal_encode_account))in exact p).
Ltac joins_with G:=cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,codes_rest,kept_rest,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;reduce in G;exact G.
Theorem codes_end n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<Ycp ->w2n(d+n2w 9)%w+1<=w2n p<=Ycp+9 ->w2n p+9<=w2n q<=Ycp+50 ->a<=7776600000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) -> (forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 60 n)codes_rest((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PD FqV CkV Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
all:match goal with N:w2n ?np=_+_+_,T:w2n ?np<=Ycp+9|- _=>let Ep:=fresh "Ep" in assert(Ep:w2n(np-(d+n2w 9))%w=w2n np-w2n st9)by(apply sub_value;change(w2n st9<=w2n np);lia);rewrite ?Ep in*end.
all:try solve[apply Hx;numerals;lia].
all:ending Hr.
all:try(split;[assumption|split;[lia|split;[lia|numerals;lia]]]).
Qed.
  Theorem kept_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<Ycp ->w2n(d+n2w 9)%w+1<=w2n p<=Ycp+9 ->w2n p+9<=w2n q<=Ycp+50 ->a<=7776310000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) -> (forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 170 n)kept_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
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
End QcJX.
Module QcJY.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QsA Qkk QcJH QcJJ QcJK Qpi QcJP QcJO QcJQ QcJU QcJV QcJW QcJX.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<Ycp ->w2n(d+n2w 9)%w+1<=w2n p<=Ycp+9 ->a<=7776300000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w) -> (forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 180 n)reads_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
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
match goal with P:YNd _ _|- goes _ _ _((_,_)::(_,panSem.Val(Word(?p+_)%w))::(_,panSem.RStruct[panSem.Val(Word ?ks);panSem.Val(Word ?cnt)])::(_,panSem.Val(Word ?sc))::(_,panSem.Val(Word ?mark))::(_,panSem.Val(Word ?w0))::_) ?w' ?a _ _ _ _=>assert(Fp:w2n st9<Ycp/\w2n st9+1<=w2n p<=Ycp+31)by(plain;split;[assumption|rewrite cursor_add by(unfold Ycp in*;lia);lia]);assert(Ha:a<=10000000000000000+list_rate*(w2n p-w2n st9))by(plain;numerals;lia);revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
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
End QcJY.
Module QcJZ.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QdX QhP Qs1 QsA Qkk Qbt QcJH QcJJ QcJK Qpi QcJP QcJO QcJQ QcJR QcJS QcJT QcJY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
  Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Definition Yvd:N:=6000000000000.
Theorem Yhxl n x y total vt vr vc vs w a(kx:N ->Prop)kb kn kr h:few y ->a<=h -> (forall k,k<=h+Yvd*(rows_cap+1) ->kx k) -> (forall i total' w' k,k<=h+10+Yvd*rows_cap ->kn((strlit "total",ValWord total')::YnN(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->goes list_table(Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::YnN(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(YeY(fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::YnN(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=rows_cap/\a0<=h+Yvd*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold rows_cap;split;lia].
- intros l0 w2 a0(i&total' & -> &Ir&Co);unfold list_table,YnN;reduce.
split;[apply Hx;unfold after,Yvd,rows_cap in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QcJJ.signed_true i _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=rows_cap)by(destruct Few;[lia|unfold half in*;lia]).
assert(Ei:=YTz i ltac:(unfold rows_cap,half in*;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yvd,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply YhxY with(h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,Yvd,rows_cap,get_price in*;lia|]end.
intros j t2 k9 Ck;unfold YnN,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yvd,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply Yhxa with(h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,Yvd,rows_cap,get_price in*;lia| |reflexivity]end.
intros j3 t3 w3 k8 Ck3;unfold YnN,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yvd,rows_cap,get_price in*;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,Yvd,get_price,rows_cap in*;split;lia].
+apply Hn;unfold after,Yvd,rows_cap in*;lia.
Qed.
Definition account_turn:N:=8000000010000000000000.
Definition Yhxm:N:=account_turn*rows_cap+account_rate*(Ycp+100)+2*account_cap.
Definition YRF(p buf total:word 64) (addrs vt vr vi vc vs:panSem.v 64):env:=(strlit "p",ValWord p)::(strlit "buf",ValWord buf)::(strlit "total",ValWord total)::YnN addrs vt vr vi vc vs.
Theorem Yhxn n x y total buf p0 vt vr vc vs w a(kx:N ->Prop)kb kn kr h:few y ->a<=h -> (forall k,k<=h+Yhxm ->kx k) -> (forall i p w' k,k<=h+Yhxm ->kn(YRF p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->goes list_table(Nat.add 60 n) (list_loop 3) (YRF p0 buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(YeY(fun l0 _ a0=>exists i p:word 64,l0=YRF p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=rows_cap/\ (p=p0 \/w2n p0<=w2n p<=Ycp+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[unfold rows_cap;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0(i&p& -> &Ir&Pp&Co);unfold list_table,YRF,YnN;reduce.
assert(Gap:w2n p-w2n p0<=Ycp+50)by(destruct Pp as[->|?];lia).
assert(Turn:account_turn*w2n i<=account_turn*rows_cap)by(apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,Yhxm,account_turn,account_cap,account_base,account_rate,slot_rate,Ycp in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QcJJ.signed_true i _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=rows_cap)by(destruct Few;[lia|unfold half in*;lia]).
assert(Ei:=YTz i ltac:(unfold rows_cap,half in*;lia)).
lwalk.
all:repeat match goal with O:account_out _ ?v _|- _=>unfold account_out,YAL in O;first[is_var v;destruct v as[[?]|?|? ?];try contradiction|destruct O as(? & ? & ? & ?)]end.
all:try solve[apply Hx;unfold after,Yhxm,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,Ycp in*;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,Yhxm,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,Ycp in*;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by(unfold Ycp in*;lia);split;[right;destruct Pp as[->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,Ycp in*;destruct Pp as[->|?];lia.
+apply Hn;unfold after,Yhxm,account_turn,account_cap,account_base,account_rate,slot_rate,Ycp in*;lia.
Qed.
Definition Yhxo:N:=32000000000000000000000000000000.
Ltac small_sums:=unfold Yhxm,after,far_sort_cost,Yvd,rows_cap,get_price,YKX,Yhxm,account_turn,account_cap,account_base,account_rate,slot_rate,Ycp in*;lia.
Definition list_tail:prog 64:=match Yh guestFn_build_block_access_list_rlp with Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(Seq _ t)))))))=>t|_=>panLang.Skip end.
Theorem Yhxp ar i cap sr w(kx:N ->Prop):(forall k,k<=Yhxo ->kx k) ->goes list_table 150 list_tail[(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intro Hx;unfold Yhxo in Hx;unfold list_table;rewrite far_sort_literal.
cbv beta iota zeta delta[list_tail guestFn_build_block_access_list_rlp Yh panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;small_sums].
all:try needs.
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply Yhxl with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;small_sums|]end.
intros iA tA wA kA CA;unfold YnN,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;small_sums].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply Yhxn with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;small_sums|]end.
intros iB pB wB kB CB;unfold YRF,YnN,panSem.ValWord;cbv beta iota.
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
Theorem list_table_ok F:@QdX.specs_ok F list_table.
Proof.
unfold list_table;tables.
- exact(item_ok F).
- exact(add_read_spec F).
- exact(add_touched_spec F).
- exact(YQi F).
- exact(YhxC F).
- exact(sort_spec F).
- exact(YhxS F).
- exact(account_ok F).
- exact(Yhwe F).
- exact(Yhwk F).
Qed.
Theorem Yhxq F:@Yb7 F YE list_tail Yhxo.
Proof.
refine(Yhxg list_table 150 _[strlit "ar";strlit "i";strlit "cap";strlit "sr"]_(list_table_ok F)_).
intros[|ar[|i[|cap[|sr[|? ?]]]]]w kx L Hx;try discriminate L;exact(Yhxp ar i cap sr w kx Hx).
Qed.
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
Import QN QT QU Qaa Qa1 Qbb QfR QZ Qdb Qag QaP Qat QZ0.
Import alignment.
Import Qau Qa8.
Import QG.
Import QN QT QU QZ Qaa QQ Qab Qa1 Qgb Qi7 QJ QaP Qat QZ0.
Import SourceSemantics.
Import extra.
Import Qi7.
Import Qh5 Qa6 Qao Qgn QdL Qrl Q6M Q8y QXJ Qg7 QaBb QaT.
Import Qeg QmM Qhl Qgv Qj7 Qh7.
Import Base.
Import Qmk QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qac ProtectedGlobal.
Import QbL.
Import QaM QaH Qfv Qo3 QsC Qfy.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdB QG Qau QBR QAN QQ.
Import QcIz QcIv Qey Qw6 QcJ0.
Import QZ0 Qat.
Import QcJ2 QcJ3 QcJ4.
Import QcJ7 Qab.
Import QcJ9 Q2f Qi7.
Import QcJA.
Import QcJB QcJC.
Import QcJD QT.
Import QcJE QcJ0 QcJF QHG Qag QJ.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation block_field k:=(panLang.Load One(Op asm.Add[Var Global(strlit "bs");panLang.Const(n2w k)])).
Definition Yhxr:prog 64:=Dec(strlit "ar")One(block_field 8) (Seq(Assign Local(strlit "cap")(panLang.Load One(Op asm.Add[Var Local(strlit "ar");panLang.Const(n2w 24)]))) (Seq(Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq touched_loop access_tail))).
Definition first_part:prog 64:=Dec(strlit "sr")One(block_field 24) (Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "sr");panLang.Const(n2w 24)])) (Dec(strlit "i")One(panLang.Const(n2w 0))(Seq read_loop Yhxr))).
Lemma Yhxs:listbody=first_part.
Proof. reflexivity. Qed.
Lemma one_shape {F}(s:state 64 F)e v:eval s(panLang.Load One e)=Some v ->One=shape_of v.
Proof. intros Ev;destruct(Yg4 s e v Ev)as(w& ->);reflexivity. Qed.
Lemma field_word {F}(s:state 64 F)bs k v:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->eval s(block_field k)=Some v ->v=Val(Yl s bs k).
Proof. intros G Ev;exact(YhuS s _ _ v(YhuQ s(Var Global(strlit "bs"))_ bs G)Ev). Qed.
  Theorem Yhxt {F}(X Y:word 64->N->Prop)(start en z:state 64 F)v hp acc rows R out Q parts records zones bs r8 r24:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->Ypz X en hp acc rows R out Q ->Yz7 X Y en hp acc rows R Q parts records zones ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->Yl en bs 8=Word(Yq r8) ->Yl en bs 24=Word(Yq r24) ->YaD en hp r8 ->YaD en hp r24 ->Yau r8=20 ->Yau r24=52 -> (forall b n,YV r8 b n ->X b n/\Y b n) ->(forall b n,YV r24 b n ->X b n/\Y b n) ->evaluate(listbody,en)=(Some(panSem.Return v),z) ->forall b n a,X b n ->YC b n a ->memory z a=memory en a.
Proof.
intros Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 Run.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite Yhxs in At,Run.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(sr&u1&E1&Run1&Z1);clear Run.
pose proof(field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yq r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(one_shape _ _ _ E1)))as At1.
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(cp&u2&E2&Run2&Z2);clear Run1.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(one_shape _ _ _ E2)))as At2.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(iv&u3&E3&Run3&Z3);clear Run2.
assert(Siv:One=shape_of iv)by(cbn[eval]in E3;injection E3 as<-;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 Siv))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")iv _)in*.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YNt X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yq r24))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3 Siv.
destruct(seq_split _ _ s3 u3 _ Run3 ltac:(vm_compute;reflexivity)(or_intror(ex_intro _ v eq_refl)))as(s4&Lp1&Run4);clear Run3.
pose proof(Yhvp X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yap _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
destruct(returned_decl _ _ _ _ _ _ _ Run4)as(ar&u5&E5&Run5&Z5);clear Run4.
pose proof(field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yl s4 bs 8=Yl en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YC.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yq r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(one_shape _ _ _ E5)))as At5;clear At4.
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YNt X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yq r8))by(unfold s5,Ya;looks;reflexivity).
clearbody s5;assert(Ok:Some(panSem.Return v)=None \/exists w,Some(panSem.Return v)=Some(panSem.Return w))by(right;exists v;reflexivity).
destruct(seq_split _ _ s5 u5 _ Run5 eq_refl Ok)as(s6&A6&Run6);destruct(seq_split _ _ s6 u5 _ Run6 eq_refl Ok)as(s7&A7&Run7).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))(seq_right_run _ _ _ _ A7))as At7.
destruct(YER _ _ _ _ A6)as(c6&_& ->);destruct(YER _ _ _ _ A7)as(c7&_& ->).
set(s7:=set_var(strlit "i")c7 _)in*.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YNt X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yq r8))by(unfold s7,Ya;looks;exact L5).
clearbody s7;destruct(seq_split _ _ s7 u5 _ Run7 ltac:(vm_compute;reflexivity)Ok)as(s8&Lp2&Run8).
pose proof(Yhvq X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
pose proof Cat8 as(M8&_& (hp' &rows' &Q' &parts' &records' &zones' &_&Rd' &Wc') &Keep8).
destruct(Yhvj X Y s8 hp' acc rows' R out Q' parts' records' zones' Rd' Wc' M8(n2w 0))as(E' &T).
assert(S0:sem s8 hp' rows' R out Q' records' zones'(n2w 0)[]s8).
{ pose proof(Yhta X s8 hp' acc rows' R out Q' records' zones' Rd' M8)as E0;pose proof E0 as(_&_&_& (h&H&_) &_);split;[exact E0|exists h;split;[exact H|intros x c[]]]. }
destruct(proj2(T s8 u5 _ S0 Run8)v eq_refl)as((_&_&_&_&Kp) &_).
intros b n a Xbn Ca;rewrite Z1,Z2,Z3,Z5;change(memory u5 a=memory en a).
rewrite<-(Keep8 b n a Xbn Ca);apply Kp.
refine(Yhtb s8 hp' R out records' zones' b n a(Yht0 X Y s8 hp' acc rows' R out Q' parts' records' zones' Rd' Wc' b n Xbn)_ Ca).
exact(proj1(proj2(proj2(proj1(proj2(proj1(proj1 Rd')))b n(or_introl Xbn))))).
Qed.
End QcJa.
Module Q8W.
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
Import Qau QaK QJ SiteTracker.
Open Scope N_scope.
Import QaT QiD QTU Qbh.
Open Scope N_scope.
  Definition YSk {F} (s:state 64 F) (tab:word 64)limit:=exists pos,Yao s tab 24 pos/\w2n pos<=limit.
Lemma Yhxu {F} (s:state 64 F)hp r:mapped s ->Ybi s hp r ->YSk s(Yq r) (YCw(table_stride r)).
Proof.
intros M(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&_).
pose proof(YauH _ _ _ _ _ _ _ _ _ M Lay)as(_&Count).
exists pos;split;[apply Lay|exact Count].
Qed.
Lemma Yhxv {F} (s:state 64 F)key tab limit:YSk s tab limit ->Ya s key tab ->Ye5m s key limit.
Proof. intros(pos&Slot&Le)K;exists tab,pos;exact(conj K(conj Slot Le)). Qed.
Lemma Yhxw {F} (s:state 64 F)tab a b:a<=b ->YSk s tab a ->YSk s tab b.
Proof. intros Le(pos&Slot&C);exists pos;split;[exact Slot|lia]. Qed.
  Lemma Yg0U {F} (s:state 64 F)hp base spec r:mapped s ->YaV s base spec r ->Ybi s hp r ->Yao s base(record_offset spec) (Yq r) /\YSk s(Yq r) (YCw(record_stride spec)).
Proof. intros M(Slot&_&St)Rdy;split;[exact Slot|rewrite<-St;exact(Yhxu s hp r M Rdy)]. Qed.
End Q8W.
Module QeH.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import QkF QmJ Qa4v.
Open Scope N_scope.
  Definition Yhxx(P:_ ->_ ->Prop) :Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->P input out.
Definition Yhxy work:Prop:=Yhxx(fun input out=>Yajs input out work).
  Definition Indexed(k:N) :Prop:=exists work,YamG work=k/\ Yhxy work.
    Lemma Yhxz input out v w:v<=w ->Yajs input out v ->Yajs input out w.
Proof.
intros le bound ctxt s0 k res t work D I E O W.
exact(N.le_trans _ _ _(bound ctxt s0 k res t work D I E O W)le).
Qed.
      End QeH.
Module Qgf.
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
Import QG QgV QfS QyN Qaz QkF QN QT QQ QJ Qah Qa3f QtV QbY Qr8 QeH QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
    Definition Yhy0(P:state 64 HostMemory ->Prop):Prop:=Yhxx(fun input out=>forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YWi res out ->P(set_clock k s0)).
  Definition Yjy p n:Prop:=covered_starts(fun _ _ s0 k=>YbY QG.entry_call(set_clock k s0)p n).
Inductive phase:= |Oversized|Main|Merkle|Attempt|Init|Header|Block|Transactions|PayloadTrie|SystemCall|Withdrawals|Requests|AccessList|AccessCheck|StateRoot.   Definition prices:=phase ->N.
Definition Yhy1(a b:phase):bool:=match a,b with|Oversized,Oversized|Main,Main|Merkle,Merkle|Attempt,Attempt|Init,Init|Header,Header|Block,Block|Transactions,Transactions|PayloadTrie,PayloadTrie|SystemCall,SystemCall|Withdrawals,Withdrawals|Requests,Requests|AccessList,AccessList|AccessCheck,AccessCheck|StateRoot,StateRoot=>true|_,_=>false end.
Lemma Yhy2 a b:Yhy1 a b=true ->a=b.
Proof. destruct a,b;(reflexivity||discriminate). Qed.
  Definition Y3f(p:prices) (f:mlstring):N:=if bool_decide(f=Yans)then p Transactions else if bool_decide(f=strlit "build_mpt_indexed")then p PayloadTrie else if bool_decide(f=strlit "process_unchecked_system_transaction")then p SystemCall else if bool_decide(f=strlit "process_withdrawals")then p Withdrawals else if bool_decide(f=strlit "process_general_purpose_requests")then p Requests else if bool_decide(f=strlit "build_block_access_list_rlp")then p AccessList else if bool_decide(f=strlit "validate_block_access_list_gas_limit")then p AccessCheck else p StateRoot.
Definition phase_ok(ph:phase) (n:N):Prop:=match ph with|Oversized=>forall input out,1073741808<YyM input ->Yajs input out n|Main=>Yhy0(fun start=>forall hash verify,YbY QG.entry_call start(Yh guestFn_htr_new_payload_request)hash ->YbY QG.entry_call start(Yh guestFn_verify_stateless_new_payload)verify ->YbY QG.entry_call start(Yh guestFn_main) (n+hash+verify)) |Merkle=>Yhy0(fun start=>YbY QG.entry_call start(Yh guestFn_htr_new_payload_request)n) |Attempt=>covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall init header block,YbY QG.entry_call start(Yh guestFn_state_init)init ->YbY QG.entry_call start(Yh guestFn_payload_header)header ->YbY QG.entry_call start(Yh guestFn_execute_block)block ->YbY QG.entry_call start(Yh guestFn_run_attempt) (n+init+header+block)) |Block=>covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall cost,Yao2 QG.entry_call start cost ->YbY QG.entry_call start Yet(4+cost Yans) ->YbY QG.entry_call start Yi8(open_value cost(n,Yant))) |Init=>Yjy(Yh guestFn_state_init)n|Header=>Yjy(Yh guestFn_payload_header)n|Transactions=>Yjy Yet(4+n) |PayloadTrie=>Yjy(Yh guestFn_build_mpt_indexed)n|SystemCall=>Yjy(Yh guestFn_process_unchecked_system_transaction)n|Withdrawals=>Yjy(Yh guestFn_process_withdrawals)n|Requests=>Yjy(Yh guestFn_process_general_purpose_requests)n|AccessList=>Yjy(Yh guestFn_build_block_access_list_rlp)n|AccessCheck=>Yjy(Yh guestFn_validate_block_access_list_gas_limit)n|StateRoot=>Yjy(Yh guestFn_compute_state_root)n end.
Definition YK7(p:prices):Prop:=forall ph,phase_ok ph(p ph).
Definition replaced(p:prices) (ph:phase) (n:N):prices:=fun x=>if Yhy1 ph x then n else p x.
Theorem YEd p ph n:YK7 p ->phase_ok ph n ->YK7(replaced p ph n).
Proof. intros H Here x;unfold replaced;destruct(Yhy1 ph x)eqn:E;[apply Yhy2 in E;subst x;exact Here|exact(H x)]. Qed.
Definition Yhy3(p:prices):N:=p Block+(2*p SystemCall+p Transactions+p Withdrawals+p Requests+p AccessList+p AccessCheck+p StateRoot+3*p PayloadTrie).
Definition Yhy4(p:prices):N:=p Attempt+p Init+p Header+Yhy3 p.
Definition entry_total(p:prices) (attempt:N):N:=1+(p Main+p Merkle+(attempt+119)).
Definition Yhy5(p:prices):N:=N.max(p Oversized) (entry_total p(Yhy4 p)).
Lemma Yhy6 p:open_value(Y3f p) (p Block,Yant)=Yhy3 p.
Proof.
unfold open_value,Yant;cbn[fst snd map fold_right].
change(Y3f p(strlit "$transaction_loop"))with(p Transactions).
change(Y3f p(strlit "build_mpt_indexed"))with(p PayloadTrie).
change(Y3f p(strlit "process_unchecked_system_transaction"))with(p SystemCall).
change(Y3f p(strlit "process_withdrawals"))with(p Withdrawals).
change(Y3f p(strlit "process_general_purpose_requests"))with(p Requests).
change(Y3f p(strlit "build_block_access_list_rlp"))with(p AccessList).
change(Y3f p(strlit "validate_block_access_list_gas_limit"))with(p AccessCheck).
change(Y3f p(strlit "compute_state_root"))with(p StateRoot).
unfold Yhy3;lia.
Qed.
Local Ltac named_callee D name fn args ret Bound:=let Fn:=fresh in assert(Fn:FLOOKUP Yi(strlit name)=Some(args,(Yh fn,ret)))by(vm_compute;reflexivity);rewrite Fn in D;injection D as _<- _;exact Bound.
Lemma Yhy7(start:state 64 HostMemory)p:let root:=QG.entry_call in YbY root start(Yh guestFn_build_mpt_indexed) (p PayloadTrie) ->YbY root start(Yh guestFn_process_unchecked_system_transaction) (p SystemCall) ->YbY root start(Yh guestFn_process_withdrawals) (p Withdrawals) ->YbY root start(Yh guestFn_process_general_purpose_requests) (p Requests) ->YbY root start(Yh guestFn_build_block_access_list_rlp) (p AccessList) ->YbY root start(Yh guestFn_validate_block_access_list_gas_limit) (p AccessCheck) ->YbY root start(Yh guestFn_compute_state_root) (p StateRoot) ->Yao2 root start(Y3f p).
Proof.
cbv zeta;intros T S W R A C O f args q sh Member D.
unfold Yanr in Member;cbn[map List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- change(Y3f p(strlit "process_unchecked_system_transaction"))with(p SystemCall).
named_callee D "process_unchecked_system_transaction" guestFn_process_unchecked_system_transaction[(strlit "target",One);(strlit "data",One);(strlit "data_n",One)]One S.
- change(Y3f p(strlit "process_withdrawals"))with(p Withdrawals).
named_callee D "process_withdrawals" guestFn_process_withdrawals[(strlit "pl",One)]One W.
- change(Y3f p(strlit "process_general_purpose_requests"))with(p Requests).
named_callee D "process_general_purpose_requests" guestFn_process_general_purpose_requests(@nil(mlstring*shape))One R.
- change(Y3f p(strlit "build_block_access_list_rlp"))with(p AccessList).
named_callee D "build_block_access_list_rlp" guestFn_build_block_access_list_rlp(@nil(mlstring*shape)) (Comb[One;One])A.
- change(Y3f p(strlit "validate_block_access_list_gas_limit"))with(p AccessCheck).
named_callee D "validate_block_access_list_gas_limit" guestFn_validate_block_access_list_gas_limit[(strlit "block_gas_limit",One)]One C.
- change(Y3f p(strlit "compute_state_root"))with(p StateRoot).
named_callee D "compute_state_root" guestFn_compute_state_root[(strlit "out",One)]One O.
- change(Y3f p(strlit "build_mpt_indexed"))with(p PayloadTrie).
named_callee D "build_mpt_indexed" guestFn_build_mpt_indexed[(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)]One T.
Qed.
  Lemma Yhy8(s:state 64 HostMemory)n:mapped s ->YbY QG.entry_call s(Yh guestFn_main)n ->Qb4.Ybr s QG.entry_call(1+n).
Proof.
intros M Body r t k.
refine(YVZ QG.entry_call s(fun _ _=>None) (Yajg(strlit "main")n)_ QG.entry_call(1+n)Logic.I eq_refl s r t k(reached_root _ _)M).
intros f args q sh price Decl Q;unfold Yajg in Q;destruct(bool_decide _)eqn:B;[|discriminate Q].
apply bool_decide_spec in B;subst f;injection Q as<-.
named_callee Decl "main" guestFn_main(@nil(mlstring*shape))One Body.
Qed.
Theorem Yhy9 p:YK7 p ->Yhxy(Yhy5 p).
Proof.
intros H input Gas out events E O.
destruct(N.ltb_spec 1073741808(YyM input))as[Big|Fits].
{ apply(Yhxz input out(p Oversized));[apply N.le_max_l|exact(H Oversized input out Big)]. }
apply(Yhxz input out(entry_total p(Yhy4 p)));[apply N.le_max_r|].
intros ctxt s0 k res t j C D Run Outcome Work.
assert(Map:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Try:YbY QG.entry_call(set_clock k s0) (Yh guestFn_run_attempt) (Yhy4 p)).
{ destruct(Yc9u input)eqn:Allowed.
2:{ intros u r v w Path;pose proof(Yc9v input ctxt s0 k u D Path);congruence. }
unfold Yc9u in Allowed;apply andb_true_iff in Allowed as(Hdr&S);apply andb_true_iff in Hdr as(A&P);apply N.eqb_eq in A,P;apply N.leb_le in S.
assert(Budget:le64 input 474<=200000000)by(change(le64 input(YTk input+412)<=200000000)in Gas;rewrite P in Gas;exact Gas).
assert(Use:forall Q,covered_starts Q ->Q input ctxt s0 k)by(intros Q HQ;exact(HQ input Gas out events E O A P Budget S ctxt s0 k res t C D Run Outcome)).
apply(Use _(H Attempt));[exact(Use _(H Init))|exact(Use _(H Header))|].
rewrite<-Yhy6;apply(Use _(H Block)).
- exact(Yhy7(set_clock k s0)p(Use _(H PayloadTrie)) (Use _(H SystemCall)) (Use _(H Withdrawals)) (Use _(H Requests)) (Use _(H AccessList)) (Use _(H AccessCheck)) (Use _(H StateRoot))).
- exact(Use _(H Transactions)). }
pose proof(H Main input Gas out events E O ctxt s0 k res t C D Run Outcome _ _(H Merkle input Gas out events E O ctxt s0 k res t C D Run Outcome) (Yajj _ _ _ Try))as Whole.
exact(Yhy8(set_clock k s0)_ Map Whole res t j Run ltac:(intros ->;exact Outcome)Work).
Qed.
End Qgf.
Module QkA.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import QbQ Qm7 QnV Qva Qk8 Qyw Qb1 Qi2 QxZ Qe4.
Open Scope N_scope.
Open Scope hol_string_scope.
  Definition YhyA row credit:=9+(4+row)*credit.
Definition YhyB:=4407660785509045020107165802110628456767192026243406053079107858195919036520465613251866.
Definition YhyC:=13466609398749234132536730127523469323695535954255232195628090647354416082125984331988495535939693837190337.
Lemma message_checked:YaN(Ybr6(YhyA YbrK YWw))(strlit "process_message_call")=Some YhyB.
Proof. vm_compute;reflexivity. Qed.
Lemma YhyD:Y9i YhyB Ybqy=Some YhyC.
Proof. vm_compute;reflexivity. Qed.
End QkA.
Module Q5e.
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
Import QeU Qbc Qcx QbDu QjP QBj QfX Qky Qao Qbo QCS QDc Qbn QpN QbO1 Qkg Qte Qqh QaM QAe QQ Qac Qaq QJ Qab Qaj QfM QN SiteTracker QSE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YGE(writers:funname->bool)f:=YcP f||bool_decide(f=strlit "u256_lt") ||bool_decide(f=strlit "charge_state_gas") ||bool_decide(f=strlit "credit_state_gas_refund") ||writers f.
Definition create_checked writers:=Yjp YfY9(YGE writers).
Definition YPA f:=bool_decide(f=strlit "warm_address") ||bool_decide(f=strlit "is_account_alive") ||bool_decide(f=strlit "account_deployable").
Definition Y1g f:=bool_decide(f=strlit "get_account").
Definition YRv f:=bool_decide(f=strlit "increment_nonce").
Example create_segments:create_checked Y1g(before_mark gc_m1 YbU)=true/\ create_checked(fun _=>false)YfYA=true/\ create_checked YPA(before_mark gc_m2 Yhs)=true/\ create_checked YRv gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YhyE {F}(o:state 64 F)ev rec(q:panLang.prog 64)(s:state 64 F)(writers:funname->bool):=forall site f args,writers f=true ->YN site f args ->YhW q s(qbb o ev rec)site f args.
Lemma YhyF {F}(s t o:state 64 F)ev rec stmt r writers:create_checked writers stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YhyE o ev rec stmt s writers ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaZ r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qbb o ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _;exact(Yqf o x y ev rec E)).
assert(Calls:forall site f args,YF1(YGE writers)f=true ->YN site f args ->YhW stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply Yug;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YGE in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply Yug;exact(YXD stmt s o ev rec site f args M Fr Gap Se Here).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Yug;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply Yug;exact(Yfxj stmt s o ev rec site args M Fr Gap Here).
- apply bool_decide_spec in Cr;subst f;apply Yug;exact(YfxV stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }
refine(YetV stmt s Q(fun x y=>Yqf o x y ev rec) (fun p=>YfY9 p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Yqf o x z ev rec(YdD _(Yb3 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold YfY9,YfXk in Sp;rewrite !Bool.orb_true_iff in Sp;destruct Sp as[[Rc|Sp]|Sp].
- apply YfXi in Rc;subst q.
exact(Yfxk x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
assert(R0:r0=None).
{ pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[dst]| |]|],(eval x e0);try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _);try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _;reflexivity. }
subst r0;destruct Ix as(Bx&Px).
split;[exact(Yfx9 x z o ev rec _ _ Sp Fr Gap Bx Body)|exact(proj2(YfQx x z ev rec _ _ Sp Fr(conj(proj1(proj1 Bx))Px)Body))].
- destruct q;try discriminate Sp.
exact(Yfxl x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.
  Lemma YhyG {F}(en u last o:state 64 F)ev rec c a b ret writers:create_checked writers a=true ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->reached YbU en(Seq(If c a panLang.Skip)b)u ->(forall s,reached YbU en a s ->YhyE o ev rec a s writers) ->qbb o ev rec u ->evaluate(Seq(If c a panLang.Skip)b,u)=(Some(panSem.Return ret),last) ->qbb o ev rec last \/exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m/\evaluate(b,m)=(Some(panSem.Return ret),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m&IfRun&Rest)|(_&IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(YhyF u m o ev rec a None writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(YhyF u last o ev rec a _ writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.
Lemma YhyH {F}(en u last o:state 64 F)ev rec c a b ex writers:create_checked writers a=true ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->reached YbU en(Seq(If c a panLang.Skip)b)u ->(forall s,reached YbU en a s ->YhyE o ev rec a s writers) ->qbb o ev rec u ->evaluate(Seq(If c a panLang.Skip)b,u)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last \/exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m/\evaluate(b,m)=(Some(Exception(strlit "EvmErr")ex),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m&IfRun&Rest)|(_&IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(YhyF u m o ev rec a None writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(YhyF u last o ev rec a _ writers Ck Mu Fe Gap(Wa u SiteB)Iu E eq_refl).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.
  Definition YhyI {F}(o:state 64 F)ev rec(en:state 64 F):=YhyE o ev rec(before_mark gc_m1 YbU)en Y1g/\ (forall s,reached YbU en gc_col s ->YhyE o ev rec gc_col s YRv) /\ (forall s,reached YbU en Yhs s ->YhyE o ev rec(before_mark gc_m2 Yhs)s YPA).
Lemma YhyJ {F}(o:state 64 F)ev rec q s:YhyE o ev rec q s(fun _=>false).
Proof. intros site f args H;discriminate H. Qed.
Theorem YhyK {F}(en t o:state 64 F)ev rec ret:mapped en ->YH ev ->w2n rec+104<=w2n ev ->YhyI o ev rec en ->qbb o ev rec en ->evaluate(YbU,en)=(Some(panSem.Return ret),t) ->qbb o ev rec t \/exists u last,reached YbU en Yc4 u/\qbb o ev rec u/\ evaluate(Yc4,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros M Fe Gap(W1&Wr&W2)Ien Run.
destruct create_segments as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1).
destruct(Yhd _ _ _ _ C1 _ _ _ _ _(reached_root YbU en)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YhyF en pre o ev rec _ None Y1g K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(Yqf o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(YhyG en u last o ev rec _ _ _ _(fun _=>false)K2 Mu Fe Gap Site(fun s R=>YhyJ _ _ _ _ _)Iu Bind)as[Il|(m&IfRun&Im&Rest)].
{ left;exact(YhJ o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2&S2).
destruct(Yhd _ _ _ _ C2 _ _ _ _ _ SiteR Rest)as(u2&last2&Path2&Site2&_&Bind2).
destruct(Ykr _ _ _ _ _ Path2 _ _ Bind2)as(z2&Back2&Exit2);rewrite Rest in Back2;injection Back2 as<-.
destruct(YfM _ _ _ _ _ Path2)as(pre2&Exec2&Data2).
pose proof(YhyF m pre2 o ev rec _ None YPA K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(Yqf o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yj t=Yj last2)by(rewrite Exit;exact Exit2).
destruct(YhyG en u2 last2 o ev rec _ _ _ _ YRv K4 Mu2 Fe Gap Site2 Wr Iu2 Bind2)as[Il|(m2&IfRun2&Im2&Rest2)].
{ left;exact(YhJ o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.
  Theorem YhyL {F}(en t o:state 64 F)ev rec ex:mapped en ->YH ev ->w2n rec+104<=w2n ev ->YhyI o ev rec en ->qbb o ev rec en ->evaluate(YbU,en)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb o ev rec t \/exists u last,reached YbU en Yc4 u/\qbb o ev rec u/\ evaluate(Yc4,u)=(Some(Exception(strlit "EvmErr")ex),last) /\Yj t=Yj last.
Proof.
intros M Fe Gap(W1&Wr&W2)Ien Run.
destruct create_segments as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1).
destruct(YEM _ _ _ C1 YbU en en t _ ex(reached_root YbU en)Run)as[Pre|(u&last&Path&Site&Bind)].
{ left;exact(YhyF en t o ev rec _ _ Y1g K1 M Fe Gap W1 Ien Pre eq_refl). }
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YhyF en pre o ev rec _ None Y1g K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(Yqf o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(YhyH en u last o ev rec _ _ _ _(fun _=>false)K2 Mu Fe Gap Site(fun s R=>YhyJ _ _ _ _ _)Iu Bind)as[Il|(m&IfRun&Im&Rest)].
{ left;exact(YhJ o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2&S2).
destruct(YEM _ _ _ C2 YbU en m last _ ex SiteR Rest)as[Pre2|(u2&last2&Path2&Site2&Bind2)].
{ left;exact(YhJ o last t ev rec Exit(YhyF m last o ev rec _ _ YPA K3 Mm Fe Gap(W2 m SiteR)Im Pre2 eq_refl)). }
destruct(Ykr _ _ _ _ _ Path2 _ _ Bind2)as(z2&Back2&Exit2);rewrite Rest in Back2;injection Back2 as<-.
destruct(YfM _ _ _ _ _ Path2)as(pre2&Exec2&Data2).
pose proof(YhyF m pre2 o ev rec _ None YPA K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(Yqf o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yj t=Yj last2)by(rewrite Exit;exact Exit2).
destruct(YhyH en u2 last2 o ev rec _ _ _ _ YRv K4 Mu2 Fe Gap Site2 Wr Iu2 Bind2)as[Il|(m2&IfRun2&Im2&Rest2)].
{ left;exact(YhJ o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.
End Q5e.
Module QYe.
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
Import QOA QUP QZ QdZ Ql9 QaF Qaa QVj Qxf Qfs QQ Qbz Qbd QJ QN QG Qkj.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbW Qwi Qao FrameIterationWork Qaz Qap Qf6 QfN Qab Qff QeU QaU.
Lemma Y9d {F}(a:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->YaC a ev rec ->let x:=(ev+n2w 112)%w in YmS ev rec x/\Ye9 ev rec x/\cellP a ev rec x(memory a x).
Proof.
intros Fe Gap Sx x.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Lw&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite X,Off in E by lia;lia).
assert(Cls:YmS ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Ye9 ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP a ev rec x(memory a x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;lia. }
exact(conj Cls(conj Hd Cell)).
Qed.
Lemma YhyM {F}(s t:state 64 F)ev rec op fuel:Yxy YcP fuel op=true ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(Yz,s)=(None,t) ->Yl t ev 112=Yl s ev 112.
Proof.
intros Check Fetch M Fr Gap St Call.
destruct(Y9d s ev rec Fr Gap St)as(Cls&Hand&Live).
set(a:=(ev+n2w 112)%w)in*;unfold Yl;fold a.
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good;unfold Yxy in Check.
destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(YlE _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(Y4j leaf en z ev rec fuel r a _ Check M Fr Gap Cls Live Run).
destruct r as[[| | | |rv|tag ex|evt]|];exact Good||contradiction. }
destruct(YaB YE Yz s)as(k&W).
destruct(Yg2 s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.
Lemma YhyN input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a -> (w2n op=53 \/exists c,w2n op=YGL c) ->eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->YaC a ev rec ->evaluate(Yz,a)=(None,out) ->YdO a out ev rec/\Yl out ev 112=Yl a ev 112.
Proof.
intros D start Site Test Fetch M N Sx Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
destruct(Y9d a ev rec Fe Gap Sx)as(Cls&Hd&Cell).
set(x:=(ev+n2w 112)%w)in*.
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w).
{ intros i I Diff E;apply(f_equal w2n)in E;unfold x in E.
destruct Fe as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:scratchStart<=w2n x).
{ destruct Fe as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n ev)in Low;unfold x;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
assert(Post:YdO a out ev rec/\memory out x=memory a x).
{ destruct Test as[Data|(c&Jump)].
- rewrite Data in Fetch;destruct calldata_nullary_route as(R&Fn).
exact(conj(YfKn input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call) (YfLI input ctxt s0 k a out ev rec _ _ _ x D R Fn(YfLH input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls ltac:(lia))Site Fetch M Fe Gap Hd Cell Call)).
- rewrite Jump in Fetch.
exact(conj(YfJo c a out ev rec Fetch M Fe Gap Sx Call) (YfKu c a out ev rec x Fetch M Fe Gap Cls(Ne 0 ltac:(lia)ltac:(lia))Hd Cell Call)). }
exact Post.
Qed.
End QYe.
Module QcJb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbIT QbIO QbIC QbFL QbID QbFM QbIP QT Qa2 Qe0 FirstDirectRows Qw6 Qao QEK QbO2 QgY QaU QrD Qkg QdH QQ Qa9 QfP QhN QdK QJ QN SiteTracker Qay Qby Qad.
Import Qac Qte Qaa QZ Qbc QeU QbNi Qdu QfM Qkj QYe Qaj Qab Qaq QbD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Import ListNotations.
Local Example warm_globals:forallb(fun k=>call_global_check k(enabled(YGC k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Definition YhyO f:=bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage").
Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YfV,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition YhyP f:=YcP f||arithmetic_reader 5 f||YhyO f.
Lemma YhyQ:Ye8 Yqe YhyP(Yh guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhyR {F}(origin s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev -> (forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->qbb origin ev rec s ->Yl s ev 112=Yl origin ev 112 ->qbb origin ev rec t/\Yl t ev 112=Yl origin ev 112.
Proof.
intros Fr Gap G W Q Ptr;split;[exact(YDt origin s t ev rec Fr Gap G W(proj1 Q)(proj2 Q))|].
rewrite<-Ptr;unfold Yl;apply W.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition YhyS {F}(h x z:state 64 F):=exists site f args body ls rt r,YhyO f=true/\lreach(Yh guestFn_op_sload)h site x/\YN site f args/\ QJ.entry_call x f args body ls rt/\ evaluate(body,set_locals ls(dec_clock x))=(r,z) /\Yah r.
Theorem YhyT {F}(I:state 64 F->Prop)(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->YQ4 h rec bs pl rows n bo arr tx log builder msg fence first ev -> (forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->I x ->I y) -> (forall site f args,YcP f=true ->YN site f args ->YcR(Yh guestFn_op_sload)h(fun x=>qbb h ev rec x/\I x)site f args) -> (forall x z,YhyS h x z ->qbb h ev rec x ->I x -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->I z) ->I h ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->qbb h ev rec t/\I t.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Keep StackStep High Init Live Run Good.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YD bs)+52<=scratchStart)by(destruct Order;lia).
set(Q:=fun y:state 64 F=>qbb h ev rec y/\I y).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y _ Eq D By(B&Ptr);split;[exact(Yqf h x y ev rec Eq B)|exact(Keep x y Eq D By Ptr)]).
assert(Lift:forall x z,YhyS h x z -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->qbb h ev rec x ->I x ->Q z).
{ intros x z Call G H B W;exact(conj(YDt h x z ev rec Fr Gap G H(proj1 B)(proj2 B))(High x z Call B W G H)). }
refine(Y3j(Yh guestFn_op_sload)h Q Move YhyP _ M YhyQ r t(conj Live Init)Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold YhyP in Ch;apply orb_true_iff in Ch as[Other|Ch].
{ apply orb_true_iff in Other as[Stack|Read].
- apply Yug;exact(StackStep site f args Stack Here).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (Yb3 5 f Read vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W). }
pose proof Ch as Writer.
unfold YhyO in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W&Saved)En Body Flow.
assert(Call:YhyS h x z)by(eexists site,_,args,b,ls,rt,o;exact(conj Writer(conj At(conj Here(conj En(conj Body Flow)))))).
pose proof(YcS x ev rec(proj1(proj1 W)))as Floor.
destruct(Yxk guestFn_op_sload h x z site args b ls rt o kb ltac:(unfold YGM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
refine(Lift x z Call _ _ W Saved);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W&Saved)En Body Flow.
assert(Call:YhyS h x z)by(eexists site,_,args,b,ls,rt,o;exact(conj Writer(conj At(conj Here(conj En(conj Body Flow)))))).
pose proof(YcS x ev rec(proj1(proj1 W)))as Floor.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeZ f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YJ2)as ->.
pose proof(All _ _(Yaa _ _ _ _ At))as K.
destruct(YLP(set_locals ls(dec_clock x))z v(YD bs)C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
refine(Lift x z Call _ _ W Saved);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+destruct(Yfgh h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(Yhb x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Yw2)as ->.
refine(Lift x z Call _ _ W Saved).
-- intros k In;exact(YbN k _(@YnJ F k)_(proj1(forallb_forall _ _)warm_globals k In) (set_locals ls(dec_clock x))z _ C Body).
-- intros addr A;exact(YfYj(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx R' E Fr Links K Order Body addr(N.le_trans _ _ _ Floor A)).
*pose proof(Frames site x args b ls rt z v At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(Yffj(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
refine(Lift x z Call _ _ W Saved).
-- exact(Yfgq(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YfYn(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v Mx R' K Order(YcS x ev rec(proj1(proj1 W))) (Yfft(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)Mx R' K Order(YcS x ev rec(proj1(proj1 W)))H)Body).
Qed.
Theorem YhyU {F}(I:state 64 F->Prop)(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->YQ4 h rec bs pl rows n bo arr tx log builder msg fence first ev -> (forall x y,Yx y=Yx x ->I x ->I y) -> (forall site f args,YcP f=true ->YN site f args ->YcR(Yh guestFn_op_sload)h(fun x=>qbb h ev rec x/\I x)site f args) -> (forall x z,qbb h ev rec x ->I x -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->I z) ->I h ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->qbb h ev rec t/\I t.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Keep StackStep High Init Live Run Good.
exact(YhyT I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r M Rh Ev Fr Gap Kb Lo Hi All Order Frames(fun x y Eq _ _=>Keep x y Eq)StackStep(fun x z _=>High x z)Init Live Run Good).
Qed.
Theorem YhyV {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->YQ4 h rec bs pl rows n bo arr tx log builder msg fence first ev ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->qbb h ev rec t/\Yl t ev 112=Yl h ev 112.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
refine(YhyU(fun x=>Yl x ev 112=Yl h ev 112)h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r M Rh Ev Fr Gap Kb Lo Hi All Order Frames _ _ _ eq_refl Live Run Good).
- intros x y Eq Ptr;unfold Yl;rewrite(f_equal(@fst _ _)Eq:memory y=memory x);exact Ptr.
- intros site f args Stack Here x b ls rt o z At(W&Ptr)En Body Flow.
split;[exact(YXD _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At W En Body Flow)|].
destruct(Y9d x ev rec Fr Gap(proj1(proj1 W)))as(Clear&_&Sx).
exact(eq_trans(proj2(proj2(YDD _ h ev rec _ _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Sx En Body Flow)))Ptr).
- intros x z W Ptr G H;exact(proj2(YhyR h x z ev rec Fr Gap G H W Ptr)).
Qed.
End QcJb.
Module QcJc.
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
Import QaC QhV Qbh8 QIP Qb3 QbNn QDY Qjm Qb0 QZ QT QEr QxH Qec FirstDirectRows Qw6 QE9 Qao QIR QQ Qa9 Qg7 Qax Q7B QaB Qab Qbu Qkf QaK QN Qau Qay Qby QH0 QaT QaA.
Import QCO.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Lemma YhyW {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfs c fl ev a b ->Ybh c ev msg ->Yal bs tx ->Yam c bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->YlP c t bs tx msg fence first(fun _ _=>True).
Proof.
intros Floor M Fr Ev Sk Car Links Order Rx Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YCh in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFK c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhb c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBf c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yi2 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbM _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YD bs)))by(unfold x1;lk;reflexivity).
destruct(YeWw x1 ev(YD bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yq b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yl in Slot;rewrite Slot;reflexivity).
assert(Field:Yl e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yq b)).
{ unfold Yl in*;cbn[owner_record record_offset];rewrite Tb;exact(Y9e x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)by exact(Yhb z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YV8 e hp fl ev msg old fresh warm a b _ Wm Gr(Yi2 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yl e msg 160=Word(Yq b))in Field.
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;apply active_key_region).
assert(Q:Yfwf b hp(YD bs)).
{ right;refine(YecI hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size(-> & ->)Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_&_&_&_&TF&FM&_).
pose proof(proj2 Order)as BT.
rewrite<-Tb in T.
assert(Final:Yj(YcU c u1(strlit "k"))=Yj u2).
{ change(Yj u1=Yj u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Pre:Ycb c e bs tx msg fence first).
{ refine(YJM c e(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx(N.le_refl 88)_ Order G1 D1 B1(fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(YiV c e _ bs tx msg fence first(fun _ _=>True) (YhOO c e _ _ _ _ _ _ Pre _)_).
{ intros ptr LoP _;apply U1;right;lia. }
refine(YiV e u2 _ bs tx msg fence first(fun _ _=>True)_(Ypp u2 _ bs tx msg fence first(fun _ _=>True)Final)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT e bs tx msg fence first base X Re RX)as Tables.
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yfwg e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables(or_intror Field)Tb2 Hp Q T K V Run2)as(Post&Keep&_).
split;[exact(Yd3 u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc(or_intror Hit)Cell).
Qed.
End QcJc.
Module QcJd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbh8 QIP QbIN QbIO QbIP QT QxH FirstDirectRows Qw6 Qao QgY QaU QrD Qkg QcJb QdH QQ Qa9 Qbb QfP Qac QdK Qaq QJ QcJc QaK QN SiteTracker Qay Qby.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem YhyX {F} sel(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r:let Pass:=fun s t=>YlP s t bs tx msg fence first sel in mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->YhyO f=true ->lreach(Yh guestFn_op_sload)h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->qbb h ev rec x ->Pass h x -> (f=strlit "get_storage" ->forall v,r=Some(panSem.Return v) ->Pass x z) ->Pass x z.
Proof.
intros Pass M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank P Get.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(RM:Yam x bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(P _(proj1 Links))).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof Order as(Lo&Hi).
pose proof(All _ _(Yaa _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x -> (YdV x z(w2n kb)32 \/YdV x z(w2n(YD bs))52) ->Pass x z).
{ intros G W;refine(YhOO x z _ _ _ _ _ _(YJM x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _)_).
- intros p End A H;destruct W as[Key|Block];auto.
- intros p High End;destruct W as[Key|Block];[apply Key|apply Block];right;lia. }
unfold YhyO in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(Yxk guestFn_op_sload h x z site args body ls rt r kb ltac:(unfold YGM;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(G&W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:YeZ f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Other as[->|[->| ->]].
+pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YJ2)as ->.
destruct(YLP(set_locals ls(dec_clock x))z v(YD bs)C Sx ltac:(pose proof(w2n_lt tx);lia)Body)as(G&_&_&_&W&_).
exact(Buf G(or_intror W)).
+pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Yw2)as ->.
pose proof(YVF h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(Yfgf h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
set(c:=set_locals ls(dec_clock x)).
refine(YiV x c z bs tx msg fence first _(Ypp x c _ _ _ _ _ _ eq_refl)_).
pose proof(YhyW c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ltac:(lia)Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yi2 x c fl ev a' b' eq_refl Car)L Order(Yhb x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl)Body)as AllWords.
intros X Init;destruct(AllWords X Init)as(Post&Keep);split;[exact Post|].
intros ptr len addr Owned _;exact(Keep ptr len addr Owned Logic.I).
+exact(Get eq_refl v eq_refl).
Qed.
End QcJd.
Module QcJe.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT Qsw QCF Qkm Qaq Qab QN SiteTracker.
Import QbNj QfB QLm QJ QQ Qao Qcn QaU.
Import Parameters.
Import Qac.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yi guestAst.
Lemma YhyY {F}(h t x z:state 64 F)ev rec site args body ls rt r v:mapped h ->YH ev ->Ya7 z ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall p,w2n p+8<=scratchStart ->memory t p=memory z p.
Proof.
intros M Fr St Run Good At Here En Body.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(YI _ _ _ _ Body Mx)as Mz.
destruct(YtP YfwX(strlit "get_storage") (Yh guestFn_op_sload)YfwY h x site args eq_refl At Here)as(mid&Prefix&Rest).
unfold YfwY in Rest.
apply Ygc in Rest;destruct Rest as[[-> ->]|(p&l&ty&w&u&_&_&_&_&Later)].
2:{ exfalso;refine(YkV _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
destruct(evaluate(YfwY,mid))as[out last]eqn:Exit.
destruct(Ysl _ _ _ _ _ Prefix out last Exit)as(end_&Whole&Same).
rewrite Run in Whole;injection Whole as<- <-.
cbn[YN]in Here;destruct Here as(_&Ha);subst args.
destruct En as(vs&Args&Look&Left).
unfold YfwY in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite Args,Look in Exit;destruct(clock mid=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Body in Exit.
destruct(_&&_)%bool in Exit.
- lazymatch type of Exit with context[evaluate(?q,?s)]=>set(tail:=q)in*;set(entry:=s)in*end.
destruct(evaluate(tail,entry))as[result y]eqn:Post;injection Exit as<- <-.
destruct(Yub tail entry y ev rec 5 result ltac:(vm_compute;reflexivity)Mz Fr St Post ltac:(destruct result;[exact Good|contradiction]))as(_&_&Words).
intros p Hi;rewrite(f_equal fst Same:memory t=memory y);exact(Words p Hi).
- injection Exit as<- <-;destruct Good.
Qed.
End QcJe.
Module QcJf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QIP QbIT QT Qao QaU Qkg Qte QcJb QdH QQ Qa9 QxJ Qaq QJ QcJd Qnl QN SiteTracker QLm Qay Qby Qae.
Import QcJe QbO2 QfP QdK Qat QaQ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition YhyZ {F}(x z:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):=forall X,Y7 x bs tx msg fence first X ->forall b len addr,X b len ->sel b len ->w2n msg+176<=w2n b ->YC b len addr ->memory z addr=memory x addr.
Theorem Yhya {F} sel(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o:let Pass:=fun s t=>YlP s t bs tx msg fence first sel in mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->YQ4 h rec bs pl rows n bo arr tx log builder msg fence first ev -> (forall x z site args body ls rt v,lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->qbb h ev rec x ->Pass h x ->YhyZ x z bs tx msg fence first sel) ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yah o ->YhyZ h t bs tx msg fence first sel.
Proof.
intros Pass M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
  set(Done:=YhyZ h t bs tx msg fence first sel).
set(I:=fun x=>Pass h x \/Done).
assert(End:I t).
2:{ destruct End as[PassT|Result];[intros X R;exact(proj2(PassT X R))|exact Result]. }
refine(proj2(YhyT I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(or_introl(Ypp h h _ _ _ _ _ _ eq_refl))Q Run Good)).
- intros x z E D B[Prior|Result];[left|now right].
refine(YiV h x z _ _ _ _ _ _ Prior(YhOO x z _ _ _ _ _ _ _ _)).
+intros owns R;refine(Yje x z _ _ _ _ _ owns R D B _ _).
*intros k _;now rewrite(f_equal snd E:globals z=globals x).
*intros addr _;now rewrite(f_equal fst E:memory z=memory x).
+intros addr _ _;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At(Bank&Prior)En Body Flow.
split;[exact(YXD _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[Prior|Result];[left|now right].
destruct(YEI _ h x ev rec M Fr site f args Stack Here x body ls rt r z At(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(YiV h x z _ _ _ _ _ _ Prior(YhOO x z _ _ _ _ _ _ _(fun u _ H=>LowW u H))).
intros X Tx.
pose proof Tx as(hp&_&_&_&Hp&A&Lim&_).
refine(Yt7 x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x z(site&f&args&body&ls&rt&r&Writer&At&Here&En&Body&Flow)Bank[Prior|Result]Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeZ(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
pose proof(YDt h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
pose proof(YhyY h t x z ev rec site args body ls rt o v M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body)as Last.
intros X R base len addr Own Sel Floor Cell.
destruct(Prior X R)as(Rx&Eq).
rewrite Last.
- rewrite(Get x z site args body ls rt v At Here En Body Bank Prior X Rx base len addr Own Sel Floor Cell).
exact(Eq base len addr Own Sel Floor Cell).
- destruct R as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as Fit;change(w2n top<=scratchStart)in Bound.
unfold YC in Cell;lia. }
left;refine(YiV h x z _ _ _ _ _ _ Prior(YhyX sel h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior _)).
intros ->;discriminate Test.
Qed.
End QcJf.
Module Qh2.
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
Import QaD Qayx QT Qag Qaw QYJ QaF QaW Qah Qa7 Qfc Qdn QlC Qbg Qfl Qcr QaM QQ Qac QfB Qdh Qaf QJ QgN QbF QbP QY QaxM QN QG Qdm Qak QaA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Yhyb {F}(s:state 64 F):=exists bs key,sourceBase<=w2n key/\aligned 3 key/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)Yeu=Some(ValWord key) /\w2n key+128<=w2n bs.
Theorem Yhyc {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->Yhyb t.
Proof.
intros M Base Site Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yhd _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(A:reached QG.entry_call start(Ymg(strlit "bs")80)u)by(eapply reached_child;[exact Visit|apply seq_left_run]).
destruct(YeWP start u(Ymg(strlit "bs")80)M Base eq_refl A)as(ws&BaseW&AlW&_&W&bs&H&Low&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaE(Ymg(strlit "bs")80)YCp u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytr u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Ysl _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ws;split;[exact BaseW|];split;[exact AlW|];split;[rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YCp,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Low]].
rewrite Gl,(Yap _ _(proj1(proj2(proj2 evm_startup_checks))) (YCp,mid)(proj1(YI _ _ _ _ Alloc Mu))eq_refl _ _ Init);cbn[snd];rewrite G,FLOOKUP_UPDATE;exact W.
Qed.
Theorem Yhyd input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH st ->Yhyb st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkT _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeH<>Call(Some(None,None))(strlit "state_init")YFS)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkA _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Yhyc start _ _ _ M(Yac _ _ _ D)E Run).
Qed.
Theorem Yh8 input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Yhyb s.
Proof.
intros D start Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Reach&From).
pose proof(Yc3 Yea _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Yhyd input ctxt s0 k st D Reach)as(bs&ws&BaseW&Al&B&W&Room).
pose proof(YJ _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[exact BaseW|];split;[exact Al|];split;[rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B|].
split;[rewrite(proj2(Yai _ _(proj1(proj2(proj2 evm_startup_checks)))YeH st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End Qh2.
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
Import Qsa QU QaF QbE QQ Qbd QgH Qkg QKi QbS1 Qao QbW Ql9 QJ Qab QT QN Qte.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem Yhye {F}(s t:state 64 F)ev rec op:List.In op YCg ->eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev -> (forall h,reached Yz s(Yh(YuQ op))h ->Yj h=Yj s ->mapped h ->qbb s ev rec h ->forall u r,evaluate(Yh(YuQ op),h)=(r,u) ->QaU.Yah r ->qbb s ev rec u) ->evaluate(Yz,s)=(None,t) ->qbb s ev rec t.
Proof.
intros Byte Fetch M Fe Gap Sx Bf WW Call.
pose proof(YiG _ s s t(n2w op)(proj1 M)(reached_root Yz s)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
unshelve epose proof(Yg9h s t ev rec(n2w op)(fun _=>False)Fetch M Fe Gap _ Call)as Result.
2:{ destruct Result as[Ok|(_&Bad&_)];[exact Ok|contradiction]. }
intros z r Run Fl;left.
assert(Done:forall h t' o,reached Yz s(Yh(YuQ op))h ->Yj h=Yj s ->evaluate(Yh(YuQ op),h)=(o,t') ->Yj z=Yj t' ->QaU.Yah o ->YdO s z ev rec/\Yjo z ev rec).
{ intros h t' o At En Exec End Flow.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite En;exact M).
pose proof(YhJ s s h ev rec En(conj(conj Sx(fun _ _=>eq_refl))Bf))as Init.
destruct(YhJ s t' z ev rec End(WW h At En Mh Init t' o Exec Flow))as(B&P).
exact(conj B(conj(proj1(proj1 B))P)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YAR _ s(YaY s(n2w op))z op _ _ rv(YG7 op Byte)(YG6 op Byte)(proj1 M)Hop DL Run)as(h&t' &value&At&En&Exec&End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YAQ _ s(YaY s(n2w op))z op _ _ exn(YG7 op Byte)(YG6 op Byte)(proj1 M)Hop DL Run)as(h&t' &At&En&Exec&End).
exact(Done h t' _ At En Exec End eq_refl).
Qed.
End Q1C.
Module QOX.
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
Import QT Qag Qav QaF QaW Qa7 QlC Qno Qbg QRn Qd1 QcY Qai QaWz Qaf QJ QbX Qcv QY Qks QN QG Qoq Qb3n Qae Qad QFK Qct Qjb.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Theorem Y7N input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys p u ->FLOOKUP(globals u)YaG=FLOOKUP(globals(YcJ start))YaG.
Proof.
intros D start Root Later.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key YaG Ytq YeH=true)by(vm_compute;reflexivity).
rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _(YJ _ _ C _ _ Visit)Stable Route)).
exact(Y5P input ctxt s0 k st D Visit).
Qed.
Local Example witness_decode_keeps_cache_pointer_sr:keeps_key(strlit "ws")Ynv root_read=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhyf input ctxt s0 k sys en last lower hp base ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys root_read en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yn en base ->w2n hp<=w2n base<=w2n Yy ->Ya6 start ws ->Yb0 en hp ws item ->evaluate(root_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->exists stop,Yn last stop/\ w2n base<=w2n stop<=w2n Yy/\ Yb0 last stop ws item/\ (forall lo hi,YGW en ws hp lo hi ->YGW last ws hp lo hi) /\ YXO start en last hp.
Proof.
intros D start Sys Visit Prior Saved H(Fit&Max)Workspace Cache Run Time.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(YJ _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge&_&_& (nib&Startup&Room)).
assert(Ptr:FLOOKUP(globals en)YaG=Some(ValWord nib)).
{ rewrite(Y7N input ctxt s0 k sys root_read en D Sys Visit);exact Startup. }
destruct(Yh2 root_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop&Stop&Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yap _ _(proj1 decoder_keeps_ws) (root_read,en)Ce witness_decode_keeps_cache_pointer_sr _ _ Run)as WsKeep.
assert(Wide:YXO start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr(Front&Below& (saved_nib&Binding&Old)).
rewrite Startup in Binding;injection Binding as<-.
apply(YEO en last addr ret Ce);[|exact Run].
exact(YE1 input ctxt s0 k en last base nib addr lower ret D At H Max ltac:(lia)Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(Yz8 en last hp stop ws item Cache ltac:(lia)Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(Yco9 en last ws hp lo hi Forest WsKeep Keep).
Qed.
End QOX.
Module QcJg.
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
Import QbNA QbN8 QT Qsz QOX Qav Qan QaF Qah Qbp QQ Qac Qai Q6U Qaf Qgv QJ QaV QbX Qab QY QN QG QbN9 Qar3 QayL QbIB Qae Qad Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma entries_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YFm;eassumption]]. Qed.
Local Lemma storage_get_binding:Ycu=DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.
  Theorem Yhyg input ctxt s0 k sys before cache h lower ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ycu before ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->Yn before h ->w2n h<=w2n Yy ->Yb0 before h ws item ->lower<=clock(snd(evaluate(Ycu,before))) ->reached Ycu before YwM cache ->exists h',Yn cache h' /\Yb0 cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(p&u&Edge&Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(Ya5 _ _ _ _ Tail)as[(Bad&_)|(q&e&No&_)];[discriminate Bad|inversion No]. }
match goal with Enter:QJ.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs&_&Lookup&_)end.
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yy2,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in*end.
assert(C1:code en1=Yi)by exact Cb.
unfold Yy2 in Tail,R1;cbn[Yh guestFn_ws_get_storage body]in Tail,R1.
  destruct(Ya5 _ _ _ _ Tail)as[(Bad&_)|(p1&u1&E1&T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(Yfuw _ _ _ _ _ T1);first[exact C1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:Yfuv f=true)by(vm_compute;reflexivity);exact(YeP _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A)end]].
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
destruct(Yhyf input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(reached_trans _ _ _ _ _ _ Pre R2)U P H(conj(N.le_refl _)Hi)Work(YxI before e0 h ws item eq_refl WC)RootRun Clock)as(stop&Hz&Bz&Wz&_).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in*end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=Yi)by exact(proj1(YI _ _ _ _ RootRun Me0)).
  destruct(Ya5 _ _ _ _ T1)as[(Bad&_)|(p2&v2&E2&T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(Yfuw _ _ _ _ _ T2);first[exact Cu1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:Yfuv f=true)by(vm_compute;reflexivity);exact(YeP _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A)end]].
match goal with|Enter:QJ.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in*;set(z2:=y)in*end.
pose proof Enter2 as(vs2&_&Look2&_).
assert(EqDecl:exists ps sh,FLOOKUP Yi(strlit "memeq")=Some(ps,(Yh guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps&sh&EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite<-Eb2 in EqRun.
assert(EqFr:Yj z2=Yj e1)by exact(YZx e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in*end.
assert(Cu2:code u2=Yi).
{ change(code(Yj u2)=Yi);change(code(Yj z2)=Yi);rewrite EqFr;exact Cu1. }
  destruct(Ya5 _ _ _ _ T2)as[(Bad&_)|(p3&v3&E3&T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(Yfuw _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(Yfux _ _ _ _ Skip)as Same;subst w end.
  destruct(Ya5 _ _ _ _ T3)as[(Bad&_)|(p4&v4&E4&T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(Yfuw _ _ _ _ _ T4);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:Yfuv f=true)by(vm_compute;reflexivity);exact(YeP _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A)end]].
match goal with Enter:QJ.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4&_&Look4&_).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- _ _|discriminate Look4].
assert(Fr:forall x,Yj x=Yj u2 ->Yj x=Yj z0).
{ intros x Ex;rewrite Ex;change(Yj z2=Yj z0);rewrite EqFr;reflexivity. }
destruct(Ya5 _ _ _ _ T4)as[(_& <-)|(p5&v5&E5&T5)].
- lazymatch goal with|-exists _,Yn ?c _/\_=>assert(F0:Yj c=Yj z0)by(apply Fr;reflexivity);exists stop;split;[change(Yn(Yj c)stop);rewrite F0;exact Hz|exact(YxI z0 c stop ws item F0 Wz)]end.
- exfalso;unfold YwM in E5;cbn[Yh guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(Yfuw _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.
Theorem Yhyh input ctxt s0 k sys h lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yfv7 start h ->Yfus h lower.
Proof.
intros D start main M Sys At Time U P Before en z v Cache Run End.
destruct(Yfv6 h en(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys At))Cache)as(x&Mark&Tail).
destruct(Before x Mark)as(hp&ws&item&Heap&Limit&Work&Ready).
pose proof(reached_trans _ _ _ _ _ _ At Mark)as Site.
destruct(Yhyg input ctxt s0 k sys x en hp lower ws item D Sys Site U P Work Heap Limit Ready(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Tail)as(next&H&R).
exists next,ws,item;split;[exact H|split;[|exact R]].
exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)(proj1 Work)).
Qed.
End QcJg.
Module QCP.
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
Import QT9 Qag QaF QaW Qa7 QlC QlU Qbg QcY Qdh Qaf QJ QY Qks QN QG Qjb.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yhyi input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys p u ->YcuB u YaG 64.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YcvU input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YJ _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaG Ytq YeH=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
Lemma Yw5 {F}(s t:state 64 F)p:code s=Yi ->reached Yz s p t ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs").
Proof.
intros C Path.
exact(proj2(Yai _ _(proj1 block_pointer_after_init)Yz s p t C ltac:(vm_compute;reflexivity)Path)).
Qed.
End QCP.
Module QcJh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QBI QiP Qbc QbIM QbFK QbN7 QbIE QbIb QT Qag QCP Qav Qb9a QCF Qan QaF Qdr Qea QyI QgY Qxq QQ Qac Qai Qci QfT Qko Qaf Qgv QJ QaV Qaj QEv QY QN SiteTracker QG Qar Qad QbKP QbN6 QGl.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Import SourceSemantics.
Local Definition leaf_site:=YZU(strlit "ws_account_leaf").
Local Example leaf_excluded:forallb(YaF leaf_site YmW)(functions guestAst)=true/\ forallb(YaF leaf_site YjX)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example nibble_same:forallb(Qag.entry_ok YQQ Yf3X)(functions guestAst)=true/\ Qag.keeps_key YQQ Yf3X YwJ=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yhyj input ctxt s0 k sys s t sp lower v base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YwJ s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->YmG sp(globals s) ->lower<=clock t ->evaluate(YwJ,s)=(Some(panSem.Return v),t) ->forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base BsBound Ptr Time Run a High Cap.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
assert(Arena:YZ s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Clock.
refine(Yli leaf_site start s YwJ lower(proj1 leaf_excluded)(proj2 leaf_excluded)eq_refl eq_refl _ _ _ M B U P eq_refl Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Arena)as(hp&fp&top& (H&_) &_&L&_).
destruct(Yhyi input ctxt s0 k sys YwJ s D Sys Path)as(bs&nib&G&N&Below).
assert(Nib:forall p u,reached YwJ s p u ->FLOOKUP(globals u)YQQ=Some(ValWord nib)).
{ intros p u A;rewrite(proj2(Yai _ _(proj1 nibble_same)_ _ _ _ C(proj2 nibble_same)A));exact N. }
assert(Fl:Ykg(Ylf 0)s)by(exists hp;split;[exact H|split;[lia|exact L]]).
assert(Sponge:w2n YG<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(Top:w2n Yy<=w2n a)by exact High.
assert(Fit:w2n bs<=w2n Yy).
{ rewrite(Yw5 sys s _(YJ _ _(proj1 M)_ _ Sys)Path),Base in G;injection G as<-;exact BsBound. }
refine(YfnE s t a nib _ 0 C ltac:(lia)ltac:(lia)Top Nib Fl(Yfum start s M B Root)_ Run Logic.I).
refine(witness_decoder_high start s a sp M B(YYt input ctxt s0 k D)Root Ptr Cap High _).
intros u At.
pose proof(Yxf _ _ _ _ At)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(Yli YIr start u Yws lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M B U P eq_refl(reached_trans _ _ _ _ _ _ Root At)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem Yhyk input ctxt s0 k sys s t sp lower v base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->YmG sp(globals s) ->lower<=clock t ->evaluate(Yh guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run a High Cap.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys Path))as C.
cbn[Yh guestFn_ws_storage_root_of body]in Run.
destruct(Yxv _ s s t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z&last&En&Body&L&Post& ->).
assert(Fn:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(YwJ,One)))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Visit:reached main sys YwJ(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Path|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
assert(T:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Post)as E;change(clock last<=clock z)in E;exact(N.le_trans _ _ _ Time E). }
lazymatch type of Post with evaluate(?q,?y)=_=>pose proof(Ygp _(Yb3 8)q ltac:(vm_compute;reflexivity)y last _(Ydb _ _ _ _ C L)Post)as Data;change(memory last a=memory s a);rewrite(f_equal fst Data:memory last=memory y)end.
exact(Yhyj input ctxt s0 k sys _ z sp lower val base D M B Sys Visit U P Base Limit Ptr T Body a High Cap).
Qed.
Theorem Yhyl input ctxt s0 k sys x t sp lower v base floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YKv x ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->YmG sp(globals x) ->lower<=clock t ->evaluate(YKv,x)=(Some(panSem.Return v),t) ->scratchStart<=floor ->w2n sp<=floor ->Yfup x sp lower floor ->Yfh8 x floor.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run High Bound Trie site y f args b ls rt z val At Here Cases En Body.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Path))as Mx.
pose proof(Yffu x y YKv sp site Mx Ptr(proj1(proj2 storage_cursor_checks))At)as K.
pose proof(reached_child _ _ _ _ _ _(Yaa _ _ _ _ At)(Qko.call_child _ _ _ _ _ _ _ Here En))as Call.
pose proof(YaP _ _ _ _ Call)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct Cases as[->| ->];[|exact(Trie site y args b ls rt z val At Here En K(N.le_trans _ _ _ Time T)Body)].
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(Ydb _ _ _ _(proj1 Mx)At)En Fn)as ->.
intros a A;exact(Yhyk input ctxt s0 k sys _ z sp lower val base D M B Sys(reached_trans _ _ _ _ _ _ Path Call)U P Base Limit K(N.le_trans _ _ _ Time T)Body a(N.le_trans _ _ _ High A)(N.le_trans _ _ _ Bound A)).
Qed.
End QcJh.
Module QcJi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbIT QbFM QbIE QbIZ QT QCP Qe0 QbIY QaF QgY QQ Qko Qaf QJ QY QN SiteTracker QG QGO Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Import SourceSemantics.
Lemma Yhym input ctxt s0 k sys s t bs args b ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->reached QG.entry_call start main sys ->reached main sys YKv s ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->forall site x,lreach YKv s site x ->QJ.entry_call x(strlit "trie_lookup")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->YvK x t scratchStart.
Proof.
intros D start main M Sys Path G Limit site x L En Run.
pose proof(reached_trans _ _ _ _ _ _ Path(Yaa _ _ _ _ L))as Site.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys Site))as C.
destruct(Yhyi input ctxt s0 k sys site x D Sys Site)as(bs' &nib&B&N&Bound).
rewrite(Yw5 sys x _(YJ _ _(proj1 M)_ _ Sys)Site),G in B;injection B as<-.
assert(Fn:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(Yh guestFn_trie_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Yfh0(set_locals ls(dec_clock x))t v nib C N ltac:(lia)Run)as(_&Keep).
intros a A;change scratchStart with(w2n Yy)in A;exact(Keep a ltac:(lia)).
Qed.
Theorem Yhyn input ctxt s0 k sys h rec bs pl rows n bo arr tx log builder msg fence first ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->Yfh3 h rec ->YQ4 h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start main M Sys Path G Limit Sites p s args b ls rt t v L Here En Run(Ms&_)Bank.
destruct(proj1(proj2(proj1 Bank)))as(base&cap&top&_&_&Ptr&Bound&_).
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YfV,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Ms)En Fn)as ->.
pose proof(reached_child _ _ _ _ _ _(Yaa _ _ _ _ L)(Qko.call_child _ _ _ _ _ _ _ Here En))as Enter.
refine(Yfg0(set_locals ls(dec_clock s))top(w2n rec)Ms Ptr Bound _).
intros x z val Route Sp End.
pose proof(reached_trans _ _ _ _ _ _ Enter Route)as Visit.
destruct(Sites x z val top Visit Sp Bound End)as(Arena&Rest).
split;[exact Arena|].
intros q y f inputs body local sh u rv At Call Leaf Entry Body.
destruct Leaf as[Root|[Trie|[Hash| ->]]].
- exact(Rest q y f inputs body local sh u rv At Call(or_introl Root)Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_introl Trie))Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_intror Hash))Entry Body).
- intros a A;exact(Yhym input ctxt s0 k sys x u bs inputs body local sh rv D M Sys(reached_trans _ _ _ _ _ _ Path Visit)G Limit q y At Entry Body a(N.le_trans _ _ _(YcS s ev rec(proj1 Bank))A)).
Qed.
End QcJi.
Module QcJj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbIP QbIR QT Q5e Qe0 QbW QKo QDD QJl QaF Qao QbE QbO2 QaE QaU QrD Qkg QQ Qa9 QgT QaK QN Q1C SiteTracker Qay Qby Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Definition Yhyo f:=bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "set_transient_storage").
Lemma Yhyp:create_checked Yhyo(Yh guestFn_op_tstore)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhyq {F}(h t o:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->qbb o ev rec h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->qbb o ev rec t.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(YhyF h t o ev rec _ r Yhyo Yhyp M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold Yhyo in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt rv z At(Bank&Buf)En Body Flow.
pose proof(YcS x ev rec(proj1 Bank))as Floor.
destruct(Yxk guestFn_op_tstore h x z site args b ls rt rv kb ltac:(unfold YGM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
refine(YDt o x z ev rec Fr Gap _ _ Bank Buf);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt rv z At(Bank&Buf)En Body Flow.
pose proof(YcS x ev rec(proj1 Bank))as Floor.
refine(YDt o x z ev rec Fr Gap _ _ Bank Buf).
+exact(Yfgi x z args b ls rt rv(Ydb _ _ _ _(proj1 M)At)En Body).
+assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
intros a Addr;exact(Yfgm h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt rv M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Floor Addr)).
Qed.
Theorem Yhyr {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->qbb s ev rec t.
Proof.
intros Ms Fr Gap St Buf R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
refine(Yhye s t ev rec 93 ltac:(cbn;tauto)Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh Live z r Body Flow.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycs s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YRS h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRU h bs pl rows n bo arr tx log builder msg fence first ev kb(YRT h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
refine(Yhyq h z s bs pl rows n bo arr tx log builder msg fence first ev rec kb r Mh Ready(proj1(proj1(proj1(proj1 Live))))Fr Gap _ Fit Before After _ _ _ Order Live Body Flow);now rewrite G.
Qed.
End QcJj.
Module QcJk.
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
Import Qh2 QbW QaF Qao QbE Qah Qzy Qzm QaE Qkg QcJj QQ Qac QJ QaK QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yhys(s:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,Yam s bs pl rows n bo arr tx log builder msg fence first/\ w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)).
Theorem Yhyt input ctxt s0 k(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YaC s ev rec ->Yae s ev ->YH ev ->w2n rec+104<=w2n ev ->Yhys s ev rec ->qbb s ev rec t.
Proof.
intros D start Site Fetch Run St Buf Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&Before&After&J&Cap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Yk2 input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
exact(Yhyr s t ev rec bs pl rows n bo arr tx log builder msg fence first kb(path_mapped _ _ _ _ M Site)Fr Gap St Buf R Key ltac:(change sourceBase with 2701131776 in Lo;lia)Space Before After J Cap Sk Order Fetch Run).
Qed.
End QcJk.
Module QRh.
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
Import QdZ Qe0 QbW Qan Qaa Qao Qgo Qfs Qbd QaK QN Qkj.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Definition Yhyu {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first,Yam s bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs.
Lemma Yhyv {F}(s:state 64 F)msg bs pl rows n bo arr tx log builder other fence first:Yhyu s msg ->Yd7 s bs pl rows n bo arr tx log builder other fence first ->w2n YG<=w2n bs/\ exists p rs count b ar lg tag f j,Yd7 s bs p rs count b ar tx lg tag msg f j.
Proof.
intros(b0&p&rs&count&b&ar&t0&lg&tag&f&j&R&Low)(T&Index).
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&B&V&_).
pose proof T as(_&_&_&_&_&_&_&_&_&_&_&_&G&H&_).
rewrite G in B;injection B as<-;rewrite H in V;injection V as<-.
split;[exact Low|exists p,rs,count,b,ar,lg,tag,f,j;exact(conj R Index)].
Qed.
Lemma Yhyw {F}(s:state 64 F)msg:Yhyu s msg ->w2n(msg+n2w 32)%w+8<=scratchStart.
Proof.
intros(_&_&_&_&_&_&_&_&_&_&first& (hp&_&_&_&_&_&Limit&_&_&_&Fit&Top&_) &_).
change(w2n hp<=scratchStart)in Limit.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma YZm {F}(a:state 64 F)ev rec x v:w2n x+8<=scratchStart ->YaC a ev rec ->memory a x=v ->cellP a ev rec x v.
Proof.
intros Low St Eq;split;[exact St|split;[|exact Eq]].
destruct St as((_&_&_&base&sp&cap&fp&top&B&_&_&_&_&Floor&_) &_).
intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;left;lia.
Qed.
Lemma YWE {F}(a:state 64 F)ev rec x:YH ev ->w2n rec+104<=w2n ev ->YaC a ev rec ->w2n x+8<=scratchStart ->YmS ev rec x/\Ye9 ev rec x/\cellP a ev rec x(memory a x).
Proof.
intros Fe Gap Live Low.
pose proof(YcS a ev rec Live)as Floor.
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(A:forall i,i<=232 ->x<>(ev+n2w i)%w).
{ intros i Size E;rewrite E,Yo in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split;[left;exact Low|intros i I;apply A;cbn in I;lia]|].
split;[split;[intros i I;apply A;cbn in I;lia|]|exact(YZm a ev rec x _ Low Live eq_refl)].
intro E;rewrite E,Yo in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QRh.
Module QcJl.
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
Import QaC QbbE QZ QT QU Qaa QaE QQ Qac QJ Qab QmE QkY QsM Qb0R QHU QaK QVo QN Qat Qau QaT Qae Qa0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Lemma Yhyx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->Yl t msg 32=Yl s msg 32.
Proof.
intros R Member Field M T Body.
destruct(Yz4 s bs pl rows n bo arr tx log builder msg fence first spec tab R Member Field)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
subst tab.
destruct R as(h&_&_&_&H&_&_&_&_&FM&Top&Fit&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(Lo&Size&End).
assert(Cell:YC fence(w2n first-w2n fence)(msg+n2w 32)%w).
{ unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct Body as[(key&value&K&V&Run)|Run].
- exact(Yla s t hp row key value ret Ready Hp Hi M T K V Run fence _ _ Lo Size End(proj1(YfK _ _)Apart _ _ Own)Cell).
- apply(YwH s t row hp ret Ready(proj1 M)T Run).
intros(x&k&Seg&C);pose proof(Apart _ _ x k Own Seg);unfold YC,YU in*;lia.
Qed.
Lemma Yhyy {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value(Map:mapped start) (Layout:Yam s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO))) (Member:List.In spec tx_rows) (Field:Yl s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl s msg 32.
Proof.
intros Value Visit Run.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YEH root start s t hp log tab key value ret Ms Ptr Hi ltac:(pose proof(w2n_lt tx);lia)J Cap Tab Key Value Visit Run)as(en&last&v&stop&count&At&Eval&End&_&Te&Ke&V&Al&Span&_&Names&Domain&Byte&Frame).
assert(Stop:Yn en stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(In:Yam en bs pl rows n bo arr tx log builder msg fence first).
{ apply(YeVF s en bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Al Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
assert(Slot:Yl en tx(record_offset spec)=Word tab).
{ rewrite<-Field;unfold Yl;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
change(Yl(Yj t)msg 32=Yl s msg 32);rewrite End.
refine(eq_trans(Yhyx en last bs pl rows n bo arr tx log builder msg fence first spec tab v In Member Slot(path_mapped _ _ _ _ Map At)Te(or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval))))))_).
exact(proj1(YgVg s en bs pl rows n bo arr tx log builder msg fence first hp stop Layout In Ptr After Domain Byte Frame)).
Qed.
Lemma Yhyz {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret(Map:mapped start) (Layout:Yam s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO))) (Member:List.In spec tx_rows) (Field:Yl s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl s msg 32.
Proof.
intros Visit Run.
destruct(Yeau root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(en&last&v&Seen&Eval&End&Live&Table&Key&Old&_&hp&top&Ptr&_&_&_&_&_&Dom&Byte&Frame)].
- exact(f_equal(fun z=>fst z(msg+n2w 32)%w)Early).
- change(Yl(Yj t)msg 32=Yl s msg 32);rewrite End.
exact(eq_trans(Yhyx en last bs pl rows n bo arr tx log builder msg fence first spec tab v Live Member(eq_trans(Old _(transaction_field_fits spec Member))Field) (path_mapped _ _ _ _ Map Seen)Table(or_intror Eval)) (proj1(YgVg s en bs pl rows n bo arr tx log builder msg fence first hp top Layout Live Ptr After Dom Byte Frame))).
Qed.
End QcJl.
Module QcJm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QCO Qbw Qbc QaD QbIQ QbFK Qey QZ QT Qxv Qec FirstDirectRows QL7 Qv8 Qw6 QDD Qaa Qao QnJ QgY QaE QaU QQ Qa9 QfP Qax QdK QIA Qko Qaq QJ QcJl QaK QN QyK SiteTracker Qay Qby QaT Qae QaA QanD Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Local Example journal_parameters:sget(Qko.params(strlit "jset"))(strlit "key")=Some One/\ sget(Qko.params(strlit "jset"))(strlit "value")=Some One/\ sget(Qko.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yhz0 {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret:YeVY u args bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl u msg 32.
Proof.
intros(M&Ru&_&J&Cap&Ts&row&rest&Row& ->)Before After Hg En Run.
destruct(YeVT u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab&T&Slot).
pose proof(QyK.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in*.
assert(Ms:mapped s)by(destruct M as(C&D);split;[exact C|exact D]).
pose proof(Yhb u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk&Sv&Dk).
destruct Hg as[->| ->].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QL7.YeVV)as ->.
destruct(So _ _ Sk)as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] &V&Shv);try discriminate Shv.
exact(Yhyy _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run).
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QL7.YeVW)as ->.
destruct(So _ _ Dk)as([[key]| |] &K&Sh);try discriminate Sh.
exact(Yhyz _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run).
Qed.
Theorem Yhz1 {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->sok(params(strlit "set_transient_storage"))e ->lreach(Yh guestFn_set_transient_storage)e q u ->YN q g args ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yah r ->Yl t msg 32=Yl u msg 32.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow.
pose proof(YeVa e u q g args bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:YeZ g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcN u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)as(ret& ->).
exact(Yhz0 u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret Owner Before After Kind Enter Run).
Qed.
Definition Yhz2 {F}(e:state 64 F)(msg:word 64):=forall u t g args ret,lreach YBq e(panLang.Call(Some(None,None))g args)u ->g=strlit "jset" \/g=strlit "jdel" ->evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl u msg 32.
Lemma Yhz3 {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->sok(params(strlit "set_transient_storage"))e ->Yhz2 e msg.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y5k _ _ _ _ _ Call))). }
exact(Yhz1 e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I).
Qed.
Theorem Yhz4 {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->sok(params(strlit "set_transient_storage"))e ->evaluate(YBq,e)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl e msg 32.
Proof.
intros M R Before After J Cap Sk Order So Run.
set(a:=(msg+n2w 32)%w).
change(memory t a=memory e a).
pose proof(Yhz3 e bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&_&Hi&_&TxF&FM&MF&FH&_).
assert(Off:w2n a=w2n msg+32)by(unfold a;rewrite Yo by(pose proof(w2n_lt h);lia);reflexivity).
assert(Past:w2n(YD bs)+52<=w2n a)by(destruct Order;lia).
assert(Fit:w2n(YD bs)+52<=scratchStart)by(destruct Order;change scratchStart with 2952790016;rewrite YGb in Hi;lia).
cbn[YBq Yh guestFn_set_transient_storage body]in Run.
destruct(Yxv YBq e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(QgY.lookup_body e _ _ _ _ _ _ _ _ C En1 YeVZ)as ->.
destruct(YjT(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxv _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Ydb _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb3 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror Past)). }
rewrite<-Same.
destruct(Yfgk _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey).
- pose proof(Ydb _ _ _ _ C Ln)as C2.
destruct(Yxv _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yeb _ _ _ _ _ _ _ _ YeA D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdX(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&_).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaE(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
pose proof(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest)as Keep.
unfold Yl in Keep;fold a in Keep;rewrite Keep.
destruct(YeTF _ _ _ _ E5)as(_&_&_&Writes).
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YoU in D.
injection D as<-;injection E as<-;apply YeKy;[lia|].
change(w2n h+8*4<dimword 64);rewrite YGb in Lim;change(dimword 64)with 18446744073709551616;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem Yhz5 {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yah r ->Yl t msg 32=Yl y msg 32.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow.
destruct(YeVi h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt M Rh Ev Fr Kb Fit L Here En)as(Rq&Mc&Gc).
pose proof(Ydb _ _ _ _(proj1 M)L)as C.
assert(Quiet:YeZ(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret& ->).
pose proof(QyK.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YeVj)as ->.
exact(Yhz4 _ t bs pl rows n bo arr tx log builder msg fence first ret Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run).
Qed.
End QcJm.
Module QRY.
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
Import Q4B QeU Qbc QbYo QtO QbNi QbIP QbIS QbIR QZ QT QU Qh2 Qf6 QdZ Qe0 QbW QKo QDD QJl QaF Qaa Qao QEK Qah Qzy Qzm QaE QaU Qfs QrD QcJk QQ Qa9 QzB Qbd Qac Qaz QJ QgT Qab Qaj QYe QfM QgH QN QKi SiteTracker QG Qap Qkj Qay Qby QfN Qad.
Import QRh QcJm QaK.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
  Lemma Yhz6 {F} main(start a out:state 64 F)ev rec op addr name body: (exists n,Yge(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->FLOOKUP Yi name=Some([], (body,One)) ->reached main start Yz a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ye9 ev rec addr -> (forall h y r,reached main start body h ->Yj h=Yj a ->evaluate(body,h)=(r,y) ->Yah r ->cellP y ev rec addr(memory a addr)) ->evaluate(Yz,a)=(None,out) ->memory out addr=memory a addr.
Proof.
intros Route Lookup Site Fetch M Fe Gap Low Hand Body Call.
set(en:=YaY a(n2w op)).
pose proof(YiG main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,Yj y=Yj x ->cellP x ev rec addr(memory a addr) ->cellP y ev rec addr(memory a addr)).
{ intros x y SF St;exact(cellP_data x y ev rec addr _(f_equal(@Yx _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main start en z op _ _ ret Route Lookup(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main start en z op _ _ exn Route Lookup(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(YaB YE Yz a)as(k&W).
destruct(Yg2 a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(((Ez&Cz&Bz&Sz) &_) &_&Same).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YoY entry u ev rec err v[strlit "ev"]eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(_&Keep).
rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same.
Qed.
Lemma YXx {F} main(start a out:state 64 F)ev rec op addr:List.In op YCg ->reached main start Yz a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ye9 ev rec addr -> (forall h y r,reached main start(Yh(YuQ op))h ->Yj h=Yj a ->evaluate(Yh(YuQ op),h)=(r,y) ->Yah r ->cellP y ev rec addr(memory a addr)) ->evaluate(Yz,a)=(None,out) ->memory out addr=memory a addr.
Proof.
intro Byte;exact(Yhz6 main start a out ev rec op addr _ _(YG7 op Byte)(YG6 op Byte)).
Qed.
Theorem Yhz7 {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->scratchStart<=w2n rec ->YaC h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->w2n kb+32<=w2n bs ->YmS ev rec addr ->cellP h ev rec addr(memory h addr) -> (w2n rec<=w2n addr \/addr=(msg+n2w 32)%w) ->cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp&_&_&_&_&_&_&BT&TF&FM&Top&FitM&_).
assert(Off:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(LowWord:w2n(msg+n2w 32)%w+8<=scratchStart)by(pose proof R as(p&_&_&_&_&_&Lim&_&_&_&Size&End&_);change(w2n p<=scratchStart)in Lim;lia).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(Y3j(Yh guestFn_op_tstore)h P Move YMj _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YMj in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAm f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yug;intros x b ls rt o z At Current En Body Flow.
exact(YDD _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (Yb3 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(Yxk guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YGM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(YKQ x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))as Stack.
destruct Mode as[A|Eq];[exact(YPM x z ev rec addr _ Fr Gap A Current Stack High)|subst addr].
assert(Away:w2n kb+32<=w2n(msg+n2w 32)%w)by lia.
exact(YZm z ev rec _ _ LowWord Stack(eq_trans(Words(msg+n2w 32)%w(or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(Yfgm h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Lo Addr)). }
pose proof(YKQ x z ev rec Fr Gap(Yfgi x z args b ls rt o(Ydb _ _ _ _(proj1 M)At)En Body)High(proj1 Current))as Stack.
destruct Mode as[A|Eq];[exact(YPM x z ev rec addr _ Fr Gap A Current Stack High)|subst addr].
exact(YZm z ev rec _ _ LowWord Stack(eq_trans(Yhz5 h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow)(proj2(proj2 Current)))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yhz8 input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YaC s ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) -> (addr=(ev+n2w 112)%w \/addr=(msg+n2w 32)%w) ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&_&_&Lim&BFit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Yk2 input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YcS s ev rec St)as Low.
assert(Cells:YmS ev rec addr/\Ye9 ev rec addr/\cellP s ev rec addr(memory s addr)).
{ destruct Mode as[->| ->];[exact(Y9d s ev rec Fr Gap St)|].
apply YWE;[exact Fr|exact Gap|exact St|].
change(w2n Yy)with scratchStart in Lim;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct Cells as(Clear&Hand&Live).
refine(YXx _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycs s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YRS h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YRU h bs pl rows n bo arr tx log builder msg fence first ev kb(YRT h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:YaC h ev rec)by exact(YeB s h ev rec(f_equal(@Yx _)E)St).
rewrite<-(f_equal(@memory _ _)E:memory h=memory s).
refine(Yhz7 h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yx _)E)Live).
- destruct Mode as[->|Same];[left|now right].
pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yhz9 input ctxt s0 k(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YaC s ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yhys s ev rec ->Yl t ev 112=Yl s ev 112.
Proof.
intros D start Site Fetch Run St Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&Before&After&J&Cap).
exact(Yhz8 input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first _ D Site Fetch Run St Fr Gap R Before After J Cap(or_introl eq_refl)).
Qed.
End QRY.
Module QcJn.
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
Import QbIT QT Qag Qh2 QbW QaF Qao QbE Qah Qa7 Qzy Qzm Qkg QcJb QdH QQ Qac Qdh QJ Qab Qaj QY QN Q1C QG Qay Qby Qte QRY QYe Qe0 QZ QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydx Yz=true.
Proof. vm_compute;reflexivity. Qed.
Definition storage_read_frames(s:S)(ev rec:word 64):=forall h,reached Yz s(Yh guestFn_op_sload)h ->Yj h=Yj s ->forall bs pl rows n bo arr tx log builder msg fence first a b,Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->YQ4 h rec bs pl rows n bo arr tx log builder msg fence first ev.
Theorem YhzA input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YaC s ev rec ->Yae s ev ->YH ev ->w2n rec+104<=w2n ev ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->storage_read_frames s ev rec ->qbb s ev rec t/\Yl t ev 112=Yl s ev 112.
Proof.
intros D start Site Fetch Run St Buf Fr Gap L Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Handler:forall h z r,reached Yz s(Yh guestFn_op_sload)h ->Yj h=Yj s ->evaluate(Yh guestFn_op_sload,h)=(r,z) ->Yah r ->qbb s ev rec z/\Yl z ev 112=Yl s ev 112).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:qbb s ev rec h)by exact(YhJ s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf)).
pose proof(YnM s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
assert(All:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u A;pose proof(reached_trans _ _ _ _ _ _ At A)as R.
destruct(Yk2 input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(KeyH:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key. }
pose proof(YhyV h z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mh Rh(proj1(proj1(proj1(proj1 Live))))Fr Gap KeyH ltac:(change sourceBase with 2701131776 in Lo;lia)Space All Order(Frames h At E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh) (conj(conj(proj1(proj1 Live))(fun addr _=>eq_refl))(proj2 Live))Body Flow)as(((Stack&Obs) &Bz) &Slot).
split;[|unfold Yl;rewrite<-(f_equal memory E:memory h=memory s);exact Slot].
refine(conj(conj Stack _)Bz).
intros addr W;rewrite(Obs addr W);exact(proj2(proj1 Live)addr W).
}
split.
- refine(Yhye s t ev rec 84 ltac:(cbn;tauto)Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh I z r Body Good;exact(proj1(Handler h z r At E Body Good)).
- destruct(Y9d s ev rec Fr Gap St)as(_&Hand&_).
refine(YXx Yz s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap(YcS s ev rec St)Hand _ Run).
intros h z r At E Body Good.
destruct(Handler h z r At E Body Good)as(((Stack&Obs) &Bz) &Slot).
destruct(Y9d z ev rec Fr Gap Stack)as(_&_&Cells).
unfold Yl in Slot;now rewrite<-Slot.
Qed.
End QcJn.
Module QcJo.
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
Import QbN8 QbIa QbIb QT QCP QcJh QcJi Qaw Qe0 QbW QaF Qah QcJn QQ Qai Qaf QJ QaV QY QN QG Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhzB lower(s:S)(ev rec:word 64):=forall h,reached Yz s(Yh guestFn_op_sload)h ->Yj h=Yj s ->Yfus h lower.
Theorem YhzC input ctxt s0 k(s t:S)ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaC s ev rec ->YhzB lower s ev rec ->storage_read_frames s ev rec.
Proof.
intros D start U P Sys Run Time Live Cache h Body E bs pl rows n bo arr tx log builder msg fence first a b L.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yac _ _ _ D).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs0&Ts&_).
rewrite(Yw5 s h _(YJ _ _(proj1 M)_ _ Sys)Body)in Bs0.
assert(EndTime:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(Yfut start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P(Cache h Body E))as Writers.
pose proof(Yfh6 start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ EndTime(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfh9 input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec Live)(Yhyl input ctxt s0 k s x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec Live)Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yhyn input ctxt s0 k s _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
exact Frames.
Qed.
End QcJo.
Module QsT.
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
Import QT Qh2 QbW QaF Qao Qah Qzy Qzm QdH QQ Qac QJ Qab Qaj QN QG QcJg QcJo QCP QbNB QoP Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Y3Y(start s:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first a b,Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b/\ YO2 start(Yj s)bs pl rows n bo arr tx log builder msg fence first.
Theorem YhzD input ctxt s0 k(s t:S)ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaC s ev rec ->YH ev ->Y3Y start s ev rec ->YhzB lower s ev rec.
Proof.
intros D start U P Site Run Time St Fr(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&L&Head)h At E.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YnM s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Yk2 input ctxt s0 k s _ _ D Site At)as(block&B&Sk).
rewrite(Yw5 s h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(TimeS:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
refine(Yhyh input ctxt s0 k s h lower D M Site At TimeS U P _).
refine(YfvD start h bs pl rows n bo arr tx log builder msg fence first Mh Order _).
refine(YgEE start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Mh Rh _ Fr _ ltac:(change sourceBase with 2701131776 in Lo;lia)Space Sk Order _).
- rewrite G;exact(proj1(proj1 St)).
- rewrite G;exact Key.
- rewrite E;exact Head.
Qed.
End QsT.
Module QcJp.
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
Import QaC Qb0 QZ QT QEr QU Qec FirstDirectRows Qw6 QE9 Qaa Qao QQ Qa9 Qg7 Qax QaB Qab Qbu QsM QaK QavU QN Qat Qau Qay Qby QH0 QaT Qae QaA.
Import QCO.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Definition YhzE(bs msg ptr:word 64):=ptr=(msg+n2w 32)%w \/ (88<=w2n ptr/\w2n ptr+8<=w2n bs).
Lemma YhzF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o spec tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In spec(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall ptr,YhzE bs msg ptr ->memory t ptr=memory s ptr.
Proof.
intros R Member Field M T K V Run ptr Protect.
destruct(YeEG s bs pl rows n bo arr tx log builder msg fence first o spec tab R Member Field)as(hp&row&Hp&Hi&Address&Ready&Apart&Bounds).
subst tab.
pose proof R as(h&_&_&_&H&_&_&_&_&FM&Top&Fit&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct Protect as[->|[Low High]].
2:{ assert(Older:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;do 5 right;auto. }
destruct(Bounds _ _ Older)as(Lb&Sz&HiB).
refine(Yla s t hp row key value ret Ready Hp Hi M T K V Run(n2w 88)_ ptr Lb Sz HiB(proj1(YfK _ _)Apart _ _ Older)_).
unfold YC;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(Lo&Size&End).
assert(Cell:YC fence(w2n first-w2n fence)(msg+n2w 32)%w).
{ unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
exact(Yla s t hp row key value ret Ready Hp Hi M T K V Run fence _ _ Lo Size End(proj1(YfK _ _)Apart _ _ Own)Cell).
Qed.
Lemma YhzG {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev v:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Ybh c ev msg ->Yal bs tx ->Yam c bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->forall ptr,YhzE bs msg ptr ->memory t ptr=memory c ptr.
Proof.
intros M Fr Ev Sk Links Order Rx Run ptr Protect.
pose proof(proj1 M)as C.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YCh in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFK c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhb c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbM _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YD bs)))by(unfold x1;lk;reflexivity).
destruct(YeWw x1 ev(YD bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Rx as(h&_&_&_&_&_&Hy&BsTx&TxF&FM&MF&FH&_).
pose proof Fr as(EvLo&EvHi&_);change scratchEnd with 2965299200 in EvHi.
change(w2n h<=scratchStart)in Hy.
destruct Order as(KL&KH).
assert(Lw:w2n(YD bs)+52<=w2n(ev+n2w 176)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Lm:forall i,i<=176 ->w2n(YD bs)+52<=w2n(msg+n2w i)%w)by(intros i I;rewrite Yo by(pose proof(w2n_lt first);lia);lia).
assert(Link:Y8(memory x1)ev 176=Y8(memory x1)msg 160).
{ change(memory x1)with(memory z1);unfold Y8;rewrite !U1 by(right;first[exact Lw|apply Lm;lia]);exact(proj2 Links). }
assert(Field:Yl e msg 160=Word tab)by exact(Y9e x1 _ _ tab Slot Link).
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)by exact(Yhb z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Final:Yj(YcU c u1(strlit "k"))=Yj u2).
{ change(Yj u1=Yj u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
pose proof(YhzF e u2 bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)tab _ _ v2 Re warm160 Field Me T K V Run2 ptr Protect)as Keep.
unfold Yl in*;rewrite(f_equal memory Final:memory(YcU c u1(strlit "k"))=memory u2),Keep.
destruct Protect as[->|[Lo Hi]].
- exact(U1 _(or_intror(Lm 32 ltac:(lia)))).
- apply U1;left;lia.
Qed.
Lemma YhzH {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev v:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Ybh c ev msg ->Yal bs tx ->Yam c bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Yl t msg 32=Yl c msg 32.
Proof.
intros M Fr Ev Sk Links Order Rx Run.
exact(YhzG c t bs pl rows n bo arr tx log builder msg fence first ev v M Fr Ev Sk Links Order Rx Run _(or_introl eq_refl)).
Qed.
End QcJp.
Module QcJq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QEg Qjo QLN QbUW QbZx QbUZ QbUa QT Qa2 QxH FirstDirectRows Qw6 Qao QgY QdP QdH QQ Qa9 Qbb Qac Qaq QJ Qab Qaj QcJp QaK QN SiteTracker Qay Qby Qad.
Import QbhI QbhL.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YhzI {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first -> (forall u site args,lreach opcode h site u ->YN site(strlit "warm_storage_key")args ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\ YbS u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ exists c d,Ydh u bs pl rows n bo arr tx log builder msg fence first ev c d) /\ (forall x site args,lreach opcode h site x ->YN site(strlit "get_storage_original")args -> (forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\ YbS x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ (forall addr,Yhe h bs addr ->Yhe x bs addr) /\site=YpR/\YfW h x tx msg).
Proof.
intros M Links Ev Fr Kb K88 KB Order All Ch.
set(P:=fun u:state 64 F=>(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\ FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\YfW h u tx msg/\ YbS u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ forall addr,Yhe h bs addr ->Yhe u bs addr).
assert(Move:forall u z,Yj z=Yj u ->P u ->P z).
{ intros u z Eq(Sl&E&R&Cu&K).
split;[rewrite(f_equal(@memory 64 _)Eq:memory z=memory u);exact Sl|].
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Yho h u z tx msg R(YgV u z tx msg Eq))|].
split;[exact(YcT u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(Yio u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(split;[intros;reflexivity|exact(conj Ev(conj(YgV h h tx msg eq_refl)(conj Ch(fun addr A=>A))))]).
set(Q:=fun u:state 64 F=>P u/\exists c d,Ydh u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,Yj z=Yj u ->Q u ->Q z).
{ intros u z Eq(Prior&c&d&L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(YnM u z bs pl rows n bo arr tx log builder msg fence first ev c d(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(PrefixSlab:forall(u z:state 64 F), (forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) -> ((forall ptr,~YgIL ev ptr ->memory z ptr=memory u ptr) \/YdV u z(w2n kb)32 \/YdV u z(w2n(YD bs))52) ->forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory z ptr=memory h ptr).
{ intros u z Prior[S|[W|W]]ptr L H;rewrite<-(Prior ptr L H).
- apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
assert(Buff:forall q u f argv bdy ls rt z v,lreach opcode h q u ->YN q f argv ->prefix_call f=true ->QJ.entry_call u f argv bdy ls rt ->evaluate(bdy,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->P z/\(forall c d,Ydh u bs pl rows n bo arr tx log builder msg fence first ev c d ->exists c' d',Ydh z bs pl rows n bo arr tx log builder msg fence first ev c' d')).
{ intros q u f argv bdy ls rt z v Visit Call Allowed En Run(Sl&E&R&Cu&K).
destruct(YH6 h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Allowed En Run E(All q u Visit))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(Ygm6 u z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cu Gl D B)as(Rz&_&_&Kz&Cz).
- destruct Eff as[S|W0];[left|now right].
intros ptr High;apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia.
- split.
+split;[exact(PrefixSlab u z Sl Eff)|].
exact(conj(eq_trans(f_equal(fun gs=>FLOOKUP gs(strlit "ev"))Gl)E) (conj(Yho h u z tx msg R Rz)(conj Cz(fun addr A=>Kz addr(K addr A))))).
+intros c d Lu.
assert(Tables:Yam z bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cz as(_&_&_&top&o&f' &w&Lay&_);exists top,o,f',w;exact Lay. }
exact(YgIM u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Calls:YlF opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ(Yj u)u eq_refl Pre)as(Pu&c&d&Lu).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as(Pz&Lz).
exact(MoveQ z(Yj z)eq_refl(conj Pz(Lz c d Lu))). }
split.
{ intros u site args At Here.
pose proof(YgIE h u Q site args(proj1 M)(MoveQ h(Yj h)eq_refl Qh)Calls At Here)as Ready.
destruct(MoveQ(Yj u)u eq_refl Ready)as((_&E&_&Cu&_) &L).
exact(conj E(conj Cu L)). }
assert(Whole:YlF opcode h P YYI).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
pose proof(Move(Yj u)u eq_refl Pre)as Pu.
unfold YYI in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- exact(Move z(Yj z)eq_refl(proj1(Buff q u f argv bdy ls rt z v Visit Call Prefix En Run Pu))).
- apply bool_decide_spec in Warm;subst f.
destruct Pu as(Sl&E&R&Cu&K).
pose proof(YgIE h u Q q argv(proj1 M)(MoveQ h(Yj h)eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ(Yj u)u eq_refl Ready)as(_&c&d&Rm& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Visit))as Mu.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yw2)as ->.
set(en:=set_locals ls(dec_clock u))in*.
destruct(Ygm4 en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb Mu Fr E(All q u Visit) (Yi2 u en fl ev c d eq_refl Car)L Order(YcT u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Run)as(Rz&_&_&Kz&Cz).
apply(Move z(Yj z)eq_refl).
split.
{ intros ptr Lo Hi;assert(LowPtr:88<=w2n ptr)by lia;rewrite<-(Sl ptr Lo Hi).
exact(YhzG en z bs pl rows n bo arr tx log builder msg fence first ev v Mu Fr E(All q u Visit)L Order(Yhb u en _ _ _ _ _ _ _ _ _ _ _ _ Rm eq_refl eq_refl eq_refl eq_refl)Run ptr(or_intror(conj LowPtr Hi))). }
split;[exact(eq_trans(YbN(strlit "ev")_(YbK _ 8)_ ProofBatch0096.QbZx.warm_ev en z _(proj1 Mu)Run)E)|].
refine(conj(Yho h u z tx msg R(Yho u en z tx msg(YgV u en tx msg eq_refl)Rz)) (conj Cz _)).
intros addr A;exact(Kz addr(Yio u en bs addr eq_refl(K addr A))). }
intros x site args At Here.
destruct(YgIG h x P site args(proj1 M)(Move h(Yj h)eq_refl Initial)Whole At Here)as(End&Shape).
destruct(Move(Yj x)x eq_refl End)as(Sl&_&Rx&Cx&Kx).
exact(conj Sl(conj Cx(conj Kx(conj Shape Rx)))).
Qed.
Theorem YhzJ {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first -> (forall x site args,lreach opcode h site x ->YN site(strlit "get_storage_original")args -> (forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\ YbS x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ (forall addr,Yhe h bs addr ->Yhe x bs addr) /\site=YpR/\YfW h x tx msg).
Proof.
intros M Links Ev Fr Kb K88 KB Order All Ch.
exact(proj2(YhzI h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 KB Order All Ch)).
Qed.
End QcJq.
Module QcJr.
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
Import Qag QaF QaW Qa7 QlC Qbg Qaf QJ QbX QN QG QhU QaxM QYJ.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Lemma YhzK input ctxt s0 k sys ws kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->FLOOKUP(globals sys)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals sys)Yeu=Some(ValWord kb) ->Ya6 start ws/\w2n kb+128<=w2n ws.
Proof.
intros D start Root Ws Key.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _ C _ _ Visit)as Cs.
rewrite(proj2(Yai _ _(proj1 ws_pointer_after_init)_ st _ sys Cs(proj2 ws_pointer_after_init)From))in Ws.
split.
2:{ destruct(YfYU input ctxt s0 k st D Visit)as(key&world&Named&Other&Room).
rewrite(proj2(Yai _ _(proj1(proj2(proj2 evm_startup_checks)))YeH st _ sys Cs eq_refl From))in Key.
rewrite Named in Key;injection Key as<-;rewrite Other in Ws;injection Ws as<-;exact Room. }
destruct(Y75 input ctxt s0 k st D Visit)as(hp&other&bs&item&_&_&_&_&_&Work& (Name&_) &_).
rewrite Ws in Name;injection Name as<-;exact Work.
Qed.
End QcJr.
Module Qer.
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
Import QmC QcD Qjo Qhc QZ QaF Qzy QbX QcJr QaQ Qau QG QayE Qat Qa9 Qay QJ.
Open Scope N_scope.
Local Opaque evaluate guestAst.
  Definition Yud(bs tx msg:word 64)item:=forall c k,YV item c k -> (w2n c+k<=w2n bs \/w2n(YD bs)+64<=w2n c) /\ YU tx 72 c k/\YU msg 176 c k.
  Definition Yko {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=exists ws item,Yud bs tx msg item/\Ych s ws bs/\Yaz s ws item/\ Y7 s bs tx msg fence first(Ynn ws item bs pl rows n bo arr tx log builder fence first).
Theorem Yj2 input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Yko s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->Yal bs tx/\ exists ws item,w2n ws<=w2n bs/\Ya6 start ws/\ w2n kb+128<=w2n ws/\Yud bs tx msg item/\Ych s ws bs/\ YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first/\ (forall b len,Yoo ws item b len ->YU b len bs 80).
Proof.
intros D start Site(ws&item&Loc&Placed&Cache&Group)Kb.
pose proof Group as(hp&o&f&w&H&Al&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof Cache as(top&_&_&_&_&Name& (_&Tab) &_&Room&Ready).
destruct(YhzK input ctxt s0 k s ws kb D Site Name Kb)as(Work&PW).
destruct(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(KeyLo&KeyHi).
assert(WS:w2n ws+40<=w2n bs).
{ pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child&Slot&End&_).
unfold Yl in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
lia. }
assert(Band:forall b len,Yoo ws item b len ->w2n ws<=w2n b/\(w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b)).
{ intros b len[(-> & ->)|Seg];[lia|].
pose proof(ready_segments_above s top item Ready b len Seg).
split;[lia|exact(proj1(Loc b len Seg))]. }
split;[exact(conj KeyLo KeyHi)|].
assert(Low:w2n ws<=w2n bs)by lia.
exists ws,item;refine(conj Low(conj Work(conj PW(conj Loc(conj Placed _))))).
split.
- refine(YQo s ws item kb bs pl rows n bo arr tx log builder msg fence first Cache _ _ Group).
+intros b len R;specialize(Band b len R);unfold YU;lia.
+intros b len R;specialize(Band b len R);unfold YU;lia.
- intros b len R;specialize(Band b len R);unfold YU;lia.
Qed.
End Qer.
Module QcJs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC Qbh8 QEg Qjo QbhL Qb3 QbUW QbZx QbUZ QbUa QbNn QT Qa2 QxH Qw6 Qao QgY QdP QdH QQ Qa9 Qac Qaq Qab QcJq Qkf QN SiteTracker Qay Qby Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YhzL {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->forall x site args ls,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->Ycb h(set_locals ls(dec_clock x))bs tx msg fence first.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache x site args ls Lex Here.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\ Ycb h u bs tx msg fence first).
assert(Move:forall u z,Yj z=Yj u ->P u ->P z).
{ intros u z E(Name&R);split.
- rewrite(f_equal(@globals 64 _)E:globals z=globals u);exact Name.
- exact(Yfc h u z bs tx msg fence first R(Ya4 u z bs tx msg fence first E)). }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(Whole:YlF opcode h P YYI).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yj u)u eq_refl Pre)as(E&Ru).
apply(Move z(Yj z)eq_refl).
unfold YYI in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(YH6 h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Prefix En Run E(All q u Visit))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[now rewrite G|].
refine(Yfc h u z bs tx msg fence first Ru _).
refine(YJM u z kb bs pl rows n bo arr tx log builder msg fence first(Ru _(proj1 Links))Low Fit Order G D B _).
intros ptr Small A Z;destruct Eff as[S|[Early|Key]].
+apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);change scratchStart with(w2n Yy)in H;lia.
+exact(Early ptr A).
+exact(Key ptr Z).
- apply bool_decide_spec in Warm;subst f.
destruct(proj1(YhzI h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb Low Fit Order All Cache)u q argv Visit Call)as(_&Cu&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Visit))as Mu.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yw2)as ->.
set(en:=set_locals ls0(dec_clock u))in*.
split;[exact(eq_trans(YbN(strlit "ev")_(YbK _ 8)_ ProofBatch0096.QbZx.warm_ev en z _(proj1 Mu)Run)E)|].
destruct(proj1(Ygm3 en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb Mu Fr E(All q u Visit) (Yi2 u en fl ev c d eq_refl Car)L Order(YcT u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Run))as(e&t&top&rv&G&D&B&W&Me&Slot&Tr&H&Q&T&K&V&Body&Exit).
pose proof(YJM u e kb bs pl rows n bo arr tx log builder msg fence first(Ru _(proj1 Links))Low Fit Order G D B(fun ptr _ _ Z=>W ptr Z))as PreE.
refine(Yfc h u z bs tx msg fence first Ru _).
refine(Yfc u e z bs tx msg fence first PreE _).
refine(Yfc e t z bs tx msg fence first _(Ya4 t z bs tx msg fence first Exit)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT e bs tx msg fence first base X(PreE _(Ru _(proj1 Links)))RX)as Tables.
apply(Yd3 t bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(Yfwg e t bs tx msg fence first d top _ _ rv Ow BsR TxR MsgR Me Tables(or_intror Slot)Tr H(or_intror Q)T K V Body)). }
destruct(YgIG h x P site args(proj1 M)(Move h(Yj h)eq_refl(conj Ev(fun _ A=>A)))Whole Lex Here)as(End&_).
exact(proj2(Move(Yj x) (set_locals ls(dec_clock x))eq_refl End)).
Qed.
End QcJs.
Module QcJt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgL Qb3 QbaH QbUG QFj QbTz QZ QU Qvx QaE QII QGU QQ Qab QaxI QKX Qax6 QFL Qau QaxU QaxH QGL Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem YhzM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret:let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items in mapped s ->R s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->evaluate(YeIk,s)=(Some(panSem.Return ret),t) ->exists en fin hp outer registry count,(YF8 s ->YF8 en) /\Yj en=Yj s/\mapped en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YG4 en tx prior log kb address lo items hp outer registry count/\ evaluate(Yru,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros R M Rs Before After Addr Key Table Run.
pose proof Rs as(reg& (count&Count&Cap& (hp&outer&registry&Eq&Grow&Id&Live&Ptr&Keys&Inner) &Targets&_&_&_&Cover) &Low).
subst address.
pose proof Live as(_&_&_&_&_&_&_&_& (Row&_) &Owned).
destruct(YeIl s t hp outer registry target ret M Row Owned Table Addr Run)as(en&fin&Frame&Exit&Loc&Body&Choice).
exists en,fin,hp,outer,registry,count;split.
{ intros Width value Read;apply Width;rewrite Loc in Read by discriminate;exact Read. }
split;[exact Frame|].
split;[change(mapped(Yj en));now rewrite Frame|].
split;[exact(YcX s en bs pl rows n bo arr tx prior log kb(Yq outer)builder msg fence first lo items Before After Frame Rs)|].
split;[unfold Ya;rewrite Loc by discriminate;exact Addr|].
split;[unfold Ya;rewrite Loc by discriminate;exact Key|].
split;[unfold Ya;rewrite Loc by discriminate;exact Table|].
split;[|exact(conj Body Exit)].
unfold YG4.
assert(J:Yty s log(w2n count)(Yw9 s tx(Yq outer)registry)).
{ intros i I;destruct(Targets i I)as(tab&key&old&A&B&C&T).
exists tab,key,old;refine(conj A(conj B(conj C _))).
destruct T as[T|[T|T]];[now left|right;now left|right;right;exact(proj2(Eq tab)T)]. }
refine(conj _(conj Grow(conj eq_refl(conj _(conj _(conj _(conj _(conj _(conj _(conj _ Choice)))))))))).
- rewrite(f_equal(@globals 64 _)Frame:globals en=globals s);exact Count.
- exact(YeJQ s en tx hp log kb outer registry Frame Live).
- change(Yty(Yj en)log(w2n count)(Yw9(Yj en)tx(Yq outer)registry));rewrite Frame;exact J.
- change(Yyx(Yj en)log(w2n count)outer registry);rewrite Frame;exact Ptr.
- change(YlN(Yj en)log(w2n count)hp outer);rewrite Frame;exact Keys.
- change(YYs(Yj en)tx log(w2n count)hp registry);rewrite Frame;exact Inner.
- intros p H;exact(Low p(proj1(Eq p)H)).
- intros p H;exact(Cover p(proj1(Eq p)H)).
Qed.
Theorem YhzN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret:mapped s ->YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (Ycj s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeIk,s)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl s msg 32.
Proof.
intros M R B L A Addr Key Table Pos Run.
destruct(YhzM s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
assert(Keep:Yl fin msg 32=Yl en msg 32).
{ refine(proj1(proj2(YgUD en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret Me Re Selected B L A Ad K T _ Update))).
destruct Pos as[Created|Pos];[left|now right].
exact(Yci s en bs tx msg fence first target(Ya4 s en bs tx msg fence first Entry)Created). }
unfold Yl in*;rewrite(f_equal memory Exit:memory t=memory fin),Keep,(f_equal memory Entry:memory en=memory s);reflexivity.
Qed.
End QcJt.
Module QcJu.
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
Import QgL QbaG Qb3 Qc8a QZ QU Qvx QaE QQ Qcy QcJt QaQ Qat Qau QaxH QaT QbC Qa0 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem YhzO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X:mapped s ->YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (Ycj s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeIk,s)=(Some(panSem.Return ret),t) ->Y7 s bs tx msg fence first X -> (forall q,List.In q items ->Yav X q) ->forall base len watch,X base len ->w2n msg+176<=w2n base ->YC base len watch ->memory t watch=memory s watch.
Proof.
intros M R B A Addr Key Table Pos Run RX Away base len watch Own High Cell.
destruct(YhzM s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
refine(YhYt en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X(Ya4 s en bs tx msg fence first Entry X RX)Away Me Re Selected Ad K T _ Update base len watch Own _ Cell).
2:{ destruct RX as(_&_&_&_&_&_&_&_&TF&FM&_);right;lia. }
intro Miss.
destruct Selected as(_&_&_&Live&_).
pose proof Live as(_&Slot&_&_&H&_&_&_& (Ro&_) &_).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YgUB en bs tx msg fence first hp outer target(Yci s en bs tx msg fence first target(Ya4 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya4 s en bs tx msg fence first Entry X RX)as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_).
set(active:=(old++fresh)++warm)in*.
assert(Width:Yau outer=20).
{ destruct(Ybq _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yq outer=Yq q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yl en tx 32=Word(Yq q))in Sq;congruence).
rewrite(Ya9 en hp top outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End QcJu.
Module QcJv.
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
Import QgL Qc8Y QIP Qb3 QFj QbTz QT QU FirstDirectRows Qan Qvx Qah QaE QQ QbM QtS Qn9 Qb9j Qac Qai QJ Qeh Qab QcJu QY QaK QaQ QN Qat Qau QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Definition YhzP {F}(s:state 64 F)msg watch:=exists bs pl rows n bo arr tx log builder fence first target kb X base len,Y7 s bs tx msg fence first X/\X base len/\w2n msg+176<=w2n base/\YC base len watch/\ Yam s bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs/\w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ Ya s(strlit "addr")target/\Ya s(strlit "key")kb/\ ((Ycj s bs tx msg fence first target/\Yb2 s bs tx) \/ (account_key_phase true s tx target/\Yfn s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))) /\ forall account after v,reached body s(Yh guestFn_get_account_optional)account ->Yj account=Yj s ->Ya account(strlit "addr")target ->evaluate(Yh guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->exists prior address lo items,(forall q,List.In q items ->Yav X q) /\ YbL after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Theorem YhzQ input ctxt s0 k lower s t msg watch ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YhzP s msg watch ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->memory t watch=memory s watch.
Proof.
intros D start Visit U P(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&target&kb&X&base&len&RT&Own&High&Cell&Tables&Sponge&B&L&Addr&Key&Route&Post)Run Time.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgHM s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
destruct(Post account after v At Entry Arg Read)as(prior&address&lo&items&Away&Ra).
pose proof(Yhb s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Read)as Cut.
assert(Both:YlP account after bs tx msg fence first(fun _ _=>True) /\ (Ycj en bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Yci s account bs tx msg fence first target(Ya4 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YlY account bs tx msg fence first target Ca(Yd1 s account bs tx Entry Ix))as(Kp&Kb).
pose proof(YhYq(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Kp Kb Arg Ta)as Pass.
split;[exact Pass|left].
apply(Yci after en bs tx msg fence first target(Ya4 after en bs tx msg fence first Frame)).
exact(Yci account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split;[|right;exact Pos].
exact(YhYp(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target(account_key_phase_frame true s account tx target Entry Phase) (YiX s account bs target Entry Block)Arg Ta). }
destruct Both as(Pass&Pos).
destruct(Pass X(Ya4 s account _ _ _ _ _ Entry X RT))as(RaX&Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
pose proof(YcX after en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Frame Ra)as Re.
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory account=memory s), <-(Keep base len watch Own I High Cell),<-(f_equal(@memory _ _)Frame:memory en=memory after).
exact(YhzO en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X Me Re B L Ad K Ox Pos Tail(Ya4 after en _ _ _ _ _ Frame X RaX)Away base len watch Own High Cell).
Qed.
End QcJv.
Module QcJw.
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
Import QaC QZ QT Q8d QU Qaa QaE Qit QQ Qac QJ Qab Qb3M QmE QkY QsM Qb0R QaK QaQ QN Qat Qau QaT Qae QbC Qa0 Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Definition packet_word {F}(s:state 64 F)bs tx msg fence first addr:=exists owns b len,Y7 s bs tx msg fence first owns/\ owns b len/\w2n msg+176<=w2n b/\YC b len addr.
  Definition journal_word {F}(s:state 64 F)bs tx log msg fence first addr:=exists owns b len,Y7 s bs tx msg fence first owns/\ owns b len/\(w2n msg+176<=w2n b \/ (w2n(YD bs)+64<=w2n b/\YU log YP b len)) /\ YC b len addr.
Lemma packet_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop addr:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->YSZ s t hp stop log ->journal_word s bs tx log msg fence first addr ->journal_word t bs tx log msg fence first addr/\memory t addr=memory s addr.
Proof.
intros R Hp Ht Al Span Before After Bs Ts Dom Byte W(owns&b&len&Rt&O&L&Cell).
pose proof(Yrm s bs tx msg fence first owns _ Rt R)as Both.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
split.
- exists(fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k),b,len;split.
+exact(YXq s t bs tx msg fence first hp stop _ log Both Hp Ht Al Span Before After(or_intror Reg)Bs Ts Dom Byte(fun a K A=>W a(or_introl K)A)).
+exact(conj(or_introl O)(conj L Cell)).
- destruct Rt as(h&_&_&_&H&_&_&_&Gap&Fm&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj2(proj2(Bounds b len O)))as End.
unfold YC in Cell;apply W;[left;lia|].
destruct L as[L|(_& [A|A])];lia.
Qed.
Lemma packet_table_update {F}(s t:state 64 F)bs tx log msg fence first spec tab ret addr:journal_word s bs tx log msg fence first addr ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->memory t addr=memory s addr.
Proof.
intros(owns&base&len&R&Own&Above&Cell)Member Field M T Body.
pose proof R as(hp&old&fresh&warm&Hp&_&Hi&_&_&_&_&_&_&_&_&Tx&_&Group&_&Bounds).
destruct(Ybq s tx tx_rows fresh spec Tx Member)as(pre&row&post&Rows&Binding).
pose proof Binding as((_&Actual) &_&_).
rewrite Field in Actual;injection Actual as Address;subst tab.
assert(Found:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
destruct(proj1 Group row Found)as(Ready&Apart).
destruct(Bounds _ _ Own)as(Lo&Size&End).
destruct Body as[(key&value&K&V&Run)|Run].
- exact(Yla s t hp row key value ret Ready Hp Hi M T K V Run base _ _ Lo Size End(proj1(YfK _ _)Apart _ _ Own)Cell).
- apply(YwH s t row hp ret Ready(proj1 M)T Run).
intros(x&k&Seg&C);pose proof(Apart _ _ x k Own Seg);unfold YC,YU in*;lia.
Qed.
Lemma packet_jset {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value addr(Map:mapped start) (Layout:Yam s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO))) (Member:List.In spec tx_rows) (Field:Yl s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Value Visit Run Item.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YEH root start s t hp log tab key value ret Ms Ptr Hi ltac:(pose proof(w2n_lt tx);lia)J Cap Tab Key Value Visit Run)as(en&last&v&stop&count&At&Eval&End&_&Te&Ke&V&Al&Span&_&Names&Domain&Byte&Frame).
assert(Stop:Yn en stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp stop addr Tables Ptr Stop Al Span Before After ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)Domain Byte Frame Item)as(Next&Keep).
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
assert(Slot:Yl en tx(record_offset spec)=Word tab).
{ rewrite<-Field;unfold Yl;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yj t)addr=memory s addr);rewrite End.
exact(eq_trans(packet_table_update en last bs tx log msg fence first spec tab v addr Next Member Slot(path_mapped _ _ _ _ Map At)Te(or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval))))))Keep).
Qed.
Lemma packet_jdel {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret addr(Map:mapped start) (Layout:Yam s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO))) (Member:List.In spec tx_rows) (Field:Yl s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Visit Run Item.
destruct(Yeau root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(en&last&v&Seen&Eval&End&Live&Table&Key&Old&_&hp&top&Ptr&Stop&Al&Span&Bs&Ts&Dom&Byte&Frame)].
- exact(f_equal(fun z=>fst z addr)Early).
- change(memory(Yj t)addr=memory s addr);rewrite End.
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp top addr Layout Ptr Stop Al Span Before After Bs Ts Dom Byte Frame Item)as(Next&Keep).
exact(eq_trans(packet_table_update en last bs tx log msg fence first spec tab v addr Next Member(eq_trans(Old _(transaction_field_fits spec Member))Field) (path_mapped _ _ _ _ Map Seen)Table(or_intror Eval))Keep).
Qed.
End QcJw.
Module QcJx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qa8 Qao Qg7.
Import QaC Qbc QbFM Qbl QZ QT QU Qi7 FirstDirectRows Qb9a QCF Qw6 Qaa QgY QQ Qkm Qko Qaq QJ Qaj QoL QsM QjN Qbi QaK QN Qat Qau QrE QyK SiteTracker QaT Qae Qgb QbC Qad.
Import QaQ Qb3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Definition YhzR {F}(s:state 64 F)(watch:word 64):=exists hp bs q,Yn s hp/\w2n hp<=w2n Yy/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ Yl s bs 72=Word(Yq q) /\table_stride q=24/\ (exists base len,88<=w2n base/\24<=len/\w2n base+len<=w2n hp/\ YC base len watch/\ YoM base len(Yq q) (array_keys(table_arrays_at q)) (array_nodes(table_arrays_at q)) (array_order(table_arrays_at q)) (Yc5(table_arrays_at q)) (table_stride q)) /\ Ybi s hp q.
Definition YhzS {F}(s:state 64 F)bs tx msg fence first addr:=exists owns base len,Y7 s bs tx msg fence first owns/\ owns bs 80/\owns base len/\YC base len addr.
Lemma YhzT {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->YhzS s bs tx msg fence first(msg+n2w 32)%w.
Proof.
intros R;pose proof R as(hp&_&_&_&_&_&_&_&_&FM&MF&FH&_).
exists(YS bs pl rows n bo arr tx log builder fence first),fence,(w2n first-w2n fence).
split;[exact R|split;[left;left;left;auto|split;[right;auto|]]].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma YhzU {F}(s t:state 64 F)bs tx msg fence first tab key value ret addr:YhzS s bs tx msg fence first addr ->Yl s tx 24=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YhzR t addr/\memory t addr=memory s addr.
Proof.
intros(owns&firstB&sizeB& (hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds) &Block&Region&AtAddr)Slot M T K V Run.
destruct(Ybq _ _ _ _ YaJ Bl ltac:(apply in_or_app;right;now left))as(xs&q&ys&Eq& (_&Field) &_&Str).
destruct(Ybq _ _ _ _(Build_record_table 24 52 56 32)Tx ltac:(right;right;now left))as(us&r&vs&Er& (_&Cell) &_).
change(Yl s tx 24=Word(Yq r))in Cell;rewrite Cell in Slot;injection Slot as<-.
change(Yl s bs 72=Word(Yq q))in Field.
assert(Iq:List.In q old)by(rewrite Eq;apply in_elt).
assert(Ir:List.In r fresh)by(rewrite Er;apply in_elt).
assert(Ne:Yq r<>Yq q).
{ intros E;rewrite Er,!map_app in ND;cbn[map]in ND.
rewrite<-!app_assoc in ND.
rewrite app_assoc in ND.
apply(List.NoDup_remove_2 _ _ _ ND).
rewrite E;apply in_or_app;left;apply in_or_app;left;apply in_map;exact Iq. }
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now right).
destruct(Items r R)as(Ready&Apart).
destruct(Items q Q)as((Low&Width&Wide&Rep) &Clear).
destruct(YpY s t hp ret M H Al Lim Run)as(Keys&stop&P&_&Grow&Cap).
pose proof(Yla s t hp r key value ret Ready H Lim M T K V Run)as Keep.
destruct(Bounds _ _ Region)as(LoB&SzB&EndB).
split.
2:{ exact(Keep firstB sizeB addr LoB SzB EndB(proj1(YfK _ _)Apart _ _ Region)AtAddr). }
exists stop,bs,q;split;[exact P|split;[exact Cap|]].
split;[rewrite(Keys _(or_introl eq_refl:List.In(strlit "bs")YxW));exact Bs|].
split.
- destruct(Bounds _ _ Block)as(A&B&C).
unfold Yl in*;rewrite(Keep bs 80 _ A B C(proj1(YfK _ _)Apart bs 80 Block));[exact Field|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Str|split].
{ exists firstB,sizeB;split;[exact LoB|split;[exact SzB|split;[lia|exact(conj AtAddr(proj1(YfK _ _)Clear _ _ Region))]]]. }
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yma s t hp stop _ _ _ 3 _ Rep Grow Width Str D B _).
intros base len cell Seg C.
destruct(YcI s hp _ _ _ _ Rep Low Wide base len Seg)as(L&Len&Top).
exact(Keep base len cell L Len Top(proj1(YfK _ _)(Pairs r q R Q Ne)base len Seg)C).
Qed.
Local Example receipt_mark_shapes:sget(Qko.params(strlit "htab_set"))(strlit "key")=Some One/\ sget(Qko.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YhzV {F} {watch:word 64}(s t:state 64 F):YhzR s watch ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YhzR t watch.
Proof.
intros(hp&bs&q&H&L&B&G&Str&Region&Low&Width&Wide&Rep)Mem Gl D End.
exists hp,bs,q;unfold Yn,Yl in*;rewrite Mem,Gl.
split;[exact H|split;[exact L|split;[exact B|split;[exact G|split;[exact Str|split;[exact Region|]]]]]].
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Yma s t hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str D End _).
intros;now rewrite Mem.
Qed.
Lemma YhzW {F}(x z:state 64 F)bs tx msg fence first addr:mapped x ->YhzS x bs tx msg fence first addr ->evaluate(Yf3W,x)=(None,z) ->YhzR z addr/\memory z addr=memory x addr.
Proof.
intros M R Run.
pose proof R as(owns&base&len&RT&Block&Region&Cell).
pose proof RT as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(call_none _ _ x z Run)as(b&ls&rt&v&y&En&Body& ->).
destruct(YeVm x _(strlit "ts")tx 24 _ b ls rt(proj1 M)(or_introl eq_refl)Ts En)as(tab&T&Slot).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qw6.YeWu)as ->.
pose proof(QyK.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 receipt_mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 receipt_mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
set(en:=set_locals ls(dec_clock x)).
assert(Re:YhzS en bs tx msg fence first addr).
{ exists owns,base,len;exact(conj(Ya4 x en bs tx msg fence first eq_refl owns RT) (conj Block(conj Region Cell))). }
destruct(YhzU en y bs tx msg fence first tab key value v addr Re Slot M T K V Body)as(State&Keep).
split;[exact(YhzV y(set_locals(locals x)y)State eq_refl eq_refl eq_refl eq_refl)|exact Keep].
Qed.
Lemma YhzX {F} {watch:word 64}(x z:state 64 F)v:mapped x ->YhzR x watch ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return v),z) ->memory z watch=memory x watch.
Proof.
intros M(hp&bs&q&H&L&Bs&Cell&Str& (base&len&Lo&Sz&Top&Own&Clear) &Ready)Run.
cbn[Yh guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Mark&End).
rewrite(proj1(YeWv _ _ _ _ End)).
destruct(call_none _ _ x mid Mark)as(b&ls&rt&rv&y&En&Body& ->).
destruct(YeVm x _(strlit "bs")bs 72 _ b ls rt(proj1 M)(or_introl eq_refl)Bs En)as(tab&T&Slot).
rewrite Cell in Slot;injection Slot as<-.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qw6.YeWu)as ->.
pose proof(QyK.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 receipt_mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 receipt_mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
destruct Ready as(Low&Width&Wide&Rep).
assert(R:Ybi(set_locals ls(dec_clock x))hp q).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Yma x(set_locals ls(dec_clock x))hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str eq_refl eq_refl _).
intros;reflexivity. }
exact(Yla(set_locals ls(dec_clock x))y hp q key value rv R H L M T K V Body base len _ Lo Sz Top Clear Own).
Qed.
Lemma YhzY {F} {watch:word 64}(x y:state 64 F)p:code x=Yi ->YhzR x watch ->Ymw(arithmetic_reader 8)p=true ->evaluate(p,x)=(None,y) ->code y=Yi/\YhzR y watch.
Proof.
intros C Ready Check Run.
pose proof(Ygp _(Yb3 8)p Check x y None C Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
exact(YhzV x y Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.
Lemma YhzZ {F} {watch:word 64}(x y:state 64 F)dst args:code x=Yi ->YhzR x watch ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "stor_lookup")args,x)=(None,y) ->code y=Yi/\YhzR y watch.
Proof.
intros C Ready Run.
destruct(Yqm _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&A&L&E& ->).
rewrite C in L.
pose proof(Yb3 8(strlit "stor_lookup")ltac:(vm_compute;reflexivity)vs pc ls sh L(set_locals ls(dec_clock x))u _ C E)as Eq.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
exact(YhzV x(set_var dst v(set_locals(locals x)u))Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.
Lemma Yhza {F}(u y:state 64 F)addr p args:code u=Yi ->YhzR u addr ->lreach YCF u p y ->YN p(strlit "record_pre_state_read")args ->YhzR y addr.
Proof.
intros Cu U L Here;cbn[YCF YfV Yh guestFn_get_storage body]in L.
apply Ygc in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Body2&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
destruct(FirstDirectRows.reader_entry u z2(strlit "stor_lookup")_ _ _ _ _ Cu ltac:(vm_compute;reflexivity)En2 Body2)as(Me&Gl&D&B&C).
set(x2:=set_var(strlit "v")v2(set_locals(locals u)z2))in L.
pose proof(YhzV u x2 U Me Gl D B)as U2.
change(code x2=Yi)in C.
do 3(apply YeE in L;destruct L as[[E0 _]|[L|(next&Run&L)]]; [rewrite E0 in Here;contradiction|exfalso;eapply YkV;[|exact L|exact Here];vm_compute;reflexivity|match type of Run with evaluate(panLang.Call _ _ _,_)=_=>destruct(YhzZ _ _ _ _ C U2 Run)as(C' &U') |evaluate(?prog,_)=_=>destruct(YhzY _ _ prog C U2 ltac:(vm_compute;reflexivity)Run)as(C' &U')end;clear C U2 Run;rename C' into C,U' into U2;clear x2;rename next into x2]).
destruct(YeVo _ _ _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity))as(-> &_).
exact U2.
Qed.
End QcJx.
Module QcJy.
Import QaC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qv8 SiteTracker Qaq QdK QfP Qay Qby Qa9 Qko QJ QT QQ QaK QaT QN.
Import Qbh8 Qb3 QcJw Qat Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qw6.
Import ListNotations.
Import QbFK Qac Qec QgY FirstDirectRows Qao Qas.
Import Qaj QbCC Qdu Qbc.
Import QcJx QbFM QZ QEr Qab Qaa.
Definition Yhzb {F}(s:state 64 F)(watch:word 64):=forall site x args b ls rt z v,lreach YfV s site x ->YN site(strlit "ws_get_storage")args ->QJ.entry_call x(strlit "ws_get_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z watch=memory x watch.
Definition Yhzc {F}(s:state 64 F)(msg:word 64):=Yhzb s(msg+n2w 32)%w.
Lemma storage_suffix_word {F}(s mid last:state 64 F)watch ret:mapped s ->YhzR mid watch ->Yhzb s watch ->lreach YfV s YCF mid ->evaluate(YCF,mid)=(Some(panSem.Return ret),last) ->memory last watch=memory mid watch.
Proof.
intros M State World Reach Run.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Reach))as Mm.
set(P:=fun x:state 64 F=>memory x watch=memory mid watch).
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y D _ _ H;unfold P;rewrite(f_equal fst D:memory y=memory x);exact H. }
refine(YfHn YCF mid P Same YfYl _ Mm storage_read_checked _ last eq_refl Run Logic.I).
intros site f args Allowed Here x b ls rt r z At H En Body Flow.
assert(Full:lreach YfV s site x).
{ clear -Reach At;induction At;[exact Reach|eapply lrs;eassumption]. }
pose proof(Ydb _ _ _ _(proj1 M)Full)as C.
unfold YfYl in Allowed.
assert(Cases:arithmetic_reader 8 f=true \/YfYk f).
{ apply orb_true_iff in Allowed as[A|A];[apply orb_true_iff in A as[A|A];[now left|right;left]|right;right];now apply bool_decide_spec in A. }
unfold P in H|-*;rewrite<-H.
destruct Cases as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- assert(Quiet:YeZ f=true)by(destruct Writer as[->| ->];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Writer as[->| ->];[|exact(World site x args b ls rt z v Full Here En Body)].
pose proof(Yhza mid x watch site args(proj1 Mm)State At Here)as Q.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Full))as Mx.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Fn)as ->.
exact(YhzX(set_locals ls(dec_clock x))z v Mx(YhzV x(set_locals ls(dec_clock x))Q eq_refl eq_refl eq_refl eq_refl)Body).
Qed.
Theorem storage_read_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first watch ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n(YD bs)+52<=w2n watch -> (forall x,Yam x bs pl rows n bo arr tx log builder msg fence first ->globals x=globals s ->memaddrs x=memaddrs s ->be x=be s ->YdV s x(w2n(YD bs))52 ->YhzS x bs tx msg fence first watch) ->Yhzb s watch ->evaluate(YfV,s)=(Some(panSem.Return ret),t) ->memory t watch=memory s watch.
Proof.
intros M R Sk Order Above Arm World Run.
pose proof R as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt hp);lia).
cbn[YfV Yh guestFn_get_storage body]in Run.
destruct(Yxv _ s s t _ _ _ _ _ ret(lr0 _ _)Run)as(b&ls&rt&v&z&last&En&Body&L&Post& ->).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En YCh)as ->.
pose proof(Yhb s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(YHD(set_locals ls(dec_clock s))z bs pl rows n bo arr tx log builder msg fence first v(proj1 M)Sk Order Rc Body)as Rz.
destruct(YjT(set_locals ls(dec_clock s))z _ v(proj1 M)Sk Fit Body)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in*.
pose proof(Yhb z x _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl)as Rx.
assert(Mx:mapped x)by exact(YI _ _ _ _ Body M).
destruct(seq_call_ret _ _ _ _ _ _ Post)as(mid&Mark&End).
destruct(YhzW x mid bs tx msg fence first watch Mx(Arm x Rx G D B Words)Mark)as(State&Keep).
refine(eq_trans(storage_suffix_word s mid last watch ret M State World(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))End)(eq_trans Keep _)).
exact(Words watch(or_intror Above)).
Qed.
Theorem Yhzd {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->Yhzc s msg ->evaluate(YfV,s)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl s msg 32.
Proof.
intros M R Sk Order World Run.
pose proof R as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
refine(storage_read_word s t bs pl rows n bo arr tx log builder msg fence first(msg+n2w 32)%w ret M R Sk Order _ _ World Run).
- rewrite Yo by(pose proof(w2n_lt hp);lia);destruct Order;lia.
- intros x Rx _ _ _ _;exact(YhzT x _ _ _ _ _ _ _ _ _ _ _ _ Rx).
Qed.
Theorem Yhze {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first watch ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->216<=w2n bs ->packet_word s bs tx msg fence first watch ->Yhzb s watch ->evaluate(YfV,s)=(Some(panSem.Return ret),t) ->memory t watch=memory s watch.
Proof.
intros M R Sk Order Floor(owns&base&len&RT&Own&High&Cell)World Run.
refine(storage_read_word s t bs pl rows n bo arr tx log builder msg fence first watch ret M R Sk Order _ _ World Run).
- destruct R as(hp&_&_&_&_&_&_&_&TF&FM&_).
destruct Order;unfold YC in Cell;lia.
- intros x Rx G D B W.
pose proof(YJM s x(n2w 88)bs pl rows n bo arr tx log builder msg fence first R(N.le_refl 88)Floor Order G D B(fun p _ _ H=>W p H)owns RT)as RTx.
set(base_regions:=YS bs pl rows n bo arr tx log builder fence first).
exists(fun p n=>base_regions p n \/owns p n),base,len.
split;[exact(YiT x bs tx msg fence first base_regions owns Rx RTx)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
Qed.
End QcJy.
Module QcJz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaeX QasF QT Qag QayK QcJg Qaw Qan QaF Qah QaP QyI QQ QcY Qac Qai Q6U Qaf Qgv QJ QbX QsM QY Qks QN Qat Qau QG Qas9 QasE QasH QbIB Qas8 QasD Qdo Qnk Qae Qad Qct Qjb Qeg.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Abbreviation body:=Ycu.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Example suffix_keeps_nibble:keeps_key YaG Ytq body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhzf input ctxt s0 k sys s entry t rv nib cap a lower regions:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yn s cap ->w2n cap<=w2n Yy ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n YG<=w2n a ->w2n nib+64<=w2n a -> (exists b n,regions b n/\YC b n a/\88<=w2n b/\24<=n/\w2n b+n<=w2n cap) ->YFU s regions ->reached body s Yy2 entry ->evaluate(Yy2,entry)=(Some(panSem.Return rv),t) ->lower<=clock(snd(evaluate(body,s))) ->memory t a=memory entry a.
Proof.
intros D start Sys At U P H Hi Nib Floor Low(b&n&Region&Cell&BL&Size&Top)Sites Enter Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base;pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(YJ _ _(proj1 M)_ _ Root)as C;pose proof Cell as[Lo End].
refine(YdJ4 body s(Yja a(memory entry a))Ye5A 14 Yy2 C _ ltac:(vm_compute;reflexivity)entry t rv Enter Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory entry a);change(memory en a=memory entry a)in Earlier;rewrite<-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(Yxf _ _ _ _ Here)as Time.
unfold Ye5A in Q;apply existsb_exists in Q;destruct Q as(fn&In&Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ye59 s en C Here)as(cache&tab&key&value&Origin&Read&T&K&V).
destruct(Sites cache en tab Origin Read Here T)as(hp&row&Ptr& <- &Ready&Sep).
destruct(YpQ Ybjp body s en setter(w2n cap)setter_floor_checked C storage_suffix_tracks_floor(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(h&Bound&Grow&Limit).
rewrite Ptr in Bound;injection Bound as<-.
exact(Yla en z hp row key value val Ready Ptr Limit(path_mapped _ _ _ _ M All)T K V Done b n a BL Size ltac:(lia) (proj1(YfK _ _)Sep b n Region)Cell).
- lookup_merge_table_body Look(Yh guestFn_decode_account_from_leaf).
exact(Ye4s start s en z cap a lower val M Base Root U P(YYt _ _ _ k D)H Hi ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)YaG=Some(ValWord nib)).
{ rewrite(proj2(Yai _ _(proj1 nibble_key_checked)body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(Ye4r en z nib a val(YJ _ _ C _ _ Here)K Low Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(Ye51 start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_decode_witness_to_mpt).
exact(Ye4p start s en z cap a lower val M Base Root U P H Hi ltac:(lia)ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(Ye4q start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
Theorem Yhzg input ctxt s0 k sys s hp ws item lower X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yn s hp ->w2n hp<=w2n Yy ->Ya6 start ws ->Yb0 s hp ws item ->Yav X item ->lower<=clock(snd(evaluate(Ycu,s))) ->YFU s X.
Proof.
intros D start Sys At U Pair H Limit Work Ready Apart Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YeMQ start s X lower M(Yac _ _ _ D)U Pair Root Cut(path_mapped _ _ _ _ M Root)_).
intros cache Path.
destruct(Yhyg input ctxt s0 k sys s cache hp lower ws item D Sys At U Pair Work H Limit Ready Cut Path)as(h&P&C).
exists ws,(Yq item);split;[pose proof(proj1 Work);change(w2n YG)with 2701132496 in*;unfold sourceBase;lia|].
exists h,item;auto.
Qed.
End QcJz.
Module QcK0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbNB QbFM QOX Qcf QCF Qan QaF Qaa QgY Qai Q6U Qaf Qaq QJ QaV QbX QcJy QcJz QY QN Qat Qau SiteTracker QG QbIB Qae Qad Qct.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import list.
Import ListNotations.
Local Opaque evaluate.
Local Example world_unique:List.filter world_mark(subs YfV)=[Ycu].
Proof. vm_compute;reflexivity. Qed.
Definition Yhzh(msg b:word 64)(n:N):=b=msg/\n=176.
Definition Yhzi {F}(start s:state 64 F)(msg:word 64):=exists ws item hp,Ya6 start ws/\ Yn s hp/\w2n hp<=w2n Yy/\Yb0 s hp ws item/\ w2n ws<=w2n msg/\w2n msg+176<=w2n hp/\Yav(Yhzh msg)item.
Import QbFK QbIe.
Definition Yhzj(base:word 64)(len:N)(b:word 64)(n:N):=b=base/\n=len.
Definition watched_cache {F}(start s:state 64 F)base len watch:=YC base len watch/\24<=len/\ exists ws item hp,Ya6 start ws/\ Yn s hp/\w2n hp<=w2n Yy/\Yb0 s hp ws item/\ w2n ws<=w2n base/\w2n base+len<=w2n hp/\Yav(Yhzj base len)item.
Lemma Yhzk {F}(start x:state 64 F)msg:Yhzi start x msg ->watched_cache start x msg 176(msg+n2w 32)%w.
Proof.
intros R;split;[|split;[lia|exact R]].
destruct R as(ws&item&hp&_&_&_&_&_&Top&_).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ycu x ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->watched_cache start x base len watch ->QJ.entry_call x(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")]b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache En Run.
pose proof(YJ QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Sys Here))as C.
assert(Fn:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yy2,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached Ycu x Yy2(set_locals ls(dec_clock x))).
{
eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact En]. }
destruct Cache as(Cell&Size&ws&item&hp&Work&H&Hi&Ready&Lo&Top&Apart).
pose proof Work as(Floor&_&_&nib&K&Nk).
pose proof(Y7N input ctxt s0 k sys _ _ D Sys Here)as Key.
assert(Time:lower<=clock(snd(evaluate(Ycu,x))))by exact(N.le_trans _ _ _ Cut(YaP _ _ _ _ Here)).
pose proof(w2n_lt hp)as Bound.
pose proof Cell as[A B].
refine(Yhzf input ctxt s0 k sys x(set_locals ls(dec_clock x))z v nib hp watch lower(Yhzj base len)D Sys Here U P H Hi(eq_trans Key K)ltac:(lia)ltac:(lia)_ _ Enter Run Time).
- exists base,len;change(w2n YG)with 2701132496 in Floor.
split;[split;reflexivity|];split;[exact Cell|];split;[lia|exact(conj Size Top)].
- exact(Yhzg input ctxt s0 k sys x hp ws item lower _ D Sys Here U P H Hi Work Ready Apart Time).
Qed.
Theorem dispatch_cache_suffix input ctxt s0 k lower sys x base len watch t val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ycu x ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->watched_cache start x base len watch ->evaluate(Ycu,x)=(Some(panSem.Return val),t) ->memory t watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache Run.
change(evaluate(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage") [Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))),x)=(Some(panSem.Return val),t))in Run.
destruct(Yxv _ x x t _ _ _ _ _ val(lr0 _ _)Run)as(b&ls&rt&v&z&last&En&Body&_&End& ->).
change(memory last watch=memory x watch).
rewrite(proj2(ret_var _ _ _ _ End)).
exact(dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v D Sys Here U P Cut Cache En Body).
Qed.
Theorem dispatch_world_word input ctxt s0 k lower sys s base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys YfV s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) -> (forall x,lreach YfV s Ycu x ->watched_cache start x base len watch) ->Yhzb s watch.
Proof.
intros D start Sys At U P Cut Cache p x args b ls rt z v L Call En Run.
assert(Site:p=Ycu).
{ assert(In:List.In p(List.filter world_mark(subs YfV))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ L)|].
unfold world_mark;destruct p;cbn[YN YZU]in Call|-*;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity. }
rewrite world_unique in In;destruct In as[<-|[]];reflexivity. }
subst p.
pose proof(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ L))as Here.
destruct Call as(_&Eq);subst args.
exact(dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v D Sys Here U P Cut(Cache x L)En Run).
Qed.
Theorem Yhzl input ctxt s0 k lower sys s msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys YfV s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) -> (forall x,lreach YfV s Ycu x ->Yhzi start x msg) ->Yhzc s msg.
Proof.
intros D start Sys At U P Cut Cache.
exact(dispatch_world_word input ctxt s0 k lower sys s msg 176(msg+n2w 32)%w D Sys At U P Cut(fun x L=>Yhzk _ _ _(Cache x L))).
Qed.
End QcK0.
Module QcK1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qpa QT Qav Qc7 Qfe Qfj Q6U Qaq QJ QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import list.
Import QbTq QbFM Qjo Q0s QcJy QcK0 QaF Qai QG QbX Qau Qa9 Qby Qay QZ QQ Qah Qac QY SiteTracker.
Import ListNotations.
Theorem Yhzm {F}(s en:state 64 F)hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->reached YfV s Ycu en ->exists top,Yn en top/\w2n hp<=w2n top<=w2n Yy.
Proof.
intros C H Lim At.
assert(Check:excludes_site YmI YmR YfV=true)by(vm_compute;reflexivity).
refine(YnQ YfV s(w2n hp)C _ YgH6 YgH7 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))_ _ At eq_refl).
intros p u args R Here.
pose proof(YaU _ _(proj1 permanent_sponge_checks)_ _ _ _ C Check R)as Absent.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.
Import Qat QaQ Qaa.
Import lemmas.
Theorem current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya6 start ws ->w2n ws<=w2n base ->Yav(Yhzj base len)item ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->YC base len watch ->24<=len ->(forall hp,Yn c hp ->w2n base+len<=w2n hp) ->Yhzb c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Cell SizeB Fit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&Key&_&hp&o&f&w&R&_).
refine(dispatch_world_word input ctxt s0 k lower sys c base len watch D Sys At U P Cut _).
intros y Inside.
destruct(YfYz c y ws item bs pl rows n bo arr tx log builder msg fence first Ycu[Var Local(strlit "addr");Var Local(strlit "key")]M Key(YfZ1 c ws item kb bs pl rows n bo arr tx log builder msg fence first Cache)Sk Order Inside(conj eq_refl eq_refl))as(last&Heap&_&Limit&_&Ready).
destruct R as(H&_&Lim&_&_&_&Size&First&_).
destruct(Yhzm c y hp(proj1 M)H Lim(Yaa _ _ _ _ Inside))as(top&Ptr&Grow&Max).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
specialize(Fit hp H).
split;[exact Cell|split;[exact SizeB|]].
exists ws,item,top;refine(conj Work(conj Ptr(conj Max(conj Ready(conj Low(conj _ Sep))))));lia.
Qed.
Theorem Yhzn input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya6 start ws ->w2n ws<=w2n msg ->Yav(Yhzh msg)item ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->Yl t msg 32=Yl c msg 32.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&Key&_&hp&o&f&w&R&_).
refine(Yhzd c t bs pl rows n bo arr tx log builder msg fence first v M(ex_intro _ hp(ex_intro _ o(ex_intro _ f(ex_intro _ w R))))Sk Order _ Run).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb msg 176(msg+n2w 32)%w D Sys At U P Cut Work Low Sep Cache Sk Order _ ltac:(lia)_).
- destruct R as(_&_&_&_&_&_&Size&First&_).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros h H;destruct R as(Ptr&_&_&_&_&_&Size&First&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;lia.
Qed.
Theorem Yhzo input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya6 start ws ->w2n ws<=w2n base ->Yav(Yhzj base len)item ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->216<=w2n bs ->Y7 c bs tx msg fence first X ->X base len ->w2n msg+176<=w2n base ->YC base len watch ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&_&_&hp&o&f&w&R&_).
refine(Yhze c t bs pl rows n bo arr tx log builder msg fence first watch v M(ex_intro _ hp(ex_intro _ o(ex_intro _ f(ex_intro _ w R))))Sk Order Floor _ _ Run).
- exists X,base,len;exact(conj RT(conj Own(conj High Cell))).
- destruct RT as(top&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Own)as(_&Size&End).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb base len watch D Sys At U P Cut Work Low Sep Cache Sk Order Cell Size _).
intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact End.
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
Import QaC QEg Qjo QbTD Qbl QZ QT QU QaF Qaa Qah QQ Qac Qai QJ QbX QcJx QcK0 QY QaK QN Qat Qau QG Qae QbC QbhI QbhJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import SourceSemantics.
Import Qb3 Qcv.
Lemma Yhzp {F}(s:state 64 F)bs tx msg fence first watch:YhzS s bs tx msg fence first watch ->YhzR s watch.
Proof.
intros(X&base&len&RT&_&Own&Cell).
destruct RT as(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds).
destruct(Ybq _ _ _ _ YaJ Bl ltac:(apply in_or_app;right;now left))as(xs&q&ys&Eq& (_&Field) &_&Str).
assert(Q:List.In q((old++fresh)++warm)).
{ apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt. }
destruct(Items q Q)as(Ready&Clear).
exists hp,bs,q;refine(conj H(conj Lim(conj Bs(conj Field(conj Str(conj _ Ready)))))).
destruct(Bounds _ _ Own)as(A&B&C).
exists base,len;exact(conj A(conj B(conj C(conj Cell(proj1(YfK _ _)Clear _ _ Own))))).
Qed.
Theorem original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_get_storage_original)c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya6 start ws ->w2n ws<=w2n base ->Yav(Yhzj base len)item ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->YhzS c bs tx msg fence first watch ->YC base len watch ->24<=len ->(forall hp,Yn c hp ->w2n base+len<=w2n hp) ->Yhe c bs addr ->Ya c(strlit "addr")addr ->evaluate(Yh guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Own Cell Width Fit Key Addr Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(Y2b _ c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- now rewrite(f_equal(@memory 64 _)Frame:memory t=memory c).
- pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as Cm.
pose proof(Y4z mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value Cm(Yio c mark bs addr Entry Key)Mk K Write)as Ck.
destruct Cm as(_&_&_&hm&o&f&w&R&_).
assert(OwnM:YhzS mark bs tx msg fence first watch).
{ destruct Own as(X&b&n0&RT&Block&Region&Part).
exists X,b,n0;exact(conj(Ya4 c mark _ _ _ _ _ Entry X RT)(conj Block(conj Region Part))). }
pose proof(YhzX mark marked value Mk(Yhzp mark bs tx msg fence first watch OwnM)Write)as Keep.
pose proof R as(Ptr&_&Max&_).
assert(Hc:Yn c hm).
{ unfold Yn in Ptr;rewrite(f_equal(@globals 64 _)Entry:globals mark=globals c)in Ptr;exact Ptr. }
specialize(Fit hm Hc).
destruct(Yh2(Yh guestFn_record_pre_state_read)mark marked(w2n hm)value(proj1 Mk)eq_refl eq_refl eq_refl(ex_intro _ hm(conj Ptr(conj(N.le_refl _)Max)))Write)as(mid&Hp&Span).
destruct(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as((hp&H&_&Lim&_&WC) &_&_&top&_&_&_& (H1&_&_&_&_&_&Size&End&_) &_).
unfold Yn in H,H1;rewrite H in H1;injection H1 as<-.
assert(EqTop:hp=mid).
{ unfold Yn in H;rewrite(f_equal(@globals 64 _)Next:globals before=globals marked)in H.
rewrite H in Hp;now injection Hp. }
assert(Cb:watched_cache start before base len watch).
{ subst mid;split;[exact Cell|split;[exact Width|]]. exists ws,item,hp;refine(conj Work(conj H(conj Lim(conj WC(conj Low(conj _ Sep))))));lia. }
pose proof(dispatch_cache_suffix input ctxt s0 k lower sys before base len watch done_ v D Sys(reached_trans _ _ _ _ _ _ At AtWitness)U P Cut Cb Read)as Last.
rewrite(f_equal memory Exit:memory t=memory done_),Last, (f_equal memory Next:memory before=memory marked),Keep,(f_equal memory Entry:memory mark=memory c);reflexivity.
Qed.
Theorem Yhzq input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_get_storage_original)c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya6 start ws ->w2n ws<=w2n msg ->Yav(Yhzh msg)item ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr ->Ya c(strlit "addr")addr ->evaluate(Yh guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->Yl t msg 32=Yl c msg 32.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Key Addr Run.
pose proof Cache as(Live&Kg&Kg2&hp&o&f&w&R&Ap).
assert(Rt:Yam c bs pl rows n bo arr tx log builder msg fence first).
{ exists hp,o,f,w;exact R. }
refine(original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb msg 176(msg+n2w 32)%w D Sys At U P Cut Work Low Sep Cache(YhzT c _ _ _ _ _ _ _ _ _ _ _ _ Rt)_ ltac:(lia)_ Key Addr Run).
- destruct R as(_&_&_&_&_&_&Size&First&_).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros h H;destruct R as(Ptr&_&_&_&_&_&Size&First&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;lia.
Qed.
Import QaQ.
Theorem original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb X base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_get_storage_original)c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya6 start ws ->w2n ws<=w2n base ->Yav(Yhzj base len)item ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Y7 c bs tx msg fence first X ->X base len ->YC base len watch ->Yhe c bs addr ->Ya c(strlit "addr")addr ->evaluate(Yh guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache RT Own Cell Key Addr Run.
pose proof Cache as(_&_&_&hp&o&f&w&R&_).
pose proof RT as(top&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Own)as(_&Size&End).
refine(original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb base len watch D Sys At U P Cut Work Low Sep Cache _ Cell Size _ Key Addr Run).
- set(Y:=YS bs pl rows n bo arr tx log builder fence first).
assert(B:Y7 c bs tx msg fence first Y)by(exists hp,o,f,w;exact R).
exists(fun p n=>Y p n \/X p n),base,len.
split;[exact(YiT c bs tx msg fence first Y X B RT)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact End.
Qed.
End QcK2.
Module QcK3.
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
Import Qbc QBj QfX QT Q5e Qaa Qao QaN QaI Qb9 Qbn QpN QbO1 Qkg Qte QAe QQ Qac Qaq Qaj QfM QN SiteTracker.
Import Qkj QYe QVd Q3F Qak QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yhzr f:=bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
Definition refund96(p:prog 64):bool:=match p with panLang.Store a e=>Ywn[96]a e|_=>false end.
Lemma store_checked:Yjp refund96(YGE Yhzr)(Yh guestFn_op_sstore)=true.
Proof. vm_compute;reflexivity. Qed.
Import QRh Qfs.
Definition Yhzs(ev addr:word 64):=addr=(ev+n2w 112)%w \/w2n addr+8<=scratchStart.
Lemma Yhzt ev addr:YH ev ->Yhzs ev addr ->forall i,i<=192 ->i<>112 ->addr<>(ev+n2w i)%w.
Proof.
intros(Floor&Top&_)W i B Ne Eq;change scratchEnd with 2965299200 in Top.
assert(E:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct W as[->|Low].
- apply(f_equal(@w2n 64))in Eq;rewrite !E in Eq by lia;lia.
- rewrite Eq,E in Low by lia;lia.
Qed.
Lemma Yhzu {F}(x z o:state 64 F)ev rec a e r addr:Yhzs ev addr ->Ywn[96]a e=true ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaZ r ->qbb o ev rec z/\memory z addr=memory x addr.
Proof.
intros Watch Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
split.
2:{ apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run))).
apply(Yhzt ev addr Fe Watch);cbn in In;intuition lia. }
clear addr Watch.
apply(Yfxh x z o ev rec Fe Gap(proj2(Ybm _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]]; [rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.
Definition Yhzv {F}(o:state 64 F)ev rec addr(x:state 64 F):=qbb o ev rec x/\memory x addr=memory o addr.
Lemma Yhzw {F}(s t o:state 64 F)ev rec stmt r writers addr:Yhzs ev addr ->Yjp refund96(YGE writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,writers f=true ->YN site f args ->YhW stmt s(Yhzv o ev rec addr)site f args) ->Yhzv o ev rec addr s ->evaluate(stmt,s)=(r,t) ->YaZ r ->Yhzv o ev rec addr t.
Proof.
intros Watch Check M Fr Gap W Qs Run Flow.
set(Q:=Yhzv o ev rec addr).
assert(Data:forall x y,Yx y=Yx x ->Q x ->Q y)by(intros x y Eq(B&Ptr);split;[exact(Yqf o x y ev rec Eq B)|rewrite(f_equal(@fst _ _)Eq:memory y=memory x);exact Ptr]).
assert(Away:forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w).
{ intros i I;apply(Yhzt ev addr Fr Watch);cbn in I;intuition lia. }
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _;exact(Data x y E)).
assert(Calls:forall site f args,YF1(YGE writers)f=true ->YN site f args ->YhW stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply Yug;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YGE in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply Yug;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
split;[exact(YXD stmt s o ev rec site f args M Fr Gap Se Here x b ls rt r0 z At Ix En Body Fl)|].
assert(Keep:YmS ev rec addr/\cellP x ev rec addr(memory x addr)).
{ destruct Watch as[->|Low].
- destruct(Y9d x ev rec Fr Gap(proj1(proj1 Ix)))as(A&_&Bx);exact(conj A Bx).
- destruct(YWE x ev rec addr Fr Gap(proj1(proj1 Ix))Low)as(A&_&Bx);exact(conj A Bx). }
destruct Keep as(Clear&Sx).
exact(eq_trans(proj2(proj2(YDD _ s ev rec _ _ M Fr Gap Clear site f args Se Here x b ls rt r0 z At Sx En Body Fl)))Ptr).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Yug;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply Yug;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
split;[exact(Yfxj stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QVd.charge_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
rewrite<-Ptr;exact(YHG(set_locals ls(dec_clock x))z ev _ YbOU r0(proj1 Mx)Ev(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body _ Away).
- apply bool_decide_spec in Cr;subst f;apply Yug;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
split;[exact(YfxV stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QVd.YfXq Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
rewrite<-Ptr;exact(YHG(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx)Ev(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body _ Away).
- exact(W site f args Wg Here). }
refine(YetV stmt s Q Data(fun p=>refund96 p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Data x z(YdD _(Yb3 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold refund96 in Sp;destruct q;try discriminate Sp.
destruct(Yhzu x z o ev rec _ _ r0 addr Watch Sp Fr Gap(proj1 Ix)Body Fl)as(Qz&Ptr).
exact(conj Qz(eq_trans Ptr(proj2 Ix))).
Qed.
Definition Yhzx {F}(o:state 64 F)ev rec(x:state 64 F):=qbb o ev rec x/\Yl x ev 112=Yl o ev 112.
End QcK3.
Module QcK4.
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
Import Q4B QbVP QbIP Qh1 Qsa QT QU QbS1 Ql9 Qe0 QbW Qw6 QaF Qao QEK QbE QbO2 QgY QaU QrD Qkg Qte QQ QbM QfP Qbd QdK Qaq QJ Qab QgH QN QKi SiteTracker Qay Qby QcK3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Lemma sstore_route:exists n,Yge(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Lemma sstore_fn:FLOOKUP Yi(strlit "op_sstore")=Some([], (Yh guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yhzy {F}(s t:state 64 F)ev rec:eval s Yaq=Some(ValWord(n2w 85)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev -> (forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->mapped h ->qbb s ev rec h ->forall u r,evaluate(Yh guestFn_op_sstore,h)=(r,u) ->QaU.Yah r ->qbb s ev rec u) ->evaluate(Yz,s)=(None,t) ->qbb s ev rec t.
Proof.
intros Fetch M Fe Gap Sx Bf WW Call.
pose proof(YiG _ s s t(n2w 85)(proj1 M)(reached_root Yz s)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 85))(strlit "op")(n2w 85)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
unshelve epose proof(Yg9h s t ev rec(n2w 85)(fun _=>False)Fetch M Fe Gap _ Call)as Result.
2:{ destruct Result as[Ok|(_&Bad&_)];[exact Ok|contradiction]. }
intros z r Run Fl;left.
assert(Done:forall h t' o,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->evaluate(Yh guestFn_op_sstore,h)=(o,t') ->Yj z=Yj t' ->QaU.Yah o ->YdO s z ev rec/\Yjo z ev rec).
{ intros h t' o At En Exec End Flow.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite En;exact M).
pose proof(YhJ s s h ev rec En(conj(conj Sx(fun _ _=>eq_refl))Bf))as Init.
destruct(YhJ s t' z ev rec End(WW h At En Mh Init t' o Exec Flow))as(B&P).
exact(conj B(conj(proj1(proj1 B))P)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YAR _ s(YaY s(n2w 85))z 85 _ _ rv sstore_route sstore_fn(proj1 M)Hop DL Run)as(h&t' &value&At&En&Exec&End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YAQ _ s(YaY s(n2w 85))z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop DL Run)as(h&t' &At&En&Exec&End).
exact(Done h t' _ At En Exec End eq_refl).
Qed.
Definition Yhzz {F}(s h:state 64 F)ev rec lower:=forall site f args x body ls rt v z,List.In f YgJU ->lreach opcode h site x ->YN site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z -> (forall k,List.In k QEK.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) /\ (forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr).
Import Qaa.
Definition Yi00 {F}(s h:state 64 F)ev rec lower(watch:word 64):=forall site f args x body ls rt v z,List.In f YgJU ->lreach opcode h site x ->YN site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->memory z watch=memory x watch.
Theorem Yi01 {F}(s h t:state 64 F)ev rec kb bs lower r watch:Yhzs ev watch ->w2n kb+32<=w2n watch ->w2n(YD bs)+52<=w2n watch ->Yi00 s h ev rec lower watch ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YD bs)+52<=scratchStart -> (forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yhzz s h ev rec lower ->Yhzv s ev rec watch h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Yhzv s ev rec watch t.
Proof.
intros Watch KLow SLow Extra M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
refine(Yhzw h t s ev rec _ r Yhzr watch Watch store_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold Yhzr in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W&Ptr)En Body Flow.
pose proof(YcS x ev rec(proj1(proj1 W)))as Floor.
destruct(Yxk guestFn_op_sstore h x z site args b ls rt o kb ltac:(unfold YGM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
split;[|exact(eq_trans(Words watch(or_intror KLow))Ptr)].
refine(YDt s x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W&Ptr)En Body Flow.
pose proof(YcS x ev rec(proj1(proj1 W)))as Floor.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeZ f=true)by(destruct Ch as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YJ2)as ->.
pose proof(All _ _(Yaa _ _ _ _ At))as K.
destruct(YLP(set_locals ls(dec_clock x))z v(YD bs)C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
split;[|exact(eq_trans(Words watch(or_intror SLow))Ptr)].
refine(YDt s x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Enter.
pose proof(Ya8 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(In:List.In f YgJU)by(unfold YgJU;cbn[List.map List.In];intuition congruence).
destruct(Frames site f args x b ls rt v z In At Here W En Body ltac:(lia))as(G&Words).
split;[exact(YDt s x z ev rec Fr Gap G Words(proj1 W)(proj2 W))|].
exact(eq_trans(Extra site f args x b ls rt v z In At Here W En Body ltac:(lia))Ptr).
Qed.
Theorem Yi02 {F}(s h t:state 64 F)ev rec kb bs lower r:mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YD bs)+52<=scratchStart -> (forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yhzz s h ev rec lower ->Yhzx s ev rec h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Yhzx s ev rec t.
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
pose proof(YcS h ev rec(proj1(proj1(proj1 Live))))as Floor.
assert(High:w2n rec<=w2n(ev+n2w 112)%w).
{ pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yi01 s h t ev rec kb bs lower r(ev+n2w 112)%w(or_introl eq_refl)ltac:(lia)ltac:(lia)_ M Fr Gap Kb Fit Fits All Frames Live Run Good Time).
intros site f args x body ls rt v z In At Here Q En Body Bound.
exact(proj2(Frames site f args x body ls rt v z In At Here Q En Body Bound)_ High).
Qed.
End QcK4.
Module QIs.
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
Import QN QT QQ QaP Qad Qh5 Qeg QJ Qaf QmM QG Qhl Qgv Qae Qj7 Qab.
Import alignment.
Import Qh7 QaT Qdh.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal Qby.
Import Qbg QQ QaW QaX QG Qae Qad.
Import SourceSemantics.
Import Qah QaT QG Qaw Qdh Qbg QaW.
Import alignment.
Import QlC QaF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qcg Qez Qay Qae QHG Qh2.
Theorem Yi03 input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->exists bs kb,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) /\ w2n kb+32<=w2n Yy/\w2n(YD bs)+52<=w2n Yy.
Proof.
intros D start Site.
destruct(Yh8 input ctxt s0 k s D Site)as(bs&kb&Lo&Al&Bs&Wk&Space).
exists bs,kb;split;[exact Bs|];split;[exact Wk|].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block&B&Key).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From))in Bs;rewrite B in Bs;injection Bs as<-.
destruct(YzB start st M(Yac _ _ _ D)Visit)as(buf&log&stop& (Buf&J&Cap&Pt) &Pre&Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as<-.
destruct(YgP9 input ctxt s0 k st D Visit)as(bs2&top&BB&Hp&High).
rewrite B in BB;injection BB as<-.
unfold Yn in Hp;rewrite Pt in Hp;injection Hp as<-.
lia.
Qed.
End QIs.
Module QcK5.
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
Import QbW QaF Qao QbE Qah Qzm QQ Qac QJ QN QG Qte QRY QYe Qe0 QZ QaU QcK3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QT QcK4 QIs QCP QbM QY Qab.
Definition store_sites lower(s:S)(ev rec:word 64):=forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->Yhzz s h ev rec lower.
Theorem Yi04 input ctxt s0 k(s t:S)ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaC s ev rec ->Yae s ev ->YH ev ->w2n rec+104<=w2n ev ->store_sites lower s ev rec ->Yhzx s ev rec t.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yi03 input ctxt s0 k s D Site)as(bs&kb&Bs&Key&Fit&Fits).
assert(Handler:forall h z r,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->evaluate(Yh guestFn_op_sstore,h)=(r,z) ->Yah r ->Yhzx s ev rec z).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:Yhzx s ev rec h).
{ split;[exact(YhJ s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
unfold Yl;rewrite(f_equal memory E:memory h=memory s);reflexivity. }
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Body)as Bound.
refine(Yi02 s h z ev rec kb bs lower r Mh Fr Gap _ Fit Fits _(Frames h At E)Live Body Flow ltac:(lia)).
- rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key.
- intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(Yk2 input ctxt s0 k s p u D Site Path)as(b&B&Sk).
rewrite(Yw5 s u _(proj1 Ms)Path),Bs in B;injection B as<-;exact Sk.
}
split.
- refine(Yhzy s t ev rec Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh I z r Body Good;exact(proj1(Handler h z r At E Body Good)).
- destruct(Y9d s ev rec Fr Gap St)as(_&Hand&_).
refine(Yhz6 Yz s s t ev rec 85 _ _ _ sstore_route sstore_fn(reached_root _ _)Fetch Ms Fr Gap(YcS s ev rec St)Hand _ Run).
intros h z r At E Body Good.
destruct(Handler h z r At E Body Good)as(((Stack&Obs) &Bz) &Slot).
destruct(Y9d z ev rec Fr Gap Stack)as(_&_&Cells).
unfold Yl in Slot;now rewrite<-Slot.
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
Import QbUu QbaJ QbVP Qag Qb9R Qb9a QEK Qkg QQ QJ QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Import ListNotations.
Definition Yi05 f:=Yf3X f||gallow["get_account_optional";"get_pre_state_account_optional";"get_storage_original";"htab_has";"htab_new";"jset";"set_storage";"warm_storage_key"]f.
Lemma Yi06:List.forallb Yi05 YgJU=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi07:List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||List.forallb(Qag.entry_ok k Yi05)(functions guestAst))QEK.frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi08 {F}(s x z:state 64 F)ev rec f args body ls rt v:mapped x ->List.In f YgJU ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall k,List.In k QEK.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros M In Live En Run k K.
pose proof(proj1(List.forallb_forall _ _)Yi07 k K)as Check.
apply orb_true_iff in Check as[E|Chk].
- apply bool_decide_spec in E;subst k.
destruct(proj1(proj2(proj1(proj1 Live))))as(base&cap&top&_&_&Ptr&_).
assert(W:List.In f YXB)by(exact(or_intror(or_intror In))).
rewrite Ptr;exact(YgUI x z top f args body ls rt v M W Ptr En Run).
- pose proof(proj1(List.forallb_forall _ _)Yi06 f In)as A.
exact(Qag.Yap k Yi05 Chk(body,set_locals ls(dec_clock x))(proj1 M) (Qag.YBv k Yi05 Chk x f args body ls rt(proj1 M)En A)_ _ Run).
Qed.
End QcK6.
Module QcK7.
Import Qb3 Qbh8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbIN QbUW QbUZ QbUa QT QDD Qao QdP QdH QQ Qa9 Qaq Qab Qaj Qaiq QN SiteTracker Qay Qby Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem Yi09 {F}(h x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b site args:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->Ycb h x bs tx msg fence first/\ exists c d,Ydh x bs pl rows n bo arr tx log builder msg fence first ev c d.
Proof.
intros M Links Ev Fr Kb Lo Hi Order All At Here.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
set(Q:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\ Ycb h u bs tx msg fence first/\ exists c d,Ydh u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(Move:forall u z,Yj z=Yj u ->Q u ->Q z).
{ intros u z Eq(E&Pass&c&d&L).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[intros X R;exact(Ya4 u z _ _ _ _ _ Eq X(Pass X R))|exists c,d].
exact(YnM u z bs pl rows n bo arr tx log builder msg fence first ev c d(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L). }
assert(Initial:Q h)by(split;[exact Ev|split;[exact(fun _ R=>R)|now exists a,b]]).
assert(Calls:YlF opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yj u)u eq_refl Pre)as(E&Pass&c&d&Lu).
destruct(YH6 h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Allowed En Run E(All q u Visit))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Move z(Yj z)eq_refl);split;[rewrite Gl;exact E|].
split.
{ intros X R.
refine(YJM u z kb bs pl rows n bo arr tx log builder msg fence first(proj1 Lu)Lo Hi Order Gl D B _ X(Pass X R)).
intros addr Low Clear KeyClear.
destruct Eff as[Stack|[Key|Sk]].
- apply Stack;intro Bad;pose proof(YuF ev addr Fr Bad).
change scratchStart with(w2n Yy)in Low;lia.
- exact(Key addr Clear).
- exact(Sk addr KeyClear). }
refine(YgIM u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr Lo Hi Order Lu _ D B Eff).
pose proof(QbIN.rfq_of bs pl rows n bo arr tx log builder msg fence first ev kb Lo Hi u(proj1 Lu))as R.
destruct Eff as[Stack|[Key|Sk]].
- refine(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(YeVc u z _ _ _ _ _ _ _ _ _ _ _ _ _ R Gl D B _)).
intros addr(Low&_);apply Stack;intro Bad;pose proof(YuF ev addr Fr Bad);change scratchStart with(w2n Yy)in Low;lia.
- exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(YeVc u z _ _ _ _ _ _ _ _ _ _ _ _ _ R Gl D B(fun addr H=>Key addr(proj2 H)))).
- exact(YdZw u z bs pl rows n bo arr tx log builder msg fence first(proj1 Lu)(proj1 Order)(proj2 Order)Gl D B Sk). }
exact(proj2(Move(Yj x)x eq_refl(YgIE h x Q site args(proj1 M) (Move h(Yj h)eq_refl Initial)Calls At Here))).
Qed.
End QcK7.
Module Qpy.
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
Import QbVP QbFL QT Qh2 QCP Qe0 QbW FirstDirectRows Qw6 QaF Qao Qah Qzy Qzm QgY Qkg QcK5 QdH QQ Qac Qaq QJ Qab Qaj QY QN SiteTracker QG Qay Qby QcK6 QcK7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import asm.
Import alignment.
Import Qb3 QIP QcJc.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Definition YxY lower(s:S)(ev rec:word 64):=forall h,reached Yz s opcode h ->Yj h=Yj s ->forall site f args x body ls rt v z,List.In f(List.tl YgJU) ->lreach opcode h site x ->YN site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr.
Import QcK4 QcJp QZ.
Lemma Yi0A input ctxt s0 k(s:S)ev rec bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YaC s ev rec ->YH ev ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->forall h,reached Yz s opcode h ->Yj h=Yj s ->forall site args x body ls rt v z,lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->qbb s ev rec x ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) -> (Ycb s x bs tx msg fence first/\ YlP x z bs tx msg fence first(fun _ _=>True)) /\ Yl z msg 32=Yl x msg 32/\(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr).
Proof.
intros D start Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Vis))as Mx.
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(YnM s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u H;pose proof(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ H))as Path.
destruct(Yk2 input ctxt s0 k s q u D Site Path)as(bl&Bh&Sk).
rewrite(Yw5 s u _(proj1 Ms)Path),Bs in Bh;injection Bh as<-;exact Sk. }
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
destruct(Yi09 h x bs pl rows n bo arr tx log builder msg fence first ev kb a b site args Mh Rh ltac:(rewrite G;exact(proj1(proj1 Ex)))Fr ltac:(rewrite G;exact Key)ltac:(change sourceBase with 2701131776 in Lo;lia)Space Order All Vis Here)as(Pass&c&d&R&Car&Links).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yw2)as ->.
pose proof(Yhb x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
split.
{ split.
- intros X R0;exact(Pass X(Ya4 s h _ _ _ _ _ E X R0)).
- assert(Base:216<=w2n bs)by(change sourceBase with 2701131776 in Lo;lia).
destruct(YnM x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ev c d eq_refl eq_refl eq_refl(conj R(conj Car Links)))as(_& (fl&Rows) &_).
pose proof(YhyW(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first ev fl c d v Base Mx Fr(proj1(proj1(proj1(proj1 Q)))) (All site x Vis)Rows Links Order R' Run)as Keep.
intros X R0;exact(Keep X(Ya4 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl X R0)). }
split.
- exact(YhzH(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first ev v Mx Fr(proj1(proj1(proj1(proj1 Q)))) (All site x Vis)Links Order R' Run).
- intros addr Low.
exact(YfYj(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx R' (proj1(proj1(proj1(proj1 Q))))Fr Links(All site x Vis)Order Run addr(N.le_trans _ _ _(YcS x ev rec(proj1(proj1 Q)))Low)).
Qed.
Theorem Yi0B input ctxt s0 k(s:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YaC s ev rec ->YH ev ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->YxY lower s ev rec ->store_sites lower s ev rec.
Proof.
intros D start Site Ex Fr L Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Vis))as Mx.
split;[exact(Yi08 s x z ev rec f args body ls rt v Mx In Q En Run)|].
destruct In as[<-|Other].
2:{ exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time). }
exact(proj2(proj2(Yi0A input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))).
Qed.
Definition Yi0C {F} lower(s:state 64 F)(ev rec watch:word 64):=forall h,reached Yz s opcode h ->Yj h=Yj s ->forall site f args x body ls rt v z,List.In f(List.tl YgJU) ->lreach opcode h site x ->YN site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->memory z watch=memory x watch.
Definition Yi0D {F} lower(s:state 64 F)(ev rec msg:word 64):=Yi0C lower s ev rec(msg+n2w 32)%w.
Theorem Yi0E input ctxt s0 k(s:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YaC s ev rec ->YH ev ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yi0D lower s ev rec msg ->forall h,reached Yz s opcode h ->Yj h=Yj s ->Yi00 s h ev rec lower(msg+n2w 32)%w.
Proof.
intros D start Site Ex Fr L Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
destruct In as[<-|Other].
- exact(proj1(proj2(Yi0A input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))).
- exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time).
Qed.
Import QcJw.
Theorem Yi0F input ctxt s0 k(s:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first a b watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YaC s ev rec ->YH ev ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->packet_word s bs tx msg fence first watch ->Yi0C lower s ev rec watch ->forall h,reached Yz s opcode h ->Yj h=Yj s ->Yi00 s h ev rec lower watch.
Proof.
intros D start Site Ex Fr L WordAt Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
destruct In as[<-|Other].
- destruct(proj1(Yi0A input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))as(Pass&Keep).
destruct WordAt as(X&base&len&RT&Own&High&Cell).
exact(proj2(Keep X(Pass X RT))base len watch Own I High Cell).
- exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time).
Qed.
End Qpy.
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
Import list.
Import pan_commonProps.
Import QcX QbYL QgL Qb3 QbcE Q0n Qeh QaT QbYM QLN QFj QbTz QZ QT QU FirstDirectRows Qan Qvx Qah QaE QSQ QQ QbM QtS Qn9 Qb9j Qac Qai QJ Qab QcJt QY QaK QQ8 QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Definition Yi0G {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first target kb,Yam s bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs/\w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ Ya s(strlit "addr")target/\Ya s(strlit "key")kb/\ ((Ycj s bs tx msg fence first target/\Yb2 s bs tx) \/ (account_key_phase true s tx target/\Yfn s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))) /\ forall account after v,reached body s(Yh guestFn_get_account_optional)account ->Yj account=Yj s ->Ya account(strlit "addr")target ->evaluate(Yh guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->exists prior address lo items,YbL after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Theorem Yi0H input ctxt s0 k lower s t msg ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yi0G s msg ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yl t msg 32=Yl s msg 32.
Proof.
intros D start Visit U P(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&target&kb&Tables&Sponge&B&L&Addr&Key&Route&Post)Run Time.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgHM s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
destruct(Post account after v At Entry Arg Read)as(prior&address&lo&items&Ra).
pose proof(Yhb s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Read)as Cut.
assert(Witness:forall x y rv,reached body s after_block_read x ->Yam x bs pl rows n bo arr tx log builder msg fence first ->evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->YHz bs pl rows n bo arr tx log builder msg fence first x y).
{
intros x y rv AtW Rm Wit.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Where)as(bs' &nib&Found&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in Found;injection Found as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Wit)as Tl.
destruct(Yyh input ctxt s0 k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)ltac:(lia)Nib Before Wit)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgQ9 bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YXr input ctxt s0 k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm ltac:(lia)Nib Before Wit)H Dom Be Keep). }
assert(Both:YfW account after tx msg/\ (Ycj en bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Yci s account bs tx msg fence first target(Ya4 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YlY account bs tx msg fence first target Ca(Yd1 s account bs tx Entry Ix))as(Kp&Kb).
split.
+refine(proj2(YgYh bs pl rows n bo arr tx log builder msg fence first body s M(fun z=>YfW account z tx msg)_ _ _ _ account after target v At Ta Kp Kb Arg Read(YgV account account tx msg eq_refl))).
*intros x y _ E I;exact(Yho account x y tx msg I(YgV x y tx msg E)).
*intros x y addr R T Mx _ A Mark I.
exact(Yho account x y tx msg I(YgQ6 x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" addr R T(or_introl eq_refl)(or_introl eq_refl)Mx A Mark)).
*intros x y addr rv R T Mx _ _ Mark I.
exact(Yho account x y tx msg I(YgQ7 x y bs pl rows n bo arr tx log builder msg fence first rv R T Mx Mark)).
*intros x y rv Reach R Body I;destruct(Witness x y rv Reach R Body)as(T&Pass).
exact(conj T(Yho account x y tx msg I Pass)).
+left;refine(Yci after en bs tx msg fence first target(Ya4 after en bs tx msg fence first Frame)_).
refine(Yci account after bs tx msg fence first target _ Ca).
exact(YgYo input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Kp Kb Arg Ta).
- split;[|right;exact Pos].
exact(proj2(YgQC bs pl rows n bo arr tx log builder msg fence first body s M Witness account after target v At Ta(account_key_phase_frame true s account tx target Entry Phase) (YiX s account bs target Entry Block)Arg Read)). }
destruct Both as(Pass&Pos).
pose proof(Yho s account after tx msg(YgV s account tx msg Entry)Pass)as Save.
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
pose proof(YcX after en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Frame Ra)as Re.
assert(Low:88<=w2n log)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(YhzN en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret Me Re B Low L Ad K Ox Pos Tail)as Keep.
destruct Save as(Saved&_);unfold Yl in*.
rewrite(f_equal memory Exit:memory t=memory fin),Keep,(f_equal memory Frame:memory en=memory after);exact Saved.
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
Import SourceSemantics.
Import Qjo QbVP QbFM Qh1 QT QU QaF Qzm QgY Qkg Qa9 Qai Qaf Qaq QJ QbX Qab QcK1 QcK2 QcK0 QY QN Qau SiteTracker QG Qpy.
Import QbhI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import list.
Import ListNotations.
Import QcK8.
Definition Yi0I {F}(start c:state 64 F)msg(original:bool):=exists ws item kb bs pl rows n bo arr tx log builder fence first,Ya6 start ws/\w2n ws<=w2n msg/\Yav(Yhzh msg)item/\ YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first/\ if original then exists addr,Yhe c bs addr/\Ya c(strlit "addr")addr else Yal bs tx.
Definition Yi0J {F}(start:state 64 F)lower(s:state 64 F)ev rec msg:=forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->forall site f args x body ls rt v z,List.In f(List.tl YgJU) ->lreach(Yh guestFn_op_sstore)h site x ->YN site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z -> (f=strlit "get_storage_original" ->Yi0I start(set_locals ls(dec_clock x))msg true) /\ (f=strlit "get_storage" ->Yi0I start(set_locals ls(dec_clock x))msg false) /\ (f=strlit "set_storage" ->Yi0G(set_locals ls(dec_clock x))msg).
Theorem Yi0K input ctxt s0 k lower(s:S)ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,s))) ->Yi0J start lower s ev rec msg ->Yi0D lower s ev rec msg.
Proof.
intros D start Site U P Cut Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time)as(Old&Current&Write).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Here En)as Enter.
pose proof(reached_trans _ _ _ _ _ _ At Enter)as Visit.
assert(Cs:code s=Yi)by exact(YJ QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Site).
pose proof(Ydb _ _ _ _(YJ _ _ Cs _ _ At)Lex)as C.
destruct In as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP Yi(strlit "get_storage_original")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_get_storage_original,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Old eq_refl)as(ws&item&kb&bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&Work&Low&Sep&Cache&addr&Key&Addr).
exact(Yhzq input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first addr v ws item kb D Site Visit U P Cut Work Low Sep Cache Key Addr Run).
- assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YfV,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Current eq_refl)as(ws&item&kb&bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&Work&Low&Sep&Cache&Order).
destruct(Yk2 input ctxt s0 k s _ _ D Site Visit)as(b&Hb&Sk).
pose proof Cache as(_&_&_&_&_&_&_& (_&_&_&_&_&_&_&_&Bs&_) &_).
rewrite Bs in Hb;injection Hb as<-.
exact(Yhzn input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first v ws item kb D Site Visit U P Cut Work Low Sep Cache Sk Order Run).
- assert(Fn:FLOOKUP Yi(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(Yh guestFn_set_storage,One)))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
exact(Yi0H input ctxt s0 k lower _ z msg v D(reached_trans _ _ _ _ _ _ Site Visit)U P(Write eq_refl)Run Time).
Qed.
End QcK9.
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
Import Qjo QbVP QbFM Qh1 QT QU QaF Qzm QgY Qkg Qa9 Qai Qaf Qaq QJ QbX Qab QcK1 QcK2 QcK0 QY QN Qau SiteTracker QG Qpy.
Import QbhI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import list.
Import ListNotations.
Import QcJv QaQ Qat.
Definition packet_read_layout {F}(start c:state 64 F)msg watch(original:bool):=exists ws item kb bs pl rows n bo arr tx log builder fence first X base len,Y7 c bs tx msg fence first X/\X base len/\YC base len watch/\ w2n msg+176<=w2n base/\216<=w2n bs/\ Ya6 start ws/\w2n ws<=w2n base/\Yav(Yhzj base len)item/\ YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first/\ if original then exists addr,Yhe c bs addr/\Ya c(strlit "addr")addr else Yal bs tx.
Definition Yi0L {F}(start:state 64 F)lower(s:state 64 F)ev rec msg watch:=forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->forall site f args x body ls rt v z,List.In f(List.tl YgJU) ->lreach(Yh guestFn_op_sstore)h site x ->YN site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z -> (f=strlit "get_storage_original" ->packet_read_layout start(set_locals ls(dec_clock x))msg watch true) /\ (f=strlit "get_storage" ->packet_read_layout start(set_locals ls(dec_clock x))msg watch false) /\ (f=strlit "set_storage" ->YhzP(set_locals ls(dec_clock x))msg watch).
Theorem Yi0M input ctxt s0 k lower(s:S)ev rec msg watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,s))) ->Yi0L start lower s ev rec msg watch ->Yi0C lower s ev rec watch.
Proof.
intros D start Site U P Cut Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time)as(Old&Current&Write).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Here En)as Enter.
pose proof(reached_trans _ _ _ _ _ _ At Enter)as Visit.
assert(Cs:code s=Yi)by exact(YJ QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Site).
pose proof(Ydb _ _ _ _(YJ _ _ Cs _ _ At)Lex)as C.
destruct In as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP Yi(strlit "get_storage_original")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_get_storage_original,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Old eq_refl)as(ws&item&kb&bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&X&base&len&RT&Own&Cell&High&Floor&Work&Low&Sep&Cache&addr&Key&Addr).
exact(original_packet_word input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first addr v ws item kb X base len watch D Site Visit U P Cut Work Low Sep Cache RT Own Cell Key Addr Run).
- assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YfV,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Current eq_refl)as(ws&item&kb&bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&X&base&len&RT&Own&Cell&High&Floor&Work&Low&Sep&Cache&Order).
destruct(Yk2 input ctxt s0 k s _ _ D Site Visit)as(b&Hb&Sk).
pose proof Cache as(_&_&_&_&_&_&_& (_&_&_&_&_&_&_&_&Bs&_) &_).
rewrite Bs in Hb;injection Hb as<-.
exact(Yhzo input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch D Site Visit U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run).
- assert(Fn:FLOOKUP Yi(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(Yh guestFn_set_storage,One)))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
exact(YhzQ input ctxt s0 k lower _ z msg watch v D(reached_trans _ _ _ _ _ _ Site Visit)U P(Write eq_refl)Run Time).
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
Import QbVP QT QaF Qkg Qaq QJ Qab QcJv QcK9 QcKA QcK0 QaQ QN Qat Qau SiteTracker Qae Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import list.
Import ListNotations.
Definition Yi0N {F}(c:state 64 F)msg watch:=exists bs tx fence first X base len,216<=w2n bs/\Y7 c bs tx msg fence first X/\ X base len/\w2n msg+176<=w2n base/\YC base len watch/\ forall hp ws item,Yb0 c hp ws item ->Yav(Yhzj base len)item.
  Lemma Yi0O {F}(start c:state 64 F)msg original watch:Yi0I start c msg original ->Yi0N c msg watch ->packet_read_layout start c msg watch original.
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
Definition Yi0P {F}(s:state 64 F)lower ev rec msg watch:=forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->forall site f args x body ls rt v z,List.In f(List.tl YgJU) ->lreach(Yh guestFn_op_sstore)h site x ->YN site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z -> (f=strlit "get_storage_original" \/f=strlit "get_storage" ->Yi0N(set_locals ls(dec_clock x))msg watch) /\ (f=strlit "set_storage" ->YhzP(set_locals ls(dec_clock x))msg watch).
Lemma Yi0Q {F}(start s:state 64 F)lower ev rec msg watch:Yi0J start lower s ev rec msg ->Yi0P s lower ev rec msg watch ->Yi0L start lower s ev rec msg watch.
Proof.
intros Tables Sites h At E site f args x b ls rt v z In L Call Q En Run Time.
destruct(Tables h At E site f args x b ls rt v z In L Call Q En Run Time)as(Old&Current&_).
destruct(Sites h At E site f args x b ls rt v z In L Call Q En Run Time)as(Own&Write).
split;[|split;[|exact Write]].
- intro Is;exact(Yi0O _ _ _ _ _(Old Is)(Own(or_introl Is))).
- intro Is;exact(Yi0O _ _ _ _ _(Current Is)(Own(or_intror Is))).
Qed.
End QcKB.
Module QcKC.
Import QbUW QbUX.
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
Import QgR QcD QEg Qb3 QZ QT Qh2 QCP QaF Qah Qzm Qkg QdD QQ Qac Qaq QJ Qab Qcy QcJq Qer QcJs QcKB QcJv QeC Qma Qgm QY QN Qat Qau SiteTracker QG Qay Qby.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Import ListNotations.
Definition Yi0R {F}(s:state 64 F) (msg:word 64) (frames:list(word 64*word 64)) :=forall ws item,Yaz s ws item ->forall p r,List.In(p,r)frames ->forall base len,YeO s p base len ->forall d size,YV item d size ->w2n msg+176<=w2n d ->YU base len d size.
Theorem Yi0S input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first frames:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->Yko s bs pl rows n bo arr tx log builder msg fence first ->Ycx s bs tx msg fence first frames ->Yi0R s msg frames ->forall p r,List.In(p,r)frames ->forall base len,YeO s p base len ->forall watch,YC base len watch ->forall h,reached Yz s opcode h ->Yj h=Yj s ->forall site x args ls,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->Yi0N(set_locals ls(dec_clock x))msg watch.
Proof.
intros D start Sys(ev&rec&a&b&Fr&_&_&Stack&L)Head(X&RX&Bound)Clear p r I base len Rel watch Cell h At E site x args ls Lex Here.
destruct(Bound p r I base len Rel)as(Own&High).
destruct(Yh8 input ctxt s0 k s D Sys)as(block&kb&Low&_&BL&Key&Fit).
pose proof(proj1 L)as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in BL;injection BL as<-.
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb))in Key.
change(2701131776<=w2n kb)in Low.
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Sys Head Key)as(Order&ws&cache&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(Yhl s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St&Lh).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u Visit.
pose proof(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ Visit))as Hit.
destruct(Yk2 input ctxt s0 k s q u D Sys Hit)as(bs0&Hb&Sk).
rewrite(Yw5 s u _(proj1 Ms)Hit),Bs in Hb;injection Hb as<-;exact Sk. }
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
pose proof(YhzL h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Mh Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Ch x site args ls Lex Here X(Ya4 s h bs tx msg fence first E X RX))as Rc.
assert(Min:216<=w2n bs)by lia.
exists bs,tx,fence,first,X,base,len;refine(conj Min(conj Rc(conj Own(conj High(conj Cell _))))).
destruct(YhzJ h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Mh Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Ch x site args Lex Here)as(_&Cx&_).
set(c:=set_locals ls(dec_clock x)).
pose proof(YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)as Cc.
destruct(proj1 Cc)as(top&_&_&_&_&K& (_&Sl) &_&_&B&V&Str&T).
intros hp w q(K' & (_&Sl') &_&_&B' &V' &Str' &T').
change(FLOOKUP(globals c)(strlit "ws")=Some(ValWord w))in K'.
rewrite K in K';injection K' as<-.
assert(Eq:q=cache).
{ refine(Ya9 c hp top q cache(conj B'(conj V'(conj Str'(YKU _ _ _ _ _ _ T')))) (conj B(conj V(conj Str(YKU _ _ _ _ _ _ T))))_).
change(Yl c ws 32=panSem.Word(Yq q))in Sl';congruence. }
subst q;intros u m d size(-> & ->)Hit;destruct(proj2(proj2(Loc d size Hit)))as[Above|Below].
- exact(Clear ws cache(proj1 Cache)p r I base len Rel d size Hit Above).
- right;lia.
Qed.
Definition Yi0T {F}(s:state 64 F)lower ev rec msg watch:=forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->forall site args x body ls rt v z,lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->qbb s ev rec x ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YhzP(set_locals ls(dec_clock x))msg watch.
Lemma Yi0U {F}(s:state 64 F)lower ev rec msg watch: (forall h,reached Yz s opcode h ->Yj h=Yj s ->forall site x args ls,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->Yi0N(set_locals ls(dec_clock x))msg watch) -> (forall h,reached Yz s opcode h ->Yj h=Yj s ->forall site args x body ls rt v z,lreach opcode h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z -> (forall u ol,lreach opcode h YpR u ->Yi0N(set_locals ol(dec_clock u))msg watch) ->Yi0N(set_locals ls(dec_clock x))msg watch) ->Yi0T s lower ev rec msg watch ->Yi0P s lower ev rec msg watch.
Proof.
intros Original Current Later h At Eq site f args x body ls rt v z Which Lex Here Frame En Run Low.
destruct Which as[<-|Rest].
- split;[intro;exact(Original h At Eq site x args ls Lex Here)|intro Bad;discriminate Bad].
- destruct Rest as[<-|[<-|[]]].
+split;[|intro Bad;discriminate Bad].
intros _. apply(Current h At Eq site args x body ls rt v z Lex Here En Run Low).
intros u ol Visit;exact(Original h At Eq YpR u read_args ol Visit(conj eq_refl eq_refl)).
+split;[intros[Bad|Bad];discriminate Bad|].
intros _;exact(Later h At Eq site args x body ls rt v z Lex Here Frame En Run Low).
Qed.
End QcKC.
Module QcKD.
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
Import QZ Qta QT QdE QU Qam QaG Qab QN Qak QaA QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yi0V {F}(s:state 64 F)child w:Ya s(strlit "child")child ->eval s(Cmp asm.Equal(YlD 160)(panLang.Const(n2w 0)))=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->Yl s child 160=panSem.Word(n2w 0).
Proof.
intros Kid Test B;cbn[eval]in Test.
destruct(eval s(YlD 160))as[[[err]| | ]|]eqn:Read;try discriminate Test.
change(Some(ValWord(if asm.word_cmp asm.Equal err(n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
cbn[asm.word_cmp]in Test;destruct(bool_decide(err=n2w 0))eqn:C in Test.
- apply bool_decide_spec in C;subst err.
exact(YmF _ _ _ _(QU.Ybg s _ _(n2w 160)Kid)Read).
- injection Test as<-;discriminate B.
Qed.
Lemma Yi0W {F}(mid ep:state 64 F)child:code mid=Yi ->YF mid child ->Yl mid child 160=panSem.Word(n2w 0) ->evaluate(QdE.epilogue_call,mid)=(None,ep) ->Yj ep=Yj mid.
Proof.
intros C Active Flag Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock mid))in*.
cbv[Yh guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(YdA _ _ _ _ _(fun x y v H=>YiD p eq_refl x y _ H)Body)as(m&Choose&End)end.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of Choose with context[eval en ?test]=>change test with(Cmp asm.NotEqual(Ybb(strlit "ev")160)(panLang.Const(n2w 0)))in Choose end.
cbn[eval]in Choose.
destruct(eval en(Ybb(strlit "ev")160))as[[[err]| | ]|]eqn:Read;try discriminate Choose.
pose proof(YmF _ _ _ _(YdJ en _ child 160 Active)Read)as E.
change(Yl mid child 160=panSem.Word err)in E;rewrite Flag in E;injection E as<-.
change(evaluate(panLang.Skip,en)=(None,m))in Choose.
rewrite evaluate_eqn in Choose;injection Choose as<-;reflexivity.
Qed.
End QcKD.
Module QMD.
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
Import Qcw QbjA Qbj9 QbjB QbRC QZ QT QU Qaa Qao Qbj QaG QaU QQ QxP Qac Qd6 QJ QaV Qaj QFe QcB QY QaQ Qat QlS Qae Qbs Qco Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Lemma Yi0X {F}(x:state 64 F)bs tx msg fence first key:YhQ x bs tx msg fence first key ->exists wide,Y7 x bs tx msg fence first wide/\Yca 20 wide key.
Proof.
intros(Al&wide&Tables&Held);exists wide;split;[exact Tables|].
destruct Tables as(hp&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits key 24 Held)as(_&_&Bound);pose proof(w2n_lt hp).
split;[lia|];intros a(j&J& ->);exists key,24;split;[exact Held|].
unfold Qat.YC;rewrite(YoB key 20 j)by lia.
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.div_mod(w2n key+j)8 ltac:(lia)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(lia));lia.
Qed.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop).
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
  Definition YYK(x:state 64 F):=exists key(wide:word 64->N->Prop),Ya x(strlit "addr")key/\ Y7 x bs tx msg fence first wide/\Yca 20 wide key.
Definition YGg(root:prog 64):=forall x fin hp len v,reached root entry(Yh guestFn_set_code)x ->YYK x ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->reg x/\Yaw x ->reg fin/\Yaw fin.
Definition Yi0Y child:=exists pm key,Ya entry(strlit "child")child/\Ya entry(strlit "msg")pm/\ Yl entry pm 32=Word key/\w2n child+280<=w2n(pm+n2w 32)%w/\ YhQ entry bs tx msg fence first key.
Theorem Yi0Z(last:state 64 F)child r:mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet ->YF entry child ->YH child -> (forall v,r=Some(panSem.Return v) ->Yi0Y child) ->YGg(Yh guestFn_create_finish) ->evaluate(Yh guestFn_create_finish,entry)=(r,last) ->Yah r ->lower<=clock last ->reg entry/\Yaw entry ->reg last/\Yaw last.
Proof.
intros M Owned Room Active ChildPlaced Targets Publish Run Flow Time Init.
set(P:=fun s:state 64 F=>reg s/\Yaw s).
assert(P0:P entry)by exact Init.
assert(Heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy).
{ intros s((G&_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I(R&W);split;[exact(Yhr s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
exact(YuA s t bs tx msg fence first owns h h(proj1 R)Fr W). }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as(pm&key&Ch&Ms&Cell&Above&Held).
destruct(Ygps entry last child pm ret M Active Ch Ms Run)as(len&c&done_&Visit&Narg&Small&_&Msg&_&Fee&Install&Back).
destruct(Heap _ P0)as(hp&H&Al&Cap).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yn c hp)by(unfold Yn;rewrite(proj1 Fee);exact H).
destruct(Ygpu c done_ hp len ret Mc Hc Cap Narg Small Install)as(x&y&rv&Site&Code&Len&Limit&Fr&Gl&Body&Close& (m&addr&LocalMsg&Addr&Read) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(YZI entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(Ygpr entry c x child _ Fee Gl High)as(_&Keep).
unfold Yl in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_&Roof&_);rewrite(Yo child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:YYK x).
{ destruct(Yi0X entry bs tx msg fence first key Held)as(wide&Tables&Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YGl entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaP _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:reg x).
{ refine(Yhr entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M(proj1 Init)Owned Room Step _ _);rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia) (conj Rx(YuA entry x bs tx msg fence first owns _ _(proj1(proj1 Init))Step(proj2 Init))))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
apply(Move y last(YI _ _ _ _ Body(path_mapped _ _ _ _ M Hit)));[| | |exact Py].
+rewrite<-Back;exact(f_equal(@Yx _)Close).
+rewrite D,<-(f_equal(@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+rewrite B,<-(f_equal(@be _ _)Close:be done_=be y),Bi,(Qbj.reached_byte_order _ _ _ _ Visit);reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yg6s P child ChildPlaced Move Heap Transfer entry last err M(conj P0 Active)Run).
Qed.
End Registration.
Lemma Yi0a {F:Type}(entry:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop)root p y:reached root entry p y ->YGg entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns root ->YGg y lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns p.
Proof.
intros Path All x fin hp len v Hit.
exact(All x fin hp len v(reached_trans _ _ _ _ _ _ Path Hit)).
Qed.
End QMD.
Module QcKE.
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
Import QFg QeL.
Import SiteTracker QEO Qey QsL QZ Qaq QN QT QU.
Import QbRk QzL QaG Qab QJ.
Import extra.
Import Qb3 QlS QMD QcKD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yi0b {F}(e u:state 64 F)q args rec kind child pm:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 16=panSem.Word kind ->YF e child ->Yl e rec 40=panSem.Word pm ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "create_finish")args ->kind=n2w 2/\Yl e child 160=panSem.Word(n2w 0) /\Yj u=Yj e/\ args=[Var Local(strlit "msg");Var Local(strlit "child")] /\ Ya u(strlit "msg")pm/\Ya u(strlit "child")child.
Proof.
intros Cur Tag Active Field R Here.
destruct(decide(kind=n2w 2))as[Eq|Other].
2:{ exfalso;exact(QbRk.Yg8s e u q args rec kind Cur Tag Other R Here). }
split;[exact Eq|].
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ pose proof(Yf2 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;contradiction. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;unfold YF in Active;rewrite Active in Ev0;injection Ev0 as<-.
lazymatch type of Ev3 with eval ?sn _=Some ?a=>assert(T:a=ValWord pm)by(apply(YFJ sn rec 40 pm a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Field|exact Ev3])end.
subst v3.
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Br in Rb,Pb.
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(k&Test2&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(k=n2w 0)))eqn:Br2 in Ra,Pa.
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
split.
{ lazymatch type of Test2 with eval ?sn _=Some _=>refine(Yi0V sn child k _ Test2 Br2);unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity end. }
adv Pa Ra Here.
destruct(YfQD _ _ _ _ Ra)as[(-> & ->)|(p&s&Step&Sub)].
- split;[reflexivity|split;[exact(eq_sym(proj2 Here))|]].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
- inversion Step;subst;exfalso;pose proof(Yf2 _ _ _ _ _ _ Sub Here)as I;vm_compute in I;exact I.
Qed.
Definition Yi0c {F}(e:state 64 F)bs tx msg fence first(child:word 64)rec:=exists kind pm,Yl e rec 16=panSem.Word kind/\Yl e rec 40=panSem.Word pm/\ (kind=n2w 2 ->Yl e child 160=panSem.Word(n2w 0) ->exists key,Yl e pm 32=panSem.Word key/\ w2n child+280<=w2n(pm+n2w 32)%w/\YhQ e bs tx msg fence first key).
Theorem Yi0d {F}(e u:state 64 F)q args rec child bs tx msg fence first b ls rt:code u=Yi ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->YF e child ->Yi0c e bs tx msg fence first child rec ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "create_finish")args ->QJ.entry_call u(strlit "create_finish")args b ls rt ->let call:=set_locals ls(dec_clock u)in YF call child/\Yi0Y call bs tx msg fence first child.
Proof.
intros C Cur Active(kind&pm&Tag&Field&Held)R Here(vs&V&L&_)call.
destruct(Yi0b e u q args rec kind child pm Cur Tag Active Field R Here)as(Eq&Clean&Frame& -> &Message&Kid).
destruct(Held Eq Clean)as(key&Cell&Above&Own).
cbn[extra.OPT_MMAP eval]in V;rewrite Message,Kid in V;injection V as<-.
assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(Yh guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split;[change(YF(Yj u)child);rewrite Frame;exact Active|].
exists pm,key;split;[reflexivity|split;[reflexivity|]].
split;[change(Yl(Yj u)pm 32=panSem.Word key);rewrite Frame;exact Cell|].
split;[exact Above|].
exact(Yoh e call bs tx msg fence first key(Ya4 e call bs tx msg fence first Frame)Own).
Qed.
End QcKE.
Module QcKF.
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
Import Qb3 Qui QXd QcI QZ QdE QfK Qc5 Qaa Qao QbN QaG Qab QcKD QcKE QN QlS Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition Yi0e {F}(en:state 64 F)bs tx msg fence first:=exists child rec parent,YF en child/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ memory en rec=panSem.Word parent/\YH child/\YH parent/\ Yi0c en bs tx msg fence first child rec.
Definition Yi0f {F}(pre:state 64 F)bs tx msg fence first:=forall child rec parent prev pm rest,YaH pre child rec((parent,prev)::rest) ->Yjk pre rec parent prev(n2w 2)pm ->Yl pre child 160=panSem.Word(n2w 0) ->exists key,Yl pre pm 32=panSem.Word key/\ w2n child+280<=w2n(pm+n2w 32)%w/\YhQ pre bs tx msg fence first key.
  Lemma Yi0g {F}(start pre a ep en:state 64 F)bs tx msg fence first:code a=Yi ->Yj a=Yj pre ->YbZ start pre ->Yi0f pre bs tx msg fence first ->evaluate(QdE.epilogue_call,a)=(None,ep) ->eval ep YlL=Some(ValWord(n2w 0)) ->Yj en=Yj ep ->YkR a ep ->Yi0e en bs tx msg fence first.
Proof.
intros C Same Bank Held Run Test Entry Protected.
pose proof(YpB pre a en(Ynr pre a Same) (YpB a ep en Protected(Ynr ep en Entry)))as Through.
destruct(Y0H start pre ep en Bank Test Entry Through)as(child&rec&parent&prev&kind&pm&rest&Chain&Link&_&Fc&_&_&_&Fp&_&Act&Cur&Par&_&Kind&Message).
exists child,rec,parent;refine(conj Act(conj Cur(conj Par(conj Fc(conj Fp _))))).
exists kind,pm;refine(conj Kind(conj Message _)).
intros Eq Clean;subst kind.
assert(Zero:Yl pre child 160=panSem.Word(n2w 0)).
{ unfold Yl in Clean;rewrite(proj1 Through)in Clean;[exact Clean|].
change(w2n Yy)with scratchStart.
destruct Fc as(Low&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia. }
assert(A:YF a child)by(change(YF(Yj a)child);rewrite Same;exact(proj1 Chain)).
assert(Z:Yl a child 160=panSem.Word(n2w 0))by(change(Yl(Yj a)child 160=panSem.Word(n2w 0));rewrite Same;exact Zero).
pose proof(eq_trans Entry(eq_trans(Yi0W a ep child C A Z Run)Same))as Frame.
destruct(Held child rec parent prev pm rest Chain Link Zero)as(key&Cell&Above&Al&Own).
exists key;split;[exact(eq_trans(f_equal(fun z:state 64 F=>Yl z pm 32)Frame)Cell)|].
split;[exact Above|exact(Yoh pre en bs tx msg fence first key(Ya4 pre en bs tx msg fence first Frame)(conj Al Own))].
Qed.
End QcKF.
Module Qjw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qlz QgL Qbbo QZ Qgz Qhw Qaa FrameIterationWork Qa4 QbN QaG Qbq QaR Qbz QcKF Qb1 Qa3 Qio Qsf.
Open Scope N_scope.
Local Opaque evaluate.
Section Targets.
Context {F:Type}(bs tx msg fence first:word 64).
Local Abbreviation S:=(state 64 F).
Definition Yi0h(s:S)p r:=Yl s r 16=panSem.Word(n2w 2) ->forall pm,Yl s r 40=panSem.Word pm ->exists key,Yl s pm 32=panSem.Word key/\ w2n(p:word 64)+280<=w2n(pm+n2w 32)%w/\Ycj s bs tx msg fence first key.
Definition YoA(s:S):=forall ev rec tail,YaH s ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->Yi0h s p r.
Lemma Yi0i s:YoA s ->Yi0f s bs tx msg fence first.
Proof.
intros Keys child rec parent prev pm rest Chain(_&_&Tag&Field)_.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag pm Field)as(key&Addr&Gap&Al&_&Held).
exists key;exact(conj Addr(conj Gap(conj Al Held))).
Qed.
Lemma Yi0j(s:S):Yoe s ->YoA s.
Proof.
intros(e&r&E&R&Tag)ev rec tail(A&B&Ch).
rewrite E in A;injection A as<-;rewrite R in B;injection B as<-.
pose proof(Ymx _ e r _ Ch _(spill_root s e r Tag))as Eq.
injection Eq as ->;intros p q[Z|[]]T;injection Z as<- <-.
rewrite Tag in T;discriminate T.
Qed.
Lemma Yi0k(s:S)ev rec tail:YaH s ev rec tail -> (forall p r,List.In(p,r)((ev,rec)::tail) ->Yi0h s p r) ->YoA s.
Proof.
intros(A&B&Chain)Good e r fs(E&R&Other).
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof(Ymx _ _ _ _ Chain _ Other)as Eq;injection Eq as<-;exact Good.
Qed.
Lemma Yi0l(s t:S)ev rec tail root stack:nested_frames root stack((ev,rec)::tail) ->Yei s t ev rec ->Yfm s t bs tx msg fence first ->forall p r,List.In(p,r)((ev,rec)::tail) ->Yi0h s p r ->Yi0h t p r.
Proof.
intros N Obs Pass p r I Old Tag pm Field.
pose proof(proj1(YqG _ _ _ _ _ N))as Links.
assert(Keep:forall i,List.In i Yayi ->Yl t r i=Yl s r i)by(intros i W;exact(Obs _(Links(p,r)I i W))).
rewrite Keep in Tag,Field by(cbn;tauto).
destruct(Old Tag pm Field)as(key&Cell&Above&Held).
exists key;split;[|exact(conj Above(YT1 s t bs tx msg fence first key Pass Held))].
unfold Yl;rewrite Obs;[exact Cell|].
pose proof(YgX4 _ _ _ N ev rec(or_introl eq_refl)).
assert(High:w2n ev+280<=w2n(pm+n2w 32)%w).
{ destruct I as[E|J];[now injection E as<- <-|].
pose proof(proj1(Ymd _ _ _ _ _ N p r J)).
pose proof(YgX4 _ _ _ N p r(or_intror J));lia. }
split;[now right|intro Eq];rewrite Eq in High.
rewrite Yo in High by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma Yi0m(s t:S)ev rec tail root stack:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yei s t ev rec ->Yfm s t bs tx msg fence first ->YoA s ->YoA t.
Proof.
intros C N A R Obs Pass Old.
pose proof(proj1(YqG _ _ _ _ _ N))as Links.
apply(Yi0k t ev rec tail(conj A(conj R(Yqt s t ev rec _ _(proj2(proj2 C))Links Obs)))).
intros p r I;exact(Yi0l s t ev rec tail root stack N Obs Pass p r I(Old ev rec tail C p r I)).
Qed.
Lemma Yi0n(s t:S)child top parent prev tail root stack:YaH s child top((parent,prev)::tail) ->nested_frames root stack((parent,prev)::tail) ->YaH t parent prev tail ->Yei s t parent prev ->Yfm s t bs tx msg fence first ->YoA s ->YoA t.
Proof.
intros C N Ct Obs Pass Old;apply(Yi0k _ _ _ _ Ct).
intros p r I;exact(Yi0l s t parent prev tail root stack N Obs Pass p r I(Old child top _ C p r(or_intror I))).
Qed.
Lemma Yi0o(s t:S)ev rec tail root stack child top:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YaH t child top((ev,rec)::tail) ->Yei s t ev rec ->Yfm s t bs tx msg fence first ->Yi0h t child top ->YoA s ->YoA t.
Proof.
intros C N Ct Obs Pass New Old;apply(Yi0k _ _ _ _ Ct).
intros p r[Eq|I];[injection Eq as<- <-;exact New|].
exact(Yi0l s t ev rec tail root stack N Obs Pass p r I(Old ev rec tail C p r I)).
Qed.
  End Targets.
End Qjw.
Module Qha.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import FrameIterationWork Qa4 Qbq QaR QaH Qb6 Qaz QJ Qab QN Qap Qj2.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
  Inductive live_history {F}(Live:state 64 F->Prop)(s:state 64 F):state 64 F ->Prop:= |Yi0p:live_history Live s(Yc9 s) |history_next x y:live_history Live s x ->Qbq.driver_prefix s x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Live x ->(Yan Yar y=true ->Live y) ->live_history Live s y.
Theorem Yi0q {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower: (forall x y:state 64 F,Yj y=Yj x ->Live x ->Live y) -> (forall x y:state 64 F,Yj y=Yj x ->Result x ->Result y) ->Live s ->Result s -> (forall x y j,(exists pre,Qbq.driver_prefix s pre/\live_history Live s pre/\Yan Yar pre=true/\x=dec_clock pre) ->reached driver s YR x ->evaluate(YR,x)=(None,y) ->source_work YE YR x=Some j ->lower<=clock y ->Live x ->Result y/\(Yan Yar y=true ->Live y)) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(YaB YE driver s)as(k&W).
destruct(Yai8 s t rv k Run W)as(fin&j&Trace&End&_);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->Qbq.driver_prefix s u ->live_history Live s u ->reached driver s Yb9 u ->Result u ->(Yan Yar u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix History At Before More;[exact Before|].
destruct(Yfe x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YCv _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step(dec_clock x)y j' (ex_intro _ x(conj Prefix(conj History(conj On eq_refl))))Inside Iter Cost ltac:(lia) (Lf x(dec_clock x)eq_refl(More On)))as(R&L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|exact(history_next Live s x y History Prefix On Iter(More On)L)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter(or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace(prefix_entry s) (Yi0p Live s) (Yaxo s));[exact(Rf s(Yc9 s)eq_refl R0)|intros _;exact(Lf s(Yc9 s)eq_refl L0)].
Qed.
End Qha.
Module Qlr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfJ QU QaF FrameIterationWork QQ QaH Qac Qb5 QJ QFe QcB Qkq QN Qae Qbs Qco QsB.
Import Qbq Qb6 QaR Qa4 QsQ QbT QaB Qcn Qaf Qab Qao Qha.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Definition YdU(Live:state 64 F->Prop) (s a:state 64 F)lower:=exists pre,Qbq.driver_prefix s pre/\Yan Yar pre=true/\ lower+1<=clock pre/\Yj a=Yj pre/\live_history Live s pre.
Definition Y2f(s:state 64 F)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->YdU L s a lower ->L a ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdU L s a lower ->L a ->L b).
Lemma Yi0r a out hp:mapped a ->owns packet bytes ->w2n msg+176<=w2n packet ->memaddrs out=memaddrs a ->be out=be a ->Yn a hp -> (forall k,List.In k Yjb ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) -> (forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->G a ->G out.
Proof.
intros Ma Owned Room Dom Byte H Keys Words(Reg&Links).
pose proof(proj1 Reg)as(h&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as<-.
assert(Frame:table_heap_frame a out hp hp).
{ constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words]. }
split.
+refine(Yhr a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(YuA a out bs tx msg fence first owns hp hp(proj1 Reg)Frame Links).
Qed.
Theorem Yi0s(s t:state 64 F)rv lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->Y2f s lower ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros M Owned Room Init(Finish&Other)Run Time.
assert(Gf:forall x y,Yj y=Yj x ->G x ->G y).
{ intros x y E(R&W);split;[exact(Ygz x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y E W). }
assert(Lf:forall x y,Yj y=Yj x ->L x ->L y).
{ intros x y E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya7(Yj y)ev rec);now rewrite E]]]]. }
apply(Yi0q L G s t rv lower Lf Gf Init(proj1 Init));[|exact Run|exact Time].
intros x y j(pre&Prefix&History&On0& ->)At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(Yfe _ On0)as(w&_&_&Pos);lia. }
destruct(YbMz driver s(dec_clock pre)y(YJ _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
- assert(Origin:YdU L s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
destruct(Finish _ _ Site Done End Cut Origin(Lf _ _ Frame Before))as(Z& [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact Z]].
+intro On;destruct(Yfe _ On)as(w&Guard&Pos&_).
pose proof(Ycy(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yar eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybj(YaX(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YUb a out Body)as(op&Fetch).
assert(Origin:YdU L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
assert(Next:L out).
{ destruct(classic(Yfd a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Cut Origin La)].
destruct La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YGV a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
split;[exact(Yi0r a out hp Ma Owned Room Dom Byte Ptr K W Ga)|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Driver.
End Qlr.
Module QcKG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qvy Qlz Qbdm QCT QXM QgL Qbfr Qy3 Qb3 QbdT QcI QZ Qgz Qhw QbN QaG Qbz QhM QJ Qab Qjw Qa3 Qio.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Yi0t {F}(s t:state 64 F)bs tx msg fence first:Yj t=Yj s ->YoA bs tx msg fence first s ->YoA bs tx msg fence first t.
Proof.
intros Frame Keep ev rec tail(A&B&Ch)p r I Tag pm Field.
pose proof(f_equal(@memory _ _)Frame:memory t=memory s)as Mem.
rewrite(f_equal(@globals _ _)Frame:globals t=globals s)in A,B.
pose proof(YhF t s _ _ _(eq_sym Mem)Ch)as Sp.
unfold Yl in Tag,Field;rewrite Mem in Tag,Field.
destruct(Keep ev rec tail(conj A(conj B Sp))p r I Tag pm Field)as(key&Cell&Gap&Held).
exists key;split;[unfold Yl;now rewrite Mem|].
exact(conj Gap(Yci s t bs tx msg fence first key(Ya4 s t bs tx msg fence first Frame)Held)).
Qed.
Section Switch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs tx msg fence first:word 64).
Local Abbreviation Keys:=(YoA bs tx msg fence first).
Lemma Yi0u(start s t:S)child top parent prev tail:YbZ start s ->YaH s child top((parent,prev)::tail) ->YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->Yei s t parent prev ->Yfm s t bs tx msg fence first ->Keys s ->Keys t.
Proof.
intros(ev&r&fs&root&stack&Ex&N&Spill&_)Chain.
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Ymx _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
intros Act Cur Obs Pass Old.
refine(Yi0n bs tx msg fence first s t child top parent prev tail root stack0 Chain Sub _ Obs Pass Old).
split;[exact Act|split;[exact Cur|]].
inversion Ch as[|? ? a b k m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(rest&L);injection L as<- <- <-.
exact(Yqt s t parent prev _ _ More(proj1(YqG _ _ _ _ _ Sub))Obs).
Qed.
End Switch.
End QcKG.
Module QcKH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import QcI QjT FrameIterationWork Qa4 Qbq QaR QaH Qaz QJ Qjw QN Qap.
Import Qha.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition Yi0v {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x ->YbZ start y/\YoA bs tx msg fence first y.
Definition Yi0w {F}(start head:state 64 F)cut bs tx msg fence first(Live I:state 64 F->Prop) :=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x ->I x ->I y.
End QcKH.
Module QcKI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJg QbQj QoO BBPc QcI Qaw Ql9 Qe0 QbW FrameIterationWork Qa4 QbT Qah Qcm Qbq QaR QQ QaH Qbz QxP Qac QhM Qai Qci Qaz Qb5 QCR QJ QcKH Qjw QcKG QY QN QG Qap QbQm Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem Yi0x {F}(start s t:state 64 F)bs tx msg fence first hp j:mapped s ->YbZ start s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some j ->YoA bs tx msg fence first s ->YoA bs tx msg fence first t \/YfDz s t j.
Proof.
intros M(ev&rec&tail&root&stack&Live&Nest&Spill&_)H Max Run W Old.
destruct(YlZ s t j(proj1 M)Run W)as[Finish|(pc&u&b&k&Pc&Fetch&Call&Grade&End&Cost)].
{ right;now left. }
destruct(Yq0(w2n b))eqn:Cb;[left|right;right;exists pc,b;auto].
set(en:=Ybj(YaX s)pc)in*.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
pose proof(YeB s en ev rec eq_refl Live)as Entry.
destruct(Ye1v en u ev rec hp(w2n b)Cb Fetch M Fr Low Gap H Max Entry Call)as(Next&Obs).
destruct(YGV en u ev rec hp b(or_introl(YfKq b Cb))Fetch M Fr Low Gap(proj1 Entry)H Max Call)as(_&Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Be&_).
pose proof(proj1 Next)as(Et&Ct&_).
pose proof(proj1 Entry)as(E&C&_).
refine(Yi0t u t bs tx msg fence first End _).
refine(Yi0m bs tx msg fence first en u ev rec tail root stack(conj E(conj C(YhF s en ev rec _ eq_refl Spill)))Nest Et Ct Obs _(Yi0t s en bs tx msg fence first eq_refl Old)).
intros owns R;exists owns;split;[|auto].
pose proof R as(h&os&fs&ws&Ptr&Al&_).
assert(He:Yn en hp)by exact H.
unfold Yn in Ptr,He;rewrite He in Ptr;injection Ptr as<-.
refine(YGl en u bs tx msg fence first hp hp owns R H _ Al(conj(N.le_refl _)Max)_ _ D Be Keep).
- unfold Yn;rewrite Keys;[exact He|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
Qed.
Definition Yi0y {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x ->YfDz(dec_clock x)y j ->YbZ start y/\YoA bs tx msg fence first y.
Theorem Yi0z input ctxt s0 k lower head bs tx msg fence first Inv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Yi0y start head lower bs tx msg fence first Inv ->Yi0v start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(classic(YfDz(dec_clock x)y j))as[Rest|Placed].
{ exact(Other x y j Past On Run Next Lx Ly Cut W Bank Keys Rest). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
split.
- refine(Yg4w input ctxt s0 k lower head x y j D U P At Past On Run Cut Bank W _ _).
+intros pc u op a Pc Site Body End Fetch _ Miss Live.
assert(Check:Yq0(w2n op)=true).
{ destruct(Yq0 _)eqn:E;[reflexivity|exfalso;apply Placed;right;exists pc,op;auto]. }
assert(Ex:w2n op=231 \/w2n op=232).
{ apply(Yg4z op Check);intros[Test|Range];apply Miss;[left;left;exact Test|right;exact Range]. }
unfold w2w in Fetch;destruct Ex as[E|E];rewrite E in Fetch.
*exact(Yg59 false a u(path_mapped _ _ _ _ M Site)Fetch Body Live).
*exact(Yg59 true a u(path_mapped _ _ _ _ M Site)Fetch Body Live).
+intros[[[Cases _]_]_];exfalso;apply Placed.
destruct Cases as[[Cl|[Cases _]]_];[now left|].
destruct Cases as[Done|(pc&b&Pc&Fetch&Bad&_)];[now left|right;exists pc,b;auto].
- pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(Ymi start x Yb9 lower M(Yac _ _ _ D)U P eq_refl Visit ltac:(lia))as(hp&fp&sp& (H&_) &_&Max&_).
destruct(Yi0x start(dec_clock x)y bs tx msg fence first hp j(path_mapped _ _ _ _ M Visit)(Yg4r start x Bank)H Max Run W(Yi0t x(dec_clock x)bs tx msg fence first eq_refl Keys))as[End|Fail].
+exact End.
+contradiction.
Qed.
End QcKI.
Module QcKJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlF QbQn BBPc QbSH QcI QHZ QOA Ql9 Qe0 QbW QaF Qcp FrameIterationWork Qa4 Qao QbT QaG QbE Qah Qcm QbQl QVj Qbq QaR QQ QaH Qbz Qkr Qb6 Qac QhM Qai Qaz Qb5 QCR QJ QcKI Qjw QcKG Q4y QY QN QG Qap.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Lemma Yi10 input ctxt s0 k a u ev rec(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->w2n op=86 \/w2n op=87 \/w2n op=53 ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaC a ev rec ->Yae a ev ->evaluate(Yz,a)=(None,u) ->YdO a u ev rec/\Yae u ev.
Proof.
intros D start Site Fetch Byte M Fr Gap Live Buf Run.
assert(Entry:YHb a)by(exists ev,rec;exact(conj Fr(conj Gap(conj(proj1 Live)Buf)))).
assert(Both:YdO a u ev rec/\YHb u).
{ pose proof Fetch as F0;unfold w2w in Fetch.
destruct Byte as[Eq|[Eq|Eq]];rewrite Eq in Fetch.
- exact(conj(YfJo false a u ev rec Fetch M Fr Gap Live Run) (Yg56 false a u M Fetch Run Entry)).
- exact(conj(YfJo true a u ev rec Fetch M Fr Gap Live Run) (Yg56 true a u M Fetch Run Entry)).
- exact(conj(YfKn input ctxt s0 k a u ev rec D Site Fetch M Fr Gap Live Run) (Yg5H input ctxt s0 k a u op D Site F0 ltac:(rewrite Eq;right;now left)M Run Entry)). }
destruct Both as(B&p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact(conj B Out).
Qed.
Definition Yi11 {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x ->YfWe(dec_clock x)y j ->YbZ start y/\YoA bs tx msg fence first y.
Theorem Yi12 input ctxt s0 k lower head bs tx msg fence first Inv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Yi11 start head lower bs tx msg fence first Inv ->Yi0y start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.
intros Bad.
destruct(classic(YfWe(dec_clock x)y j))as[Rest|Small].
{ exact(Other x y j Past On Run Next Lx Ly Cut W Bank Keys Rest). }
assert(NC:~YbH(dec_clock x)y j)by(intro H;apply Small;now left).
destruct Bad as[C|(pc&b&Pc&Fetch&Check)];[contradiction|].
assert(Byte:w2n b=86 \/w2n b=87 \/w2n b=53).
{ destruct(classic(w2n b=86 \/w2n b=87 \/w2n b=53))as[Yes|N];[exact Yes|exfalso];apply Small;right;exists pc,b;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
split.
- refine(YgAT input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
exact(Yi10 input ctxt s0 k _ u ev rec b D Site Fetch Byte Ma Fr Gap Live Buf Call).
- pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
destruct(Qb6.Yfe x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(Yg4v _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(q&u&Q&Site&Call& ->)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(YaB YE Ybo mid)as(j' &J').
apply(YCr(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
set(a:=Ybj(YaX(dec_clock x))pc)in*.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeB x a ev rec eq_refl Live)as Entry.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(Yi10 input ctxt s0 k a u ev rec b D Site Fetch Byte Ma Fr Gap Entry Buf Call)as((End&Obs) &_).
pose proof(proj1 End)as(Et&Ct&_);pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi0t u(Yku(dec_clock x)u pc)bs tx msg fence first eq_refl _).
refine(Yi0m bs tx msg fence first a u ev rec tail root stack(conj E(conj Cur(YhF x a ev rec _ eq_refl Spill)))Nest Et Ct Obs _(Yi0t x a bs tx msg fence first eq_refl Keys)).
assert(Pr:Yfd a b).
{ left;right;right;right;destruct Byte as[J|[J|J]];[right;left;exists false|right;left;exists true|left];exact J. }
intros owns R;exists owns;split;[|auto].
exact(proj1(YfKp a u ev rec b bs tx msg fence first owns Pr Fetch Ma Fr(YcS a ev rec Entry)Gap(proj1 Entry)Call R)).
Qed.
End QcKJ.
Module QcKK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbQn QL8 Qzq QLW Qlz QbSH Qgw QcI QOA Ql9 Qe0 QbW QaF Qcp FrameIterationWork Qa4 Qao QbT Qam QaG Qah Qcm Qbq QaR QQ QaH Qbz Qb6 Qac QhM Qai Qaz QlQ QJ Qab QcKJ Qjw QcKG QY QN QG Qap QU3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition Yi13(b:word 8):=Yk4 b \/w2n b=64 \/w2n b=92.
Lemma Yi14 input ctxt s0 k lower head x y j pc(b:word 8)bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x -> ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->Yi13 b -> (forall a u,Yj a=Yj x ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) ->Yfm a u bs tx msg fence first) ->YbZ start y/\YoA bs tx msg fence first y.
Proof.
intros D start U P At Past On Run Cut W Bank Keys NC Pc Fetch Ar Pass.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Member:List.In(w2n b)YfSn).
{ destruct Ar as[[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]]|[->| ->]];unfold YfSn;cbn[List.In];tauto. }
assert(Watch:forall u ev rec,let a:=Ybj(YaX(dec_clock x))pc in reached QG.entry_call start Yz a ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaC a ev rec ->evaluate(Yz,a)=(None,u) ->YdO a u ev rec).
{ intros u ev rec a Caller M0 Fr Gap L Call.
destruct Member as[B|[B|Arith]].
- change(eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
exact(YfSV input ctxt s0 k _ u ev rec D Caller Fetch M0 Fr Gap L Call).
- change(eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
exact(YfKn input ctxt s0 k _ u ev rec D Caller Fetch M0 Fr Gap L Call).
- assert(C:Y2l(w2w b)=true)by(exact(proj1(forallb_forall _ _)arithmetic_bank_bytes(w2n b)Arith)).
exact(YU9 input ctxt s0 k _ u ev rec(w2w b)D Caller C Fetch M0 Fr Gap L Call). }
split.
- refine(YgAT input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
pose proof(Watch u ev rec Site Ma Fr Gap Live Call)as B.
split;[exact B|].
destruct(Yg5H input ctxt s0 k _ u b D Site Fetch Member Ma Call(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 Live)Buf))))))as(p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact Out.
- pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
destruct(Qb6.Yfe x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(Ykn _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
destruct(YlZ _ _ _(proj1 Mi)Run W)as[Finish|(q&u&byte&cost&Q&_&Call&_&End&_)];[contradiction|].
rewrite Pc in Q;injection Q as<-.
set(a:=Ybj(YaX(dec_clock x))pc)in*.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeB x a ev rec eq_refl Live)as Entry.
pose proof(YcS a ev rec Entry)as Small.
destruct(Watch u ev rec Site Mi Fr Gap Entry Call)as((Et&More) &Obs).
pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi0t u y bs tx msg fence first End _).
refine(Yi0m bs tx msg fence first a u ev rec tail root stack(conj E(conj Cur(YhF x a ev rec _ eq_refl Spill)))Nest(proj1 Et)(proj1(proj2 Et))Obs _(Yi0t x a bs tx msg fence first eq_refl Keys)).
exact(Pass a u eq_refl Site Fetch Call).
Qed.
Import HostMemory.
Definition Yi15 {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x -> (YbH(dec_clock x)y j \/exists pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\ Yq0(w2n b)=false/\w2n b<>86/\w2n b<>87/\w2n b<>53/\~Yi13 b) ->YbZ start y/\YoA bs tx msg fence first y.
Theorem Yi16 input ctxt s0 k lower head bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head -> (forall x a u(b:word 8),Live x ->Yi13 b ->Yj a=Yj x ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) ->Yfm a u bs tx msg fence first) ->Yi15 start head lower bs tx msg fence first Live ->Yi11 start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Pass Other x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbH(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc&b&Pc&Fetch&Bad&J&Ji&Data)];[contradiction|].
destruct(classic(Yi13 b))as[Ar|Not].
- exact(Yi14 input ctxt s0 k lower head x y j pc b bs tx msg fence first D U P At Past On Run Cut W Bank Keys NC Pc Fetch Ar(fun a u=>Pass x a u b Lx Ar)).
- apply Other;right;exists pc,b;tauto.
Qed.
End QcKK.
Module QcKL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbEB BBCopy QbSH Qgx Qb3 QcI QbQr Qaw Ql9 Qe0 QbW Qan QaF Qcp FrameIterationWork Qa4 Qao QbT Qam QaG QbE Qah Qcm QbQt QmA Qbq QaR QQ QbQs QaH QUw QWg QGv Qbz Qb6 QbQq Qac QhM Qai Qci Qaz QlQ QJ QcKK Qjw QcKG QY QaQ QN QG Qap QkE Qae Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Lemma Yi17 input ctxt s0 k a u v ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->Ynd a v ->eval a Yaq=Some(ValWord(n2w v)) ->evaluate(Yz,a)=(None,u) ->mapped a ->YZ a ->YaC a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->YdO a u ev rec/\Yae u ev.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap.
pose proof(YcS a ev rec L)as Lo.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy&Ready)|[->|[(rev& ->)|(Store&Check)]]]].
- exact(Yg5n input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap Lo L Buf Arena(YUk start a M(Yac guestAst _ s0 D)Site)Body).
- destruct(Yvx a ev Buf Arena(Ready ev E))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Copy as[->|[->|[->| ->]]].
+exact(Yg5h input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg5h input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg5e input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg5k input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap Lo L Buf Arena Lc Gc Gc2 Alc Rfc Body).
- pose proof(YfLc a u ev rec Fetch Ma Fr Gap L Buf Arena Body)as B.
split;[exact B|].
destruct(YfTa a u Ma Arena Fetch Body(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact Out.
- exact(Yg5X input ctxt s0 k a u rev ev rec D Site Fetch Ma Fr Gap L Buf Arena Body).
- destruct(Ye2V a ev rec Fr(proj1 L)Buf(Check ev E))as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Store as[->| ->].
+exact(YfMi true a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
+exact(YfMi false a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
Qed.
Lemma Yi18 input ctxt s0 k lower head x y j pc(b:word 8)bs tx msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x -> ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->Ynd(Ybj(YaX(dec_clock x))pc)(w2n b) ->w2n YG<=w2n bs ->Y7 x bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->YbZ start y/\YoA bs tx msg fence first y.
Proof.
intros D start U P At Past On Run Cut W Bank Keys NC Pc Fetch Test Sponge R Prefix.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
split.
- refine(YgAT input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
exact(Yi17 input ctxt s0 k _ u(w2n b)ev rec D M Site Test Fetch Call Ma Arena Live Buf Fr Gap).
- pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
destruct(Qb6.Yfe x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(Ykn _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
destruct(YlZ _ _ _(proj1 Mi)Run W)as[Finish|(q&u&byte&cost&Q&_&Call&_&End&_)];[contradiction|].
rewrite Pc in Q;injection Q as<-.
set(a:=Ybj(YaX(dec_clock x))pc)in*.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeB x a ev rec eq_refl Live)as Entry.
pose proof(YcS a ev rec Entry)as Small.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Arena:YZ a)by exact(Ymi start x Yb9 lower M(Yac _ _ _ D)U P eq_refl Visit ltac:(lia)).
destruct(proj1(Yi17 input ctxt s0 k a u(w2n b)ev rec D M Site Test Fetch Call Mi Arena Entry Buf Fr Gap))as((Et&More) &Obs).
pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi0t u y bs tx msg fence first End _).
refine(Yi0m bs tx msg fence first a u ev rec tail root stack(conj E(conj Cur(YhF x a ev rec _ eq_refl Spill)))Nest(proj1 Et)(proj1(proj2 Et))Obs _(Yi0t x a bs tx msg fence first eq_refl Keys)).
pose proof(Ya4 x a bs tx msg fence first eq_refl owns R)as Ra.
pose proof Ra as(hp&old&fresh&warm&Hp&Al&Max&_).
destruct(YgE3 input ctxt s0 k a u(w2n b)ev rec hp D Site Test(YUk start a M(Yac guestAst _ s0 D)Site)Mi Arena Entry Buf Fetch Fr Small Gap Hp Max Call)as(_&Ks&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
intros extra T;exists extra;split;[|auto].
refine(YfST a u bs tx msg fence first extra owns(w2n bs)T Ra Prefix(N.le_refl _)_ _ _ Dom Be _).
+apply Ks;cbn;tauto.
+apply Ks;cbn;tauto.
+apply Ks;cbn;tauto.
+intros h H addr Low Bound;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;apply Keep;lia.
Qed.
Import HostMemory.
Definition Yi19 {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x -> (YbH(dec_clock x)y j \/exists pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\ Yq0(w2n b)=false/\w2n b<>86/\w2n b<>87/\w2n b<>53/\~Yi13 b/\ ~Ynd(Ybj(YaX(dec_clock x))pc)(w2n b)) ->YbZ start y/\YoA bs tx msg fence first y.
Theorem Yi1A input ctxt s0 k lower head bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop) (owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) -> (forall x,Live x ->Y7 x bs tx msg fence first owns) ->Yi19 start head lower bs tx msg fence first Live ->Yi15 start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Sponge Prefix Tables Other x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbH(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc&b&Pc&Fetch&Bad&J&Ji&Data&Ar)];[contradiction|].
destruct(classic(Ynd(Ybj(YaX(dec_clock x))pc)(w2n b)))as[Test|Not].
- exact(Yi18 input ctxt s0 k lower head x y j pc b bs tx msg fence first owns D U P At Past On Run Cut W Bank Keys NC Pc Fetch Test Sponge(Tables x Lx)Prefix).
- apply Other;right;exists pc,b;tauto.
Qed.
End QcKL.
Module Q1W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlF QeU BBPc QbSH Qgx QN4 Qgw QcI Ql9 Qe0 QbW QaF Qcp FrameIterationWork Qa4 Qao QbT Qam QaG QbE Qah Qcm Qbq QaR QQ QaH Qbz Qkr Qb6 Qff Qac QhM Qai Qaz QCs Qb5 QCR QJ Qjw QcKG QcKL QY QN QbQo Q8V Qgp QG Qap Qwg.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Lemma payment_rejected {F}(a u:state 64 F)ev rec(b:word 8):YsF a b \/Yss a b ->eval a Yaq=Some(ValWord(w2w b)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaC a ev rec ->Yae a ev ->evaluate(Yz,a)=(None,u) ->YdO a u ev rec/\Yae u ev.
Proof.
intros[Early|Short]Fetch M Fr Gap L Buf Call.
- exact(conj(YfeR a u ev rec b Early Fetch M Fr Gap L Call) (YfeS a u ev rec b Early Fetch M Fr Gap L Buf Call)).
- pose proof Short as(other&Active&Test).
pose proof(proj1(proj1 L))as Ev;unfold YF in Active,Ev;rewrite Ev in Active;injection Active as<-.
pose proof(Yg2L a u ev rec b M Fr Gap L Test Fetch Call)as B.
split;[exact B|].
destruct(Yg5K a u b M Short Fetch Call(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact Out.
Qed.
Lemma Yi1B(b:word 8):Yq0(w2n b)=false ->w2n b<>86 ->w2n b<>87 ->w2n b<>53 ->~Yeqw b.
Proof.
intros Bad J Ji Data.
unfold Yq0,YdC0,YdBG in Bad.
repeat rewrite orb_false_iff in Bad.
repeat rewrite N.eqb_neq in Bad.
destruct Bad as((Ex&Sw) &NotSwap&Push&Effect).
intros[C|[P|[S|[D|[([] &Jump)|([] &X)]]]]].
- change(Yxy YcP 3(w2w b)=false)in Effect;congruence.
- apply andb_false_iff in Push;destruct Push as[H|H];apply N.leb_gt in H;lia.
- apply andb_false_iff in NotSwap;destruct NotSwap as[H|H];apply N.leb_gt in H;lia.
- contradiction.
- exact(Ji Jump).
- exact(J Jump).
- exact(Sw X).
- exact(Ex X).
Qed.
Import HostMemory.
Definition Yi1C {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x -> (YbH(dec_clock x)y j \/exists pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\ let a:=Ybj(YaX(dec_clock x))pc in ~Yfd a b/\YgE5 a(w2n b) /\~Ynd a(w2n b) /\ reached driver head Yz a/\ exists u,evaluate(Yz,a)=(None,u) /\y=Yku(dec_clock x)u pc) ->YbZ start y/\YoA bs tx msg fence first y.
Theorem Yi1D input ctxt s0 k lower head bs tx msg fence first Inv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Yi1C start head lower bs tx msg fence first Inv ->Yi19 start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.
intros Cases;specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbH(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc&b&Pc&Fetch&Bad&J&Ji&Data&Ar&Read)];[contradiction|].
set(a:=Ybj(YaX(dec_clock x))pc)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Ycl head x Past)as Visit.
destruct(Qb6.Yfe x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Inside))as Mi.
destruct(Yg4v _ head(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(q&u&Q&Site&Call&End)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(YaB YE Ybo mid)as(j' &J').
apply(YCr(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
destruct(classic(YsF a b \/Yss a b))as[Reject|OK].
2:{ assert(No:~Yfd a b)by(intros[Price|R];[exact(Yi1B b Bad J Ji Data Price)|contradiction]).
pose proof(YgBG a b(fun H=>Ar(or_introl H)) (fun H=>Ar(or_intror(or_introl H))) (fun H=>Ar(or_intror(or_intror H)))No)as K.
apply Other;right;exists pc,b.
exact(conj Pc(conj Fetch(conj No(conj(YgE6 a _ Read K)(conj Read(conj Site(ex_intro _ u(conj Call End)))))))). }
split.
- refine(YgAT input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros v Here E Ma Arena ev rec Live Buf Fr Gap.
exact(payment_rejected a v ev rec b Reject Fetch Ma Fr Gap Live Buf E).
- subst y.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeB x a ev rec eq_refl Live)as Entry.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Site))as Ma.
destruct(payment_rejected a u ev rec b Reject Fetch Ma Fr Gap Entry Buf Call)as((End&Obs) &_).
pose proof(proj1 End)as(Et&Ct&_);pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi0t u(Yku(dec_clock x)u pc)bs tx msg fence first eq_refl _).
refine(Yi0m bs tx msg fence first a u ev rec tail root stack(conj E(conj Cur(YhF x a ev rec _ eq_refl Spill)))Nest Et Ct Obs _(Yi0t x a bs tx msg fence first eq_refl Keys)).
assert(Pr:Yfd a b)by(now right).
intros owns R;exists owns;split;[|auto].
exact(proj1(YfKp a u ev rec b bs tx msg fence first owns Pr Fetch Ma Fr(YcS a ev rec Entry)Gap(proj1 Entry)Call R)).
Qed.
End Q1W.
Module Qpr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qgx QeO QcI QaF Qcp FrameIterationWork Qa4 QbT Qam Qbq QaR QaH Qkr Qaz Qb5 QJ Qab Qlr Qjw Qha QN Qap Qa3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition payment_history {F}(Live:state 64 F->Prop)head x:=Live x/\live_history Live head x.
Lemma Yi1E {F}(Live:state 64 F->Prop)head x:live_history Live head x ->live_history(payment_history Live head)head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- refine(history_next _ _ a b IH Past On Run(conj La H)_).
intros More;exact(conj(Lb More)(history_next _ _ a b H Past On Run La Lb)).
Qed.
Definition Yi1F {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x -> (YbH(dec_clock x)y j \/exists pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\ let a:=Ybj(YaX(dec_clock x))pc in ~Yfd a b/\List.In(w2n b)YfS/\~Ynd a(w2n b) /\ reached driver head Yz a/\ exists u,evaluate(Yz,a)=(None,u) /\y=Yku(dec_clock x)u pc) ->YbZ start y/\YoA bs tx msg fence first y.
End Qpr.
Module QcKM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbIT QbIO QbIC QbFL QbID QbFM QbIP QT Qa2 Qe0 FirstDirectRows Qw6 Qao QEK QbO2 QgY QaU QrD Qkg QdH QQ Qa9 QfP QhN QdK QJ QN SiteTracker Qay Qby Qad.
Import Qac Qte Qaa QZ Qbc QbNi Qdu QfM Qkj Qaj Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Import ListNotations.
Local Example warm_globals:forallb(fun k=>call_global_check k(enabled(YGC k))(Yh guestFn_warm_storage_key))frame_keys=true.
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
Import Qaq Ql9 QcJb QcJp QcJy QRh.
Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YfV,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition Yi1G {F}(h:state 64 F)(rec:word 64)bs pl rows n bo arr tx log builder msg fence first ev:=forall site x args b ls rt z v,lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->sinv bs pl rows n bo arr tx log builder msg fence first ev x ->YdO h x ev rec ->Yhzc(set_locals ls(dec_clock x))msg.
Theorem Yi1H {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->YQ4 h rec bs pl rows n bo arr tx log builder msg fence first ev ->Yi1G h rec bs pl rows n bo arr tx log builder msg fence first ev ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->qbb h ev rec t/\Yl t msg 32=Yl h msg 32.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames World Live Run Good.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YD bs)+52<=scratchStart)by(destruct Order;lia).
assert(Off:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Low:w2n(msg+n2w 32)%w+8<=scratchStart)by lia.
set(Q:=fun y:state 64 F=>qbb h ev rec y/\Yl y msg 32=Yl h msg 32).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y _ Eq _ _(B&Ptr);split;[exact(Yqf h x y ev rec Eq B)|unfold Yl;rewrite(f_equal(@fst _ _)Eq:memory y=memory x);exact Ptr]).
refine(Y3j(Yh guestFn_op_sload)h Q Move YhyP _ M YhyQ r t(conj Live eq_refl)Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold YhyP in Ch;apply orb_true_iff in Ch as[Other|Ch].
{ apply orb_true_iff in Other as[Stack|Read].
- apply Yug;intros x b ls rt o z At(W&Ptr)En Body Flow.
split;[exact(YXD _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At W En Body Flow)|].
destruct(YWE x ev rec _ Fr Gap(proj1(proj1 W))Low)as(Clear&_&Sx).
exact(eq_trans(proj2(proj2(YDD _ h ev rec _ _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Sx En Body Flow)))Ptr).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (Yb3 5 f Read vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W). }
unfold YhyO in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W&Keep)En Body Flow.
pose proof(YcS x ev rec(proj1(proj1 W)))as Floor.
destruct(Yxk guestFn_op_sload h x z site args b ls rt o kb ltac:(unfold YGM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
split;[|rewrite<-Keep;apply Words;right;lia].
refine(YDt h x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W&Keep)En Body Flow.
pose proof(YcS x ev rec(proj1(proj1 W)))as Floor.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeZ f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YJ2)as ->.
pose proof(All _ _(Yaa _ _ _ _ At))as K.
destruct(YLP(set_locals ls(dec_clock x))z v(YD bs)C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
split;[|rewrite<-Keep;apply Words;right;destruct Order;lia].
refine(YDt h x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+destruct(Yfgh h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(Yhb x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Yw2)as ->.
split.
2:{ exact(eq_trans(YhzH(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first ev v Mx Fr E K Links Order R' Body)Keep). }
refine(YDt h x z ev rec Fr Gap _ _(proj1 W)(proj2 W)).
-- intros k In;exact(YbN k _(@YnJ F k)_(proj1(forallb_forall _ _)warm_globals k In) (set_locals ls(dec_clock x))z _ C Body).
-- intros addr A;exact(YfYj(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx R' E Fr Links K Order Body addr(N.le_trans _ _ _ Floor A)).
*pose proof(Frames site x args b ls rt z v At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(World site x args b ls rt z v At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as Wsite.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(Yffj(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
split.
2:{ exact(eq_trans(Yhzd(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first v Mx R' K Order Wsite Body)Keep). }
refine(YDt h x z ev rec Fr Gap _ _(proj1 W)(proj2 W)).
-- exact(Yfgq(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YfYn(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v Mx R' K Order(YcS x ev rec(proj1(proj1 W))) (Yfft(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)Mx R' K Order(YcS x ev rec(proj1(proj1 W)))H)Body).
Qed.
End QcKM.
Module QcKN.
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
Import QgR QZ QT Qag Qh2 Qe0 QbW Qan QaF Qao QaG QbE Qah Qa7 Qzy Qzm Qkg Qte QcJn QdH QQ Qac Qdh QJ Qab Qaj QRh QcKM QRY QY QN QG Qay Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydx Yz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi1I input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YaC s ev rec ->Yae s ev ->YH ev ->w2n rec+104<=w2n ev ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n bs ->storage_read_frames s ev rec ->(forall h,reached Yz s(Yh guestFn_op_sload)h ->Yj h=Yj s ->Yi1G h rec bs pl rows n bo arr tx log builder msg fence first ev) ->Yl t msg 32=Yl s msg 32.
Proof.
intros D start Site Fetch Run St Buf Fr Gap(e&rr&a&b&_&_&_& (E0&_) &L)Sponge Frames World.
pose proof St as((A0&_) &_).
unfold YF in E0,A0;rewrite A0 in E0;injection E0 as<-.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(Yhyw s msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 L)Sponge). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YWE s ev rec _ Fr Gap St Below)as(_&Hand&_).
refine(YXx Yz s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap(YcS s ev rec St)Hand _ Run).
intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:qbb s ev rec h)by exact(YhJ s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf)).
pose proof(YnM s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
assert(All:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u A;pose proof(reached_trans _ _ _ _ _ _ At A)as R.
destruct(Yk2 input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(KeyH:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key. }
pose proof(Yi1H h z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mh Rh(proj1(proj1(proj1(proj1 Live))))Fr Gap KeyH ltac:(change sourceBase with 2701131776 in Lo;lia)Space All Order(Frames h At E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh) (World h At E) (conj(conj(proj1(proj1 Live))(fun addr _=>eq_refl))(proj2 Live))Body Flow)as(((Stack&Obs) &Bz) &Slot).
refine(YZm z ev rec _ _ Below Stack _).
unfold Yl in Slot;rewrite(f_equal memory E:memory h=memory s)in Slot.
exact Slot.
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
Import Q0s Qjo QbIN QbIO QbTq QbFM QT Qh2 QCP QsT QbW QaF Qao Qah Qzy Qzm QgY QdH QQ Qac Qai Q6U Qaq QJ Qab Qaj QcKM QcK0 QY QaK QN Qau SiteTracker QG Qae Qct.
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
Definition Yi1J {F}(s:state 64 F)msg:=forall hp ws item,Yb0 s hp ws item ->w2n ws<=w2n msg/\Yav(Yhzh msg)item.
Theorem Yi1K input ctxt s0 k lower sys ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->YaC sys ev rec ->YH ev ->Y3Y start sys ev rec ->Yi1J(Yj sys)msg ->forall h,reached Yz sys(Yh guestFn_op_sload)h ->Yj h=Yj sys ->forall bs pl rows n bo arr tx log builder fence first,Yam h bs pl rows n bo arr tx log builder msg fence first ->Yi1G h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start Site U P Cut St Fr(bs&pl&rows&n&bo&arr&tx&log&builder&other&fence&first&a&b&L&Head)Gap h At E b1 p1 r1 n1 o1 a1 t1 l1 g1 f1 i1 R1 site x args bd ls rt z v Lex Call En Run _ _.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yh8 input ctxt s0 k sys D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YnM sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Yk2 input ctxt s0 k sys _ _ D Site At)as(block&B&Sk).
rewrite(Yw5 sys h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals sys)by exact(f_equal(@globals _ _)E).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ydb _ _ _ _(proj1 Mh)Lex)as C.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YfV,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(Yh guestFn_op_sload)h YfV(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yaa _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->]; [eapply called_run|eapply bound_run];exact En. }
refine(Yhzl input ctxt s0 k lower sys _ msg D Site(reached_trans _ _ _ _ _ _ At Enter)U P Cut _).
intros y Inside.
pose proof(reached_trans _ _ _ _ _ _ Enter(Yaa _ _ _ _ Inside))as ToY.
destruct R1 as(h0&_&_&_&Ptr&_&Bound&_&_&_&Size0&First0&_).
destruct(YgH8 h y h0(proj1 Mh)Ptr Bound ToY)as(top&Htop&Grow&Max).
destruct(Head kb Key)as(ws&item&Work&_&Prefix).
destruct(proj1 Prefix)as(oldhp&_&_&_&_&Ready0).
destruct(Gap oldhp ws item Ready0)as(Low&Sep).
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
rewrite<-E in Prefix.
pose proof(YfZ2(Yj h)h ws item kb bs pl rows n bo arr tx log builder other fence first Prefix ltac:(lia)Space Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YVF h bs pl rows n bo arr tx log builder other fence first ev kb a b Rh ltac:(lia)Space)as Ready.
destruct(QbIN.Yfgg h bs pl rows n bo arr tx log builder other fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))Kb ltac:(lia)Space Sk Order Ready x site(strlit "get_storage")args Lex Call(or_intror eq_refl))as((_&_& (_&Skx) &_) &Out).
pose proof(proj1(proj2 Input))as Apart.
pose proof(YfYy x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder other fence first(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Layout.
destruct(YfYz(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder other fence first Ycu[Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter)Apart Layout Skx Order Inside(conj eq_refl eq_refl))as(last&Heap&_&Limit&_&Cache).
unfold Yn in Htop,Heap;rewrite Htop in Heap;injection Heap as<-.
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj Low(conj _ Sep))))));lia.
Qed.
Import QZ Qan QcJo QcKN QbE QgR.
Theorem Yi1L input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YaC s ev rec ->Yae s ev ->YH ev ->w2n rec+104<=w2n ev ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->Y3Y start s ev rec ->Yi1J(Yj s)msg ->Yl t msg 32=Yl s msg 32.
Proof.
intros D start Site Fetch Run St Buf Fr Gap Warm Sponge U P Time Head Apart.
pose proof(YhzD input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
refine(Yi1I input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first D Site Fetch Run St Buf Fr Gap Warm Sponge(YhzC input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)_).
intros h At E.
refine(Yi1K input ctxt s0 k lower s ev rec msg D Site U P _ St Fr Head Apart h At E bs pl rows n bo arr tx log builder fence first _).
- rewrite Run;exact Time.
- destruct Warm as(e&r&aa&ak&_&_&_&_&L).
exact(proj1(YnM s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)).
Qed.
End QcKO.
Module QcKP.
Import Q4B.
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
Import QZ QT QU Qf6 QbW QaF Qaa Qao QaU Qfs QQ Qbd Qaz QJ Qab Qaj QgH QN QKi Qap QfN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem Yi1M {F}(s t:state 64 F)ev rec l op name body: (exists n,Yge(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->FLOOKUP Yi name=Some([], (body,One)) ->eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall h y o,reached Yz s(body)h ->Yj h=Yj s ->evaluate(body,h)=(o,y) ->Yah o ->placeP y ev rec l) ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Route Fn Fetch M Fr Gap WW Call.
pose proof(YiG _ s s t(n2w op)(proj1 M)(reached_root Yz s)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Action:forall z r,evaluate(dispatcher,YaY s(n2w op))=(r,z) ->Yah r ->placeP z ev rec l).
{ intros z r Run Fl.
assert(Done:forall h t' o,reached Yz s(body)h ->Yj h=Yj s ->evaluate(body,h)=(o,t') ->Yj z=Yj t' ->QaU.Yah o ->placeP z ev rec l).
{ intros h t' o At En Exec End Flow.
exact(placeP_data t' z ev rec l(f_equal(@Yx _)End) (WW h t' o At En Exec Flow)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YAR _ s(YaY s(n2w op))z op _ _ rv Route Fn(proj1 M)Hop DL Run)as(h&t' &value&At&En&Exec&End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YAQ _ s(YaY s(n2w op))z op _ _ exn Route Fn(proj1 M)Hop DL Run)as(h&t' &At&En&Exec&End).
exact(Done h t' _ At En Exec End eq_refl).
}
set(en:=YaY s(n2w op)).
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t(n2w op)kk(proj1 M)Fetch Call W)as(z&j&Cost& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeB u t ev rec(f_equal(@Yx _)End)(Y93 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Theorem Yi1N {F}(s t:state 64 F)ev rec l op:List.In op YCg ->eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall h y o,reached Yz s(Yh(YuQ op))h ->Yj h=Yj s ->evaluate(Yh(YuQ op),h)=(o,y) ->Yah o ->placeP y ev rec l) ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Byte.
exact(Yi1M s t ev rec l op(YfZJ op) (Yh(YuQ op)) (YG7 op Byte)(YG6 op Byte)).
Qed.
End QcKP.
Module QcKQ.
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
Import Qlz QIP QbYa Qc7z QbYp Qc8S QT Qag Qh2 QsT QcJo Qgz Qe0 QdU QaF Qao QbE Qah Qa7 Qzy Qzm QaU Qfs Qkg Qte QcJn QcJb QdH QQ QbM Qbz QwD Qac Qai Qdh Qaq QJ Qab Qaj QcJf QRh QcKP QRY QeC Qma QY QN Qat SiteTracker QG Qkj Qay Qby.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydx Yz=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yi1O(s:S)lower bs tx msg fence first ev rec tail:=let sel:=fun b len=>exists p r,List.In(p,r)((ev,rec)::tail) /\YeO s p b len in let Pass:=fun x y=>YlP x y bs tx msg fence first sel in forall g,reached Yz s(Yh guestFn_op_sload)g ->Yj g=Yj s ->forall x z site args body ls rt v,lreach(Yh guestFn_op_sload)g site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->qbb g ev rec x ->Pass g x ->YhyZ x z bs tx msg fence first sel.
Theorem Yi1P input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->Y3Y start s ev rec ->nested_frames root stack((ev,rec)::tail) ->Yae s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yfm s t bs tx msg fence first ->Yi1O s lower bs tx msg fence first ev rec tail ->xinv ev rec tail l t/\Yei s t ev rec/\ (forall p,Yev s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Head Nest Buf C Move Get.
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YhzD input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(YhzC input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached Yz s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u R.
destruct(Yk2 input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
destruct(YhzA input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site Fetch Run St Buf Fr Gap L Frames)as(((_&Obs) &_) &_).
set(sel:=fun base len=>exists p r,List.In(p,r)((ev,rec)::tail) /\YeO s p base len).
set(I:=fun x:S=>placeP x ev rec l/\ forall p,YmS ev rec p ->w2n rec<=w2n p ->cellP s ev rec p(memory s p) ->cellP x ev rec p(memory s p)).
assert(Handler:forall g y r,reached Yz s(Yh guestFn_op_sload)g ->Yj g=Yj s ->evaluate(Yh guestFn_op_sload,g)=(r,y) ->Yah r ->YhyZ g y bs tx msg fence first sel/\I y).
{ intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(YnM s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(YhJ s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg&_) &Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yh guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(intros p u At;exact(Sk p u(reached_trans _ _ _ _ _ _ Hit At))).
split.
{ refine(Yhya sel g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)_ Q Act Flow).
intros x z site args body ls rt v Lex Call En Body.
refine(Get g Hit E x z site args body ls rt v Lex Call En Body _).
assert(Enter:reached(Yh guestFn_op_sload)g body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yaa _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->]; [eapply called_run|eapply bound_run];exact En. }
exact(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit Enter)Run Body)). }
refine(proj2(YhyU I g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)_ _ _ _ Q Act Flow)).
- intros x z Eq(B&W);split;[exact(placeP_data x z ev rec l Eq B)|].
intros p Cl Hi Cell;exact(cellP_data x z ev rec p _ Eq(W p Cl Hi Cell)).
- intros site f args Stack Here x body ls rt o z At(Banks&B&W)En Body Good.
split;[exact(YXD _ g g ev rec site f args Mg Fr Gap Stack Here x body ls rt o z At Banks En Body Good)|].
split;[exact(Y6k _ g ev rec l Mg Fr Gap site f args Stack Here x body ls rt o z At B En Body Good)|].
intros p Cl Hi Cell;exact(YDD _ g ev rec p _ Mg Fr Gap Cl site f args Stack Here x body ls rt o z At(W p Cl Hi Cell)En Body Good).
- intros x z Banks(B&W)Keys Words.
split;[exact(proj1(YhYh x z ev rec l Fr Gap(conj B(proj2 Banks))Keys Words))|].
intros p Cl Hi Cell;exact(YgRS x z ev rec p _ Fr Gap Hi(W p Cl Hi Cell)Keys Words).
- split;[exact(placeP_data s g ev rec l(f_equal(@Yx _)E)(conj St Place))|].
intros p _ _ Cell;exact(cellP_data s g ev rec p _(f_equal(@Yx _)E)Cell). }
pose proof(Yi1N s t ev rec l 84 ltac:(cbn;tauto)Fetch Ms Fr Gap(fun g y r Hit E Act Flow=>proj1(proj2(Handler g y r Hit E Act Flow)))Run)as Post.
pose proof(YcS s ev rec St)as Low.
assert(Keep:forall p,Yev s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YFC s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear&Hand&_&Above&Live).
refine(YXx Yz s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap Low Hand _ Run).
intros g y r Hit E Act Flow;exact(proj2(proj2(Handler g y r Hit E Act Flow))addr Clear Above Live). }
assert(Heap:forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,YeO s p base len ->forall addr,YC base len addr ->memory t addr=memory s addr).
{ intros p rr Member base len Seg addr Cell.
destruct C as(owns&Rt&All).
destruct(All p rr Member base len Seg)as(Own&Floor).
assert(Below:w2n addr+8<=scratchStart).
{ destruct Rt as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as End.
change(w2n top<=scratchStart)in Bound;unfold YC in Cell;lia. }
destruct(YWE s ev rec addr Fr Gap St Below)as(_&Hand&_).
refine(YXx Yz s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap Low Hand _ Run).
intros g y r Hit E Act Flow.
destruct(Handler g y r Hit E Act Flow)as(Pass& (Sy&_) &_).
refine(YZm y ev rec addr _ Below Sy _).
destruct(Ypp s g bs tx msg fence first sel E owns Rt)as(Rg&Frame).
rewrite(Pass owns Rg base len addr Own(ex_intro _ p(ex_intro _ rr(conj Member Seg)))Floor Cell).
exact(Frame base len addr Own(ex_intro _ p(ex_intro _ rr(conj Member Seg)))Floor Cell). }
pose proof(YhY3 s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp X C Move Heap Post Obs Keep)as(New&_).
exact(conj New(conj Obs Keep)).
Qed.
End QcKQ.
Module QcKR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q0s Qjo Qb3 QbIN QoP QbIO QbTq QbFM QT Qh2 QCP QbW FirstDirectRows QaF Qao Qah Qzy Qzm QgY QdH QQ Qac Qai Q6U Qaq QJ Qab Qaj QcKO QcJf QcKQ QcJy QcK0 QeC Qma QY QN Qau SiteTracker QG Qae Qct.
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
Definition Yi1Q {F}(s:state 64 F)(frames:list(word 64*word 64)) :=forall hp ws item,Yb0(Yj s)hp ws item ->Yav(fun base len=>exists p r,List.In(p,r)frames/\YeO s p base len)item.
Theorem Yi1R input ctxt s0 k lower sys ev rec tail bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->YaC sys ev rec ->YH ev ->Ydh sys bs pl rows n bo arr tx log builder msg fence first ev a b ->YO2 start(Yj sys)bs pl rows n bo arr tx log builder msg fence first ->Yi1J(Yj sys)msg ->Ycx sys bs tx msg fence first((ev,rec)::tail) ->Yi1Q sys((ev,rec)::tail) ->Yi1O sys lower bs tx msg fence first ev rec tail.
Proof.
intros D start Site U P Cut St Fr L Head Gap(owns&R0&All)Disjoint. unfold Yi1O. intros h At E x z site args bd ls rt v Lex Call En Run _ _ _. unfold YhyZ. intros X RX base len watch Own Pick High Cell.
pose proof Pick as(p&r&Member&Seg).
destruct(All p r Member base len Seg)as(Old&_).
pose proof R0 as(h0&_&_&_&Ptr&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Old)as(_&SizeB&TopB).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yh8 input ctxt s0 k sys D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YnM sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Yk2 input ctxt s0 k sys _ _ D Site At)as(block&B&Sk).
rewrite(Yw5 sys h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals sys)by exact(f_equal(@globals _ _)E).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ydb _ _ _ _(proj1 Mh)Lex)as C.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YfV,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(Yh guestFn_op_sload)h YfV(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yaa _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->]; [eapply called_run|eapply bound_run];exact En. }
destruct(Head kb Key)as(ws&item&Work&_&Prefix).
destruct(proj1 Prefix)as(oldhp&_&_&_&_&Ready0).
destruct(Gap oldhp ws item Ready0)as(Low&_).
pose proof(Disjoint oldhp ws item Ready0)as Sep.
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
rewrite<-E in Prefix.
pose proof(YfZ2(Yj h)h ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix ltac:(lia)Space Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YVF h bs pl rows n bo arr tx log builder msg fence first ev kb a b Rh ltac:(lia)Space)as Ready.
destruct(QbIN.Yfgg h bs pl rows n bo arr tx log builder msg fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))Kb ltac:(lia)Space Sk Order Ready x site(strlit "get_storage")args Lex Call(or_intror eq_refl))as((Mx&Rx& (_&Skx) &_) &Out).
pose proof(Yhb x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
refine(Yhze(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first watch v Mx Rx' Skx Order ltac:(lia)_ _ Run).
- exists X,base,len;exact(conj(Ya4 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl X RX) (conj Own(conj High Cell))).
- refine(dispatch_world_word input ctxt s0 k lower sys _ base len watch D Site(reached_trans _ _ _ _ _ _ At Enter)U P Cut _).
intros y Inside.
pose proof(reached_trans _ _ _ _ _ _ Enter(Yaa _ _ _ _ Inside))as ToY.
assert(Ph:Yn h h0)by(unfold Yn;rewrite G;exact Ptr).
destruct(YgH8 h y h0(proj1 Mh)Ph Bound ToY)as(top&Htop&Grow&Max).
pose proof(proj1(proj2 Input))as Apart.
pose proof(YfYy x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder msg fence first(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Layout.
destruct(YfYz(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder msg fence first Ycu[Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter)Apart Layout Skx Order Inside(conj eq_refl eq_refl))as(last&Heap&_&Limit&_&Cache).
unfold Yn in Htop,Heap;rewrite Htop in Heap;injection Heap as<-.
split;[exact Cell|];split;[exact SizeB|].
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj _(conj _ _))))));try lia.
intros u m c l(-> & ->)Hit;exact(Sep base len c l Pick Hit).
Qed.
Import Qa4 Qbq QaR QbN Qer.
Definition Yi1S {F}(start head:state 64 F)lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 F->Prop):=forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<=clock x ->Live x ->forall a u,Yj a=Yj x ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->forall ev rec tail,YaH x ev rec tail ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yko a bs pl rows n bo arr tx log builder msg fence first/\Yi1Q a((ev,rec)::tail).
End QcKR.
Module QcKS.
Import QtS Qn9 QcJv QaQ Qau Qat.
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
Import QjI QbZE QgL QbZl Qba0 QZ Qan Qvx Qao Qm2 QaE QQ QbM QJ Qeh Qab QcK8 QaK SiteTracker Qad QT QU Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst.
  Definition Yi1T {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb watch:=exists X base len prior address lo items,Y7 s bs tx msg fence first X/\X base len/\w2n msg+176<=w2n base/\YC base len watch/\ (forall q,List.In q items ->Yav X q) /\ YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Definition Yi1U {F} lower(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first target kb:=Yam s bs pl rows n bo arr tx log builder msg fence first/\ Yb2 s bs tx/\ (exists prior address lo items,YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items) /\ forall account after v,reached(Yh guestFn_set_storage)s(Yh guestFn_get_account_optional)account ->Yj account=Yj s ->Ya account(strlit "addr")target ->evaluate(Yh guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->lower<=clock after ->forall prior address lo items,YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->YbL after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Theorem Yi1V {F}(h x:state 64 F)ev cm target kb site args p ls rt v z lower bs pl rows n bo arr tx log builder msg fence first:let s:=set_locals ls(dec_clock x)in mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (YcG bs target \/Ycj s bs tx msg fence first target) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yi1U lower s bs pl rows n bo arr tx log builder msg fence first target kb ->Yi0G s msg/\ (forall watch,Yi1T s bs pl rows n bo arr tx log builder msg fence first kb watch ->YhzP s msg watch).
Proof.
intros s Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Query Run Time(Tables&Ix&Initial&Post).
destruct(YS4 h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)as(Body&Addr&Key);subst p.
assert(ModeKey:(Ycj s bs tx msg fence first target/\Yb2 s bs tx) \/ (account_key_phase true s tx target/\Yfn s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qgo.Yem s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(Ygr s bs tx target Ix Mode)as(T&Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
split.
- exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,target,kb.
refine(conj Tables(conj Low(conj B(conj L(conj Addr(conj Key(conj ModeKey _))))))).
intros account after rv Reach Same Arg Read.
destruct Initial as(prior&address&lo&items&Rows).
exists prior,address,lo,items.
exact(Post account after rv Reach Same Arg Read(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Reach Run Read))prior address lo items Rows).
- intros watch(X&base&len&prior&address&lo&items&RT&Own&High&CellW&Away&Rows).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,target,kb,X,base,len.
refine(conj RT(conj Own(conj High(conj CellW _)))).
refine(conj Tables(conj Low(conj B(conj L(conj Addr(conj Key(conj ModeKey _))))))).
intros account after rv Reach Same Arg Read.
exists prior,address,lo,items;refine(conj Away _).
exact(Post account after rv Reach Same Arg Read(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Reach Run Read))prior address lo items Rows).
Qed.
End QcKS.
Module QcKT.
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
Import QjI QbZE QgL QbUQ Qb3 QbcO QFj Qh1 QT Qan Qvx Qm2 QaE Qgo Qai Qaq QJ Qeh QcKS QY SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst.
  Theorem Yi1W input ctxt s0 k lower s bs pl rows n bo arr tx log builder msg fence first target kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_set_storage)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (YcG bs target \/Ycj s bs tx msg fence first target) ->Yb2 s bs tx -> (exists prior address lo items,YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items) ->Yi1U lower s bs pl rows n bo arr tx log builder msg fence first target kb.
Proof.
intros D start Site U P Low B L Query Ix Initial.
pose proof Initial as(p0&a0&l0&i0&Rows).
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
refine(conj Tables(conj Ix(conj Initial _))).
clear Rows.
intros account after v At Entry Arg Run Time prior address lo items Rows.
pose proof(YcX s account bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Entry Rows)as Ra.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Hit.
pose proof(Yd1 s account bs tx Entry Ix)as Ia.
destruct Query as[Sep|Created].
- assert(Mode:Qgo.Yem account bs tx target).
{ destruct Sep as[Early|High];[|now left].
pose proof Ra as(_& (_&_&_&_&_&Ta&_) &_).
exact(transfer_low_key account bs pl rows n bo arr tx log builder msg fence first target Ta Ia Early). }
destruct(Ygr account bs tx target Ia Mode)as(T&Bl).
exact(YgI3 input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log kb address builder msg fence first lo items D Hit U P Run Time Low B L target T Bl Arg Ra).
- pose proof(Yci s account bs tx msg fence first target(Ya4 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YlY account bs tx msg fence first target Ca Ia)as(T&Bl).
exact(YgYt input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log kb address builder msg fence first lo items D Hit U P Run Time Low B L target T Bl Arg Ra).
Qed.
Definition Yi1X {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb:=Yb2 x bs tx/\ exists prior address lo items,YbL x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Theorem Yi1Y input ctxt s0 k lower h site x args body ls rt bs pl rows n bo arr tx log builder msg fence first target kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args body ls rt ->body=Yh guestFn_set_storage -> (YcG bs target \/Ycj x bs tx msg fence first target) ->Yi1X x bs pl rows n bo arr tx log builder msg fence first kb ->let en:=set_locals ls(dec_clock x)in(YcG bs target \/Ycj en bs tx msg fence first target) /\ Yi1U lower en bs pl rows n bo arr tx log builder msg fence first target kb.
Proof.
intros D start Site U P Low B L Lex Here En ->Q(Ix&prior&address&lo&items&Rows)en.
assert(Query:YcG bs target \/Ycj en bs tx msg fence first target).
{ destruct Q as[A|A];[now left|right].
exact(Yci x en bs tx msg fence first target(Ya4 x en bs tx msg fence first eq_refl)A). }
split;[exact Query|].
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Here En)as Visit.
refine(Yi1W input ctxt s0 k lower en bs pl rows n bo arr tx log builder msg fence first target kb D(QY.reached_trans _ _ _ _ _ _ Site Visit)U P Low B L Query(Yd1 x en bs tx eq_refl Ix)_).
exists prior,address,lo,items.
exact(YcX x en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L eq_refl Rows).
Qed.
End QcKT.
Module QcKU.
Import Qau.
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
Import QgL Qb3 QT Qvx Qm2 QaE QJ Qeh SiteTracker.
Import Qas QbUr Qbh8 QbNk QNq QbNg Qa9 Qbb Qay Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
  Definition row_guard:=word 64 ->list table_instance ->Prop.
Definition Yi1Z {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb(Gd:row_guard) :=Yb2 x bs tx/\ exists prior address lo items,Gd address items/\ YbL x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Definition Yi1a(F:Type):= ((state 64 F*word 64) *row_guard)%type.
Definition Yi1b {F}(x:state 64 F)bs tx msg fence first(origin:Yi1a F):=Ycb(fst(fst origin))x bs tx msg fence first/\ (YcG bs(snd(fst origin)) \/Ycj x bs tx msg fence first(snd(fst origin))).
Lemma Yi1c {F}(x y:state 64 F)bs tx msg fence first origin:Ycb x y bs tx msg fence first ->Yi1b x bs tx msg fence first origin ->Yi1b y bs tx msg fence first origin.
Proof.
intros Pass(Before&Key).
split;[exact(Yfc _ _ _ _ _ _ _ _ Before Pass)|].
destruct Key as[Old|New];[now left|right].
exact(Yci x y bs tx msg fence first _ Pass New).
Qed.
Section Step.
Context {F:Type}(bs pl rows:word 64)(n:word 64)(bo arr tx log:word 64) (builder:Qas.builder_region)(msg fence first kb:word 64)(origin:Yi1a F).
Local Abbreviation Input:=(fun x:state 64 F=>Yi1Z x bs pl rows n bo arr tx log builder msg fence first kb(snd origin)).
Local Abbreviation Mode:=(fun x:state 64 F=>Yi1b x bs tx msg fence first origin).
Lemma Yi1d(x y:state 64 F):88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x -> ((forall a,w2n a+8<=w2n Yy ->memory y a=memory x a) \/YdV x y(w2n kb)32 \/YdV x y(w2n(YD bs))52) ->Input x ->Mode x ->Input y/\Mode y.
Proof.
intros Low Fit Order Gap After G D B W(Ix&prior&address&lo&items&OK&Rows)Query.
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
split.
- split;[exact(YgIg x y bs pl rows n bo arr tx log builder msg fence first kb Tables Ix ltac:(lia)Order G D B W)|].
exists prior,address,lo,items;split;[exact OK|].
destruct Order as(Before&_).
destruct W as[Heap|[Early|Key]].
+exact(YzE x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ltac:(lia)After(conj G(conj D(conj B Heap)))Rows).
+exact(Y7P x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items kb Low ltac:(lia)ltac:(lia)After G D B Early Rows).
+exact(YD1 x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before Gap After G D B Key Rows).
- refine(Yi1c x y bs tx msg fence first origin(YJM x y kb bs pl rows n bo arr tx log builder msg fence first Tables Low Fit Order G D B _)Query).
intros a End Away Clear;destruct W as[Heap|[Early|Key]];[exact(Heap a End)|exact(Early a Away)|exact(Key a Clear)].
Qed.
End Step.
End QcKU.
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
Import QcD Qhc Qer QaK Qb9F Qct Qau Qat QbO Qa8.
Open Scope N_scope.
  Lemma Yi1e {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:Yb0 s bs ws item ->sourceBase<=w2n ws ->Ych s ws bs ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yko s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Low Placed(hp&old&fresh&warm&H&A&Cap&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W&Group&ND&Bounds).
pose proof(YlJ s bs ws item Low C)as Fit.
exists ws,item;split.
{ intros c len Seg;destruct(Fit c len(or_intror Seg))as(_&_&End);unfold YU;lia. }
split;[exact Placed|];split.
{ exists hp;refine(conj H(conj A(conj Cap(conj Low _)))).
exact(YiZ s s bs hp ws item C ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
exists hp,old,fresh,warm.
refine(conj H(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tx(conj W(conj(conj _(proj2 Group))(conj ND _))))))))))))))).
- intros r I;destruct(proj1 Group r I)as(R&Sep);split;[exact R|].
intros b len c k[Old|Cache]Seg;[exact(Sep b len c k Old Seg)|].
pose proof(Yf2W s bs pl rows n bo arr tx log builder fence first hp _ r c k Group I Seg).
specialize(Fit b len Cache);left;lia.
- intros b len[Old|Cache];[exact(Bounds b len Old)|].
specialize(Fit b len Cache);lia.
Qed.
  Lemma Yi1f {F}(s:state 64 F)hp bs tx msg tx' msg' item:Yud bs tx msg item ->YaD s hp item ->w2n hp<=w2n tx' ->w2n tx'+72<=w2n msg' ->Yud bs tx' msg' item.
Proof.
intros Old Ready Floor Gap b len Seg.
split;[exact(proj1(Old b len Seg))|].
pose proof(Ydo s hp item b len Ready Seg);unfold YU;lia.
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
Import QZ QmN QB6.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import ListNotations.
  Definition Yi1g {F}(x:state 64 F)ev(msg:word 64):=forall b len,YcH x ev b len ->w2n msg+176<=w2n b.
Lemma Yi1h {F}(x s:state 64 F)ev msg Q:memory s=memory x ->Yi1g x ev msg ->Yjl s ev Q ->forall l data,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->w2n data<scratchStart ->w2n msg+176<=w2n data.
Proof.
intros E Floor(l&data&count&cap&Slot& (Ptr&_&Size) &_&_&_&_&Bound&_)l' d S D Low.
rewrite Slot in S;injection S as<-;rewrite Ptr in D;injection D as<-.
apply(Floor data(8*cap));right;exists l,cap.
unfold Yl in Slot,Ptr,Size;rewrite E in Slot,Ptr,Size.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
exact(conj Slot(conj Ptr(conj Size(conj Small(conj Low eq_refl))))).
Qed.
End QcKW.
Module QJR.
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
Import Q8M QT QiS Qao QaH Qjz QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcKW QbN Qb6 Qb1 QeC Qa3 QmN.
Definition Ytc {F}(x:state 64 F)msg:=forall ev rec tail,YaH x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->Yi1g x p msg.
Lemma Yi1i {F}(head:state 64 F)msg:Yoe(Yc9 head) ->YI1 head ->Ytc(Yc9 head)msg.
Proof.
intros(e&top&E&R&Tag)Fields ev rec tail(A&C&Ch)p r I.
rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
pose proof(Ymx _ e top _ Ch _(spill_root(Yc9 head)e top Tag))as Eq.
injection Eq as ->;destruct I as[Pair|[]];injection Pair as<- <-.
destruct(Fields e top E R)as(l&_&_&Slot&Scr&_&Above).
intros b len Hit;change(YcH head e b len)in Hit.
destruct Hit as[D|(v&cap&Name&Data&_&_&Low&_)].
- exfalso;exact(YfGk head e b len Scr D).
- rewrite Slot in Name;injection Name as<-;pose proof(Above b Data);lia.
Qed.
End QJR.
Module QnF.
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
Import QnC QbOX Qqq QbRt Q8M QZ Qgz Qhw QdU QmN Qaa Qao QfC QbN QaG Qbz Qb6 QwD QhM Qcn Qab Qb1 QN Qa3 Qio Qsf.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Definition Yi1j {F}(s:state 64 F)ev:=forall l data,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->Yl s l 16<>panSem.Word(n2w 1).
  Fixpoint packet_order {F}(s:state 64 F)(frames:list(word 64*word 64)):Prop:=match frames with| []=>True| (ev,_)::tail=>Yi1j s ev/\packet_order s tail/\ forall b len,YcH s ev b len ->forall p r,List.In(p,r)tail ->forall a n,YcH s p a n ->w2n a+n<=w2n b end.
Definition YuD {F}(s:state 64 F):=forall ev rec tail,YaH s ev rec tail ->packet_order s((ev,rec)::tail).
Lemma Yi1k {F}(head:state 64 F):Yoe(Yc9 head) ->YI1 head ->YuD(Yc9 head).
Proof.
intros(e&top&E&R&Tag)Fields ev rec tail(A&C&Ch).
rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
pose proof(Ymx _ e top _ Ch _(spill_root(Yc9 head)e top Tag))as Eq.
injection Eq as ->.
destruct(Fields e top E R)as(l&_&_&Slot&_&Cap&_).
split;[|split;[exact Logic.I|intros b len Item p r[]]].
intros q d Name _;change(Yl head e 88=panSem.Word q)in Name;rewrite Slot in Name;injection Name as<-.
change(Yl head l 16<>panSem.Word(n2w 1));rewrite Cap;discriminate.
Qed.
Lemma Yi1l {F}(s:state 64 F)ev rec tail l:YuD s ->YaH s ev rec tail ->xinv ev rec tail l s ->YVH s ev tail/\Yl s l 16<>panSem.Word(n2w 1).
Proof.
intros Order Chain(_& ((tab&keys&nodes&ord&max&size&stride&_&_&_& (q&data&n&cap&Slot& (Data&_) &_) &_) &_) &_&L).
destruct(Order ev rec tail Chain)as(Big&_&Older).
split.
- intros h d c A B C Small Low p r b len I R;right.
exact(Older d(8*c) (or_intror(ex_intro _ h(ex_intro _ c(conj A(conj B(conj C(conj Small(conj Low eq_refl))))))))p r I b len(or_introl R)).
- rewrite L in Slot;injection Slot as<-;exact(Big l data L Data).
Qed.
Lemma Yi1m {F}(s t:state 64 F)frames:packet_order s frames -> (forall p r,List.In(p,r)frames ->Yi1j s p ->Yi1j t p) -> (forall p r,List.In(p,r)frames ->forall b len,YcH t p b len ->YcH s p b len) ->packet_order t frames.
Proof.
induction frames as[|[e c]tl IH];[intros;exact Logic.I|].
intros(Big&Old&Before)Next Back;split;[exact(Next e c(or_introl eq_refl)Big)|].
split.
- exact(IH Old(fun p r I=>Next p r(or_intror I))(fun p r I=>Back p r(or_intror I))).
- intros b len A p r I a n B;exact(Before b len(Back e c(or_introl eq_refl)b len A)p r I a n(Back p r(or_intror I)a n B)).
Qed.
Lemma Yi1n {F}(s t:state 64 F)ev parent previous:YpI s t ev ->YH parent ->w2n ev+280<=w2n previous ->YcF s parent previous ->Yi1j s parent ->Yi1j t parent.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)Big h d Name Data Cap.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yl t p i=Yl s p i).
{ intros p i H Bound;unfold Yl;apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in Name by lia;rewrite L in Name;injection Name as<-.
rewrite High in Data,Cap by lia;exact(Big l d L Data Cap).
Qed.
Lemma Yi1o {F}(s t:state 64 F)ev rec tail root stack:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YyV s tail ->YuD s ->Ya7 t ev rec ->Yei s t ev rec -> (Yi1j s ev ->Yi1j t ev) -> (forall b len,YcH t ev b len ->YcH s ev b len \/forall p r,List.In(p,r)tail ->forall a n,YcH s p a n ->w2n a+n<=w2n b) ->YuD t.
Proof.
intros Current N Full Old(Et&Ct&_)Obs Big Advance e top rest(E&R&Chain).
pose proof(proj2(proj2 Current))as C.
destruct(YaL _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Yqt s t ev rec _ _ C(proj1(YqG _ _ _ _ _ N))Obs)as Sp.
assert(High:YpI s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymx t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
destruct(Old ev rec tail Current)as(Ample&Prior&Before).
assert(Back:forall p r,List.In(p,r)tail ->forall b len,YcH t p b len ->YcH s p b len).
{ intros p r I;destruct(Ymd _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y4h s t ev p r High Fr Above(Full p r I)). }
split;[exact(Big Ample)|];split.
- refine(Yi1m s t tail Prior _ Back).
intros p r I;destruct(Ymd _ _ _ _ _ N p r I)as(Above&Fr).
exact(Yi1n s t ev p r High Fr Above(Full p r I)).
- intros b len Item p r I a n W.
specialize(Back p r I a n W).
destruct(Advance b len Item)as[A|Fresh];[exact(Before b len A p r I a n Back)|exact(Fresh p r I a n Back)].
Qed.
Lemma YED {F}(s t:state 64 F):Yj t=Yj s ->YuD s ->YuD t.
Proof.
intros Eq Old ev rec tail(E&R&Ch).
rewrite(f_equal(@globals 64 _)Eq:globals t=globals s)in E,R.
pose proof(YhF t s ev rec _(eq_sym(f_equal(@memory 64 _)Eq))Ch)as Chain.
refine(Yi1m s t _(Old ev rec tail(conj E(conj R Chain)))_ _).
- intros p r I Big;change(Yi1j(Yj t)p);rewrite Eq;exact Big.
- intros p r I b n A;change(YcH(Yj s)p b n);rewrite<-Eq;exact A.
Qed.
Lemma Yi1p {F}(s t:state 64 F)ev rec:YF s ev ->YF t ev ->YH ev ->YcF s ev rec -> (forall x,Yev s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->Yi1j s ev ->Yi1j t ev.
Proof.
intros A B Fr Full Keep Big.
assert(Unique:forall e,YF t e ->e=ev)by(intros e E;unfold YF in B,E;rewrite B in E;now injection E).
refine(Yfz8 s t ev rec A Unique _ Fr Full Keep ev B).
intros e E;unfold YF in A,E;rewrite A in E;injection E as<-;exact Big.
Qed.
End QnF.
Module QcKX.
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
Import QnC Qbas QN4 QbSS QbRt Qbat Qbau Q94 QUP QZ Qgz Qhw Ql9 Qe0 QdU QaF Qaa QfC QbN QaG QQ Qbz Qbd QwD Qb5 QbD5 Qcn QsB Qma QN Q8V Qgp Qa3 Qio Qae Qsf Qad QAt QUg Qfs QmN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation F:=HostMemory.HostMemory.
  Definition YON {T}(x:state 64 T)(Q:word 64->N->Prop):=forall ev rec tail,YaH x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcH x p b len ->Q b len.
Definition Yi1q(msg b:word 64) (_:N):=w2n msg+176<=w2n b.
Lemma Yi1r(s t:S)ev rec tail root stack PropertyOfSegment:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YyV s tail ->YON s PropertyOfSegment ->Ya7 t ev rec ->Yei s t ev rec -> (forall b len,YcH t ev b len ->PropertyOfSegment b len) ->YON t PropertyOfSegment.
Proof.
intros Current N Full Old(Et&Ct&_)Obs Advance e top rest(E&R&Chain).
pose proof(proj2(proj2 Current))as C.
destruct(YaL _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Yqt s t ev rec _ _ C(proj1(YqG _ _ _ _ _ N))Obs)as Sp.
assert(High:YpI s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymx t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
intros p r[Pair|I].
- injection Pair as<- <-;exact Advance.
- destruct(Ymd _ _ _ _ _ N p r I)as(Above&Fr).
intros b len Alloc;exact(Old ev rec tail Current p r(or_intror I)b len(Y4h s t ev p r High Fr Above(Full p r I)b len Alloc)).
Qed.
Import QnF.
Definition Yi1s(s:S)Q:=YON s Q/\YuD s.
Lemma Yi1t(s t:S)ev rec tail root stack Q:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YyV s tail ->Yi1s s Q ->Ya7 t ev rec ->Yei s t ev rec -> (Yi1j s ev ->Yi1j t ev) -> (forall b len,YcH t ev b len ->YcH s ev b len) ->Yi1s t Q.
Proof.
intros C N Tl(Old&Order)St Obs Cap Back.
split.
- refine(Yi1r s t ev rec tail root stack Q C N Tl Old St Obs _).
intros b len A;exact(Old ev rec tail C ev rec(or_introl eq_refl)b len(Back b len A)).
- exact(Yi1o s t ev rec tail root stack C N Tl Order St Obs Cap(fun b len A=>or_introl(Back b len A))).
Qed.
Lemma Yi1u(s t:S)ev rec tail root stack l(op:word 8)hp PropertyOfSegment:Yn s hp ->w2n hp<=w2n Yy ->Yq0(w2n op)=true ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->YaH s ev rec tail ->Yi1s s PropertyOfSegment ->xinv ev rec tail l t/\Yei s t ev rec/\Yi1s t PropertyOfSegment.
Proof.
intros H Max Check Fetch M N X Run Chain Old.
pose proof(proj1 X)as Exec.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Exec)as Low.
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max(conj X(logFields_refl s ev))Run)as(_&_&_&Logs).
destruct(xinv_extended_bank_byteQ(YeO s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max(conj X(fun b len R=>R))Run)as(Xt&Del).
destruct(Ye1v s t ev rec hp(w2n op)Check Fetch M Fr Low Gap H Max Exec Run)as(End&Obs).
split;[exact Xt|split;[exact Obs|]].
refine(Yi1t s t ev rec tail root stack PropertyOfSegment Chain N(proj1(proj2(proj1(proj2 X))))Old(proj1 End)Obs _ _).
- intros Big h d P D Cap;destruct(Logs h d 1 P D Cap)as(A&B&K);exact(Big h d A B K).
- intros b len Item.
destruct Item as[S|(header&cap&Slot&Data&Size&Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P&R&C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
Qed.
Lemma Yi1v(en out:S)root stack ev rec tail l(op:word 8)hp PropertyOfSegment:Yn en hp ->w2n hp<=w2n Yy -> (YsF en op \/Yss en op) ->eval en Yaq=Some(ValWord(w2w op)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->evaluate(Yz,en)=(None,out) ->YaH en ev rec tail ->Yi1s en PropertyOfSegment ->xinv ev rec tail l out/\Yei en out ev rec/\Yi1s out PropertyOfSegment.
Proof.
intros Hp Hi Short Fetch M N Live Call Chain Old.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof Ps as(Act&Tl&_).
pose proof(YcS en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
change(w2n hp<=scratchStart)in Hi.
destruct(YfeT en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J&Cells).
assert(Foot:(forall k,List.In k Yjb ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\ forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(Yeqy en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(Yeqr en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys&W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->Yl out ev i=Yl en ev i).
{ intros i I;destruct(YgAy ev rec i Fe Gap I);now apply Cells. }
assert(Bank:YdO en out ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(YfeR en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YF in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg2L en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo&Obs).
assert(Own:forall a,Yev en ev a ->memory out a=memory en a).
{ intros a A;destruct(YzP en ev rec hp a(Yfi en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(YfLj ev rec a Fe Low Gap X)as(_&Hd&_).
destruct X as[(_&Lt&_)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite Yo in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
split.
{ split;[exact Wo|split].
2:{ split;[intros b c B C;apply Pl;[rewrite<- (Fields 8)by auto;exact B|rewrite<- (Fields 232)by auto;exact C]|rewrite Fields by auto;exact L88]. }
apply(YUv en out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- exact Own.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite Yo in A by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia].
- intros p r b len I Rs x Cw.
destruct(YIc en p r b len x(Yfi en p r(Tl p r I))Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-;apply W;lia. }
split;[exact Obs|].
exact(Yi1t en out ev rec tail root stack PropertyOfSegment Chain N Tl Old(proj1 Wo)Obs(Yi1p en out ev rec Ev(proj1(proj1 Wo))Fe Act(fun a A _=>Own a A)) (YgV6 en out ev rec Act Own)).
Qed.
Import QOA QbiM QVj QJ QG Qff QeU.
Local Opaque Yxy YcP.
Lemma Yi1w(s t:S)ev rec tail root stack l PropertyOfSegment:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yi1s s PropertyOfSegment ->YdO s t ev rec -> (forall a,Yev s ev a ->memory t a=memory s a) ->Yi1s t PropertyOfSegment.
Proof.
intros C N(_& (Act&Tl&_) &_)Old(Exec&Obs)Keep.
destruct(YaL _ _ _ N)as((Fr&_) &_).
exact(Yi1t s t ev rec tail root stack PropertyOfSegment C N Tl Old(proj1 Exec)Obs(Yi1p s t ev rec(proj1 C) (proj1(proj1 Exec))Fr Act(fun a A _=>Keep a A)) (YgV6 s t ev rec Act Keep)).
Qed.
Theorem Yi1x input ctxt s0 k(s t:S)root stack ev rec tail(op:word 8)hp l PropertyOfSegment:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Yfd s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->w2n hp<=w2n Yy ->YaH s ev rec tail ->evaluate(Yz,s)=(None,t) ->Yi1s s PropertyOfSegment ->xinv ev rec tail l t/\Yei s t ev rec/\Yi1s t PropertyOfSegment.
Proof.
intros D start Site Price Fetch M N X Hp Hi C Call Old.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(B:Yq0(w2n op)=true ->xinv ev rec tail l t/\Yei s t ev rec/\Yi1s t PropertyOfSegment)by(intro Test;exact(Yi1u s t ev rec tail root stack l op hp PropertyOfSegment Hp Hi Test Fetch M N X Call C Old)).
destruct Price as[[Check|[Push|[Swap|[LoadOp|[[cond Jump]|[ex E]]]]]]|Short].
- apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;right;exact Check.
- apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Push.
- apply B;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Swap.
- change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite LoadOp in Fetch.
split;[exact(YfLM input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call)|].
split;[exact(proj2(YfKn input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call))|].
exact(Yi1w s t ev rec tail root stack l PropertyOfSegment C N X Old(YfKn input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call) (YgoU input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call)).
- change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Jump in Fetch.
split;[exact(YfKz cond s t root stack ev rec tail l Fetch M N X Call)|].
split;[exact(proj2(YfJo cond s t ev rec Fetch M Fr Gap(proj1 X)Call))|].
exact(Yi1w s t ev rec tail root stack l PropertyOfSegment C N X Old(YfJo cond s t ev rec Fetch M Fr Gap(proj1 X)Call) (YgoT cond s t root stack ev rec tail l Fetch M N X Call)).
- apply B;rewrite E;destruct ex;reflexivity.
- exact(Yi1v s t root stack ev rec tail l op hp PropertyOfSegment Hp Hi Short Fetch M N X Call C Old).
Qed.
End QcKX.
Module Qlq.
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
Import Qlz QJD Q8M QmN QbN Qb6 QC0 QcKX QJR Q4y Qb1 QaQ.
Open Scope N_scope.
Import ListNotations.
  Definition Ys2 {F}(x:state 64 F)bs tx msg fence first:=exists owns,Y7 x bs tx msg fence first owns/\ YON x owns.
Lemma Yi1y {F}(head:state 64 F)bs tx msg fence first owns:Yoe(Yc9 head) ->YI1 head ->Y7(Yc9 head)bs tx msg fence first owns ->Ys2(Yc9 head)bs tx msg fence first.
Proof.
intros Root Fields Rt;exists owns;split;[exact Rt|].
intros ev rec tail Chain p r I b len Item.
  pose proof(Yi1i head b Root Fields ev rec tail Chain p r I b len Item);lia.
Qed.
Lemma Yi1z {F}(x y:state 64 F)bs tx msg fence first:Ys2 x bs tx msg fence first ->Yfm x y bs tx msg fence first -> (forall Q:word 64->N->Prop,YON x Q ->YON y Q) ->Ys2 y bs tx msg fence first.
Proof.
intros(owns&Rt&Old)Move Keep.
destruct(Move owns Rt)as(more&R&Sub).
exists more;split;[exact R|].
intros ev rec tail Chain p r I b len Item.
exact(Sub b len(Keep owns Old ev rec tail Chain p r I b len Item)).
Qed.
Theorem Yg6 {F}(start x:state 64 F)bs tx msg fence first:Yvm start x ->Ytc x msg ->Ys2 x bs tx msg fence first ->Ywj start x bs tx msg fence first/\ forall ev rec tail,YaH x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->Ykq x bs tx msg fence first p.
Proof.
intros Full Floor(owns&R&All).
split.
- split;[exact Full|];intros ev rec tail C;exists owns;split;[exact R|].
intros p r I b len D.
exact(conj(All ev rec tail C p r I b len(or_introl D)) (Floor ev rec tail C p r I b len(or_introl D))).
- intros ev rec tail C p r I l data cap Slot Data Size Small Low.
assert(Item:YcH x p data(8*cap)).
{ right;exists l,cap;exact(conj Slot(conj Data(conj Size(conj Small(conj Low eq_refl))))). }
split;[exact(Floor ev rec tail C p r I data _ Item)|].
exists owns;exact(conj R(All ev rec tail C p r I data _ Item)).
Qed.
End Qlq.
Module QcKY.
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
Import QaC Qb4k Qb97 Qas Qdv QAJ Qb4g QaE Qng QQ Qcy QjN QaQ QN QaT Qae Qco.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma Yi20 {F}(x:state 64 F)tx log b len:Yerc x log b len ->YGK x tx log b len.
Proof.
intros(h&items&count&_&_&_&N&Gr&_&Cover&_)cnt i hp r E Lt Slot H Ready _.
rewrite N in E;injection E as<-.
pose proof(Cover i _ Lt Slot)as Inside;apply in_map_iff in Inside as(q&A&I).
destruct(proj1 Gr q I)as(Rq&Aq).
assert(q=r)by(exact(Ya9 x h hp q r Rq Ready A));subst q.
intros c k S;exact(Aq b len c k(or_introl(conj eq_refl eq_refl))S).
Qed.
Lemma Yi21 {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:let builder:=BuilderKeyBuffer buf in mapped en ->Yaw en ->YbX bs tx log bo arr floor ->YsU en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->witer journal_guard journal_body en last ->YsU last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first.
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
pose proof(YerV en last tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv W)as(cnt&items&Next).
exists cnt,prior,items;exact Next.
Qed.
Lemma Yi22 {F}(x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first owns b len:YsU x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first ->Y7 x bs tx msg fence first owns ->owns b len ->YGK x tx log b len ->YJW x y log ->YGK y tx log b len.
Proof.
intros(rn&prior&items&Live)Rt O Sep Group.
pose proof(Yf25 x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(fun _=>False) (ex_intro _ rn(ex_intro _ items Live))Rt O Sep(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct Rt as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len O)as(Low&Size&End).
apply Yi20;refine(proj1(Group b len(fun _=>False)Low Size _ G)).
intros hp H;unfold Yn in Ptr,H;rewrite Ptr in H;now injection H as<-.
Qed.
End QcKY.
Module Q5P.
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
Import QfJ Qb4k Qb97 Qui Qas QdE Qdv QU0 QAJ Qaa Qao QfC QbN Qng QQ Qab Qb98 Qlq QcKY QeC Qma QjN QN Qae Qco Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Definition YTh {F}(x:state 64 F) (frames:list(word 64*word 64))bs pl rows n bo arr tx log buf msg fence first:Prop:= (exists address,YsU x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ (forall p r,List.In(p,r)frames ->forall b len,YeO x p b len ->YGK x tx log b len).
Lemma Yi23 {F}(x mid ep en:state 64 F)child rec frames bs pl rows n bo arr tx log buf msg fence first floor:mapped x ->YaH x child rec frames ->Ys2 x bs tx msg fence first -> (forall p q,List.In(p,q)frames ->YH p) ->YyV x frames ->Yaw x ->YbX bs tx log bo arr floor ->Yj mid=Yj x ->evaluate(QdE.epilogue_call,mid)=(None,ep) ->Yj en=Yj ep ->YTh x frames bs pl rows n bo arr tx log buf msg fence first ->YTh en frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M C(owns&Rt&Seg)Frames Pack Links Bounds Mid Call End((address&Live) &Sep).
assert(Mm:mapped mid)by(change(mapped(Yj mid));now rewrite Mid).
assert(Path:exists e last,Yj e=Yj x/\witer journal_guard journal_body e last/\Yj en=Yj last).
{ destruct(YeYE mid ep(proj1 Mm)Call)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
- exists mid,mid;exact(conj Mid(conj(wi0 _ _ mid)(eq_trans End Eq))).
- exists e,last;split;[now rewrite Fe,Mid|split;[exact W|now rewrite End,Fl]]. }
destruct Path as(e&last&Xe&W&Ye).
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Xe).
pose proof(Ycc x e Xe Links)as Le.
pose proof(YeY8 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Re.
destruct(YMT e last bs pl rows n bo arr tx log buf address msg fence first floor Me Le Bounds Re W)as(_&_&H&_&Groups).
split.
- exists address;exact(YeY8 last en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ye(Yi21 e last bs pl rows n bo arr tx log buf address msg fence first floor Me Le Bounds Re W)).
- pose proof(proj1(YpB x e en(Ynr x e Xe)(YpB e last en H(Ynr last en Ye))))as High.
intros p q I b len L.
destruct(Frames p q I)as(P&Roof&_).
destruct(Pack p q I)as(tab&k&nodes&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_).
change scratchEnd with 2965299200 in Roof;change(w2n Yy)with scratchStart in High.
assert(Back:YeO x p b len).
{ refine(YCc x en p tab b len Pub _ _ L).
- apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i[<-|[<-|[<-|[<-|[]]]]];apply High;rewrite Yo by(pose proof(w2n_lt p);lia);lia. }
refine(Yi22 x en bs pl rows n bo arr tx log buf address msg fence first owns b len Live Rt(Seg child rec _ C p q(or_intror I)b len(or_introl Back)) (Sep p q I b len Back)_).
apply(Yerh x last en log Ye).
intros base size extra Low Size Fit Gr.
assert(Bound:forall h,Yn e h ->w2n base+size<=w2n h).
{ intros h Ptr;apply Fit;unfold Yn in Ptr;now rewrite(f_equal globals Xe:globals e=globals x)in Ptr. }
destruct(Groups base size extra Low Size Bound(Qb4k.Yere x e _ _ _ _ Xe Gr))as(G&Keep).
split;[exact G|intros a Cell;rewrite(Keep a Cell);now rewrite(f_equal memory Xe:memory e=memory x)].
Qed.
End Q5P.
Module Qiv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaC QZ QtD QeY QbG Qeh Qbu QaK QN Qay QaT QbC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
  Lemma Yi24 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->forall spec,List.In spec message_access_rows ->w2n bs<=w2n(Y8(memory s)msg(record_offset spec)).
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)spec In.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold YbC;right;right;right;right;right;auto).
destruct(Ybq s msg message_access_rows warm spec Warm In)as(pr&actual&po&Eq&Slot&_).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
destruct Slot as(_&Cell);unfold Yl in Cell;unfold Y8;rewrite Cell;cbn[theWord].
destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia.
Qed.
Definition YlQ {F}(s:state 64 F):=exists bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\ Ygb s tx(YD bs) /\Yb2 s bs tx.
Lemma YgQ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->YlQ s ->Ye0 s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R(bs' &tx' &B&T&Rest).
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
split;[exact(conj R Rest)|split].
- exact(Yi24 s bs pl rows n bo arr tx log builder msg fence first R(Build_record_table 152 20 24 4)(or_introl eq_refl)).
- exact(Yi24 s bs pl rows n bo arr tx log builder msg fence first R(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End Qiv.
Module QcKZ.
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
Import Qa8 Qau QaK QaL Qad QT QU QQ QN Qhl Qab QaT QJ Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qit QaP.
Import QoL.
Import QIp QDH QaA QB7.
Theorem Yi25 {F}(s t:state 64 F)(block:bool)bs tx hp target addr b len x:Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yao s(if block then bs else tx)(if block then 72 else 8)(Yq target) ->Ybi s hp target ->Yav(fun c k=>c=b/\k=len)target ->mapped s ->Ya s(strlit "addr")addr ->evaluate(Y9G block,s)=(None,t) ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->YC b len x ->memory t x=memory s x.
Proof.
intros Hp Fit Ts Bs Slot Ready Sep M Addr Run Low Len End Cell.
set(kind:=if block then BlockRead else TransactionRead).
assert(Dest:eval s(YFf kind)=Some(ValWord(Yq target))).
{ destruct block;[exact(YDg s "bs" bs 72 _ Bs Slot)|exact(YDg s "ts" tx 8 _ Ts Slot)]. }
change(evaluate(YFe kind(Var Local(strlit "addr"))(panLang.Const(n2w 1)),s)=(None,t))in Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YFf kind;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Entry:Yj en=Yj s)by reflexivity.
assert(Tab:Ya en(strlit "t")(Yq target))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
assert(Able:Ybi en hp target).
{ destruct Ready as(L&W&Wide&Rep);refine(conj L(conj W(conj Wide _))).
apply(Yma s en hp hp _ _ _(table_lanes target)_ Rep(N.le_refl _)W eq_refl);[reflexivity|reflexivity|intros;reflexivity]. }
change(memory last x=memory en x);apply(YIf en last hp target addr(n2w 1)v x Able Hp Fit M Tab K V Eval).
exists b,len;exact(conj Low(conj Len(conj End(conj(proj1(YfK _ _)Sep b len(conj eq_refl eq_refl))Cell)))).
Qed.
End QcKZ.
Module QcKa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QcKZ QaC QEg Qjo QbOI Qhc Qyu Qbl QaX0 QT QU Qw6 QQ QaWy Qab QaK QN Qat QbC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import SourceSemantics.
Lemma Yi26 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return v),t) ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds)Addr Run a Low High.
destruct(Ybq _ _ _ _ YaJ Bl ltac:(apply in_or_app;right;now left))as(xs&q&ys&Eq&Slot&_&Str).
assert(Q:List.In q((old++fresh)++warm)).
{ apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt. }
destruct(Items q Q)as(Ready&Clear).
assert(Own:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;do 5 right;auto. }
destruct(Bounds _ _ Own)as(A&B&C).
cbn[Yh guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Mark&End).
rewrite(proj1(YeWv _ _ _ _ End)).
refine(Yi25 s mid true bs tx hp q addr(n2w 88)(w2n bs+80-88)a H Lim Ts Bs Slot Ready _ M Addr Mark A B C _).
- intros b len d size(-> & ->)Seg;exact(Clear _ _ _ _ Own Seg).
- unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem Yi27 {F}(s mark marked before:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first addr v:YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych s ws bs ->mapped mark ->Yj mark=Yj s ->Ya mark(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,mark)=(Some(panSem.Return v),marked) ->Yj before=Yj marked ->YbS before ws item kb bs pl rows n bo arr tx log builder msg fence first ->exists lo hi,88<=lo/\hi<=w2n ws/\Y6s before ws lo hi.
Proof.
intros C Placed M Entry A Run Next Cb.
assert(R:Yam mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YcT s mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry C)as(_&_&_&hp&o&f&w&Lay&_);exists hp,o,f,w;exact Lay. }
pose proof(Yi26 mark marked bs pl rows n bo arr tx log builder msg fence first addr v M R A Run)as Keep.
pose proof(proj1 C)as(_&_&_&_&Base&_);unfold sourceBase in Base.
assert(P:Ych before ws bs).
{ apply(Yhn s before ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a L U;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal(@memory 64 _)Entry:memory mark=memory s). }
destruct P as(lo&hi&Min&tab&bound&kinds&live&child&_&_&_&Graph).
destruct Cb as((top&_&_&_&_&Ready) &_&_&hp&o&f&w& (H&_&Limit&BT&TF&FM&MF&FH&Bs&_) &_).
assert(Block:Ysk before ws bs lo hi).
{ refine(YfyK before before ws bs lo hi bound kinds live child Graph Bs _(proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
exists lo,hi;exact(conj Min(conj(proj2(proj2(proj2 Block)))(YcoB before ws bs lo hi Block))).
Qed.
End QcKa.
Module QcKb.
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
Import QbTg QbTb QgF Qcb QOX Qaw QaF QaW Qah QlC Qbg QQ QahT QbTf Qai Qci QaWy Q6U QJ QbX QY QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yi28:=outside_names(map strlit["process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).
Example dispatch_after_output_checked:forallb(cut_entry Yim YeWR Yi28)(functions guestAst)=true/\ Yfu Yim YeWR Yi28 QG.entry_call=true/\ Yfu Yim YeWR Yi28 Yz=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yi29 input ctxt s0 k sys s lower ws lo hi:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in reached QG.entry_call start main sys ->reached main sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->lower<=clock s ->88<=lo ->hi<=w2n ws ->Y6s s ws lo hi ->YgGg s ws.
Proof.
intros D start main Sys At U P Work Time Lo High Forest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
destruct dispatch_after_output_checked as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Sys)as(q&out&Mark&Init&Before).
pose proof(Yc3 Yim _ _ _ _(proj1 M)Init Mark)as Member.
destruct block_output_dominates_messages as(_&_&_&Unique&_).
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Before At)as Path.
split.
- refine(Yli YgGo start s Ycu lower(proj1 ProofBatch0093.QbTg.YgBA)(proj2 ProofBatch0093.QbTg.YgBA)eq_refl eq_refl _ _ _ M Base U P _(reached_trans _ _ _ _ _ _ Sys At)Time).
+vm_compute;reflexivity.
+destruct tag;reflexivity.
+intros tag tail;destruct tag;reflexivity.
+vm_compute;reflexivity.
- split;[exact(YdXU start out s Yas Ycu M Base eq_refl Init Path)|].
destruct(YgGm start out Yas Ycu s M Base eq_refl Init Path)as(root&hash&nib&T&H&K&Low&End).
destruct Work as(_&_&_&n&Kn&Fit).
pose proof(eq_trans(eq_sym K)(eq_trans(Y7N input ctxt s0 k sys Ycu s D Sys At)Kn))as E;injection E as<-.
exists lo,hi,root,hash;split;[exact Forest|].
split;[exact T|split;[exact H|]].
unfold sourceBase in Low;lia.
Qed.
End QcKb.
Module QcKc.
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
Import QaC QcD Qjo QbhI QbhO Qb3 QT QU QbFE QQ Qab Qaj Qcy QcKB QcK0 Qkf Qgm QaQ Qau Qae.
Open Scope N_scope.
Lemma Yi2A {F}(s t:state 64 F)msg:Yj t=Yj s ->forall watch,Yi0N s msg watch ->Yi0N t msg watch.
Proof.
intros E watch(bs&tx&f&i&X&b&n&Low&Rt&O&High&Cell&Clear).
exists bs,tx,f,i,X,b,n;refine(conj Low(conj(Ya4 s t bs tx msg f i E X Rt) (conj O(conj High(conj Cell _))))).
intros hp ws item W;apply(Clear hp ws item).
exact(cache_transfer t s hp ws item(eq_sym(f_equal(@Yx _)E)) (eq_sym(f_equal(@memaddrs 64 _)E))(eq_sym(f_equal(@be 64 _)E))W).
Qed.
  Lemma Yi2B {F}(s t:state 64 F)bs tx msg fence first ws item next: (exists Y,Y7 s bs tx msg fence first Y) ->Yaz s ws item ->Yaz t ws next ->Ycb s t bs tx msg fence first -> (forall hp,Yn s hp ->forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->Yav(Yhzj b len)item ->Yav(Yhzj b len)next) ->forall watch,Yi0N s msg watch ->Yi0N t msg watch.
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
{ refine(Ya9 t stop top q next(conj V'(conj Size'(conj Str'(YKU _ _ _ _ _ _ Ready')))) (conj V(conj Size(conj Str(YKU _ _ _ _ _ _ Ready))))_).
congruence. }
subst q.
destruct Rest as(_&_&_&_&_&Fit).
destruct(Fit b n O)as(L&Len&End).
exact(Next hp H b n L Len End(Clear old ws item C)).
Qed.
Lemma Yi2C {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item kb addr rv:mapped s ->Yhe s bs addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbS t ws item kb bs pl rows n bo arr tx log builder msg fence first ->forall watch,Yi0N s msg watch ->Yi0N t msg watch.
Proof.
intros M Ready K Run(Live&_&_&h&o&f&w&Lay&_)Post.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(RM:Y7 s bs tx msg fence first base)by(exists h,o,f,w;exact Lay).
refine(Yi2B s t bs tx msg fence first ws item item(ex_intro _ base RM)Live(proj1 Post)_(fun _ _ _ _ _ _ _ A=>A)).
intros X Rx.
set(O:=fun b len=>base b len \/X b len).
pose proof(YiT s bs tx msg fence first base X RM Rx)as Tables.
apply(Yd3 t bs tx msg fence first O X(fun b len P=>or_intror P)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(YgmI s t bs tx msg fence first addr rv O M Ready K Run Tables BsR TxR MsgR)).
Qed.
End QcKc.
