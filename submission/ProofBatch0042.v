From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0025 ProofBatch0021 ProofBatch0026 ProofBatch0013 ProofBatch0002 ProofBatch0035 ProofBatch0003 ProofBatch0022 ProofBatch0036 ProofBatch0001 ProofBatch0006 ProofBatch0005 ProofBatch0029 ProofBatch0028 ProofBatch0014 ProofBatch0037 ProofBatch0032 ProofBatch0004 ProofBatch0018 ProofBatch0010 ProofBatch0011 ProofBatch0038 ProofBatch0039 ProofBatch0041 ProofBatch0024 ProofBatch0034 ProofBatch0040 ProofBatch0008 ProofBatch0009 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0020 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
Module QaGQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qax Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qdy Qg2 QtU Qbl QcA QeT QbN Qpy Qbg QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 Q88 Qac QaGH QaQ QaGI QaY QaZ Qiv QaGK QaGL QJ5 Qan.
Definition Ybxp {F}(s:state 64 F)(out:word 64):=exists array n te,Ya s(strlit "al_addrs")array/\Ya s(strlit "nal")n/\Ya s(strlit "te")te/\ w2n YG<=w2n array/\w2n array+w2n(n+n2w 1)%w*8<=w2n out/\YQo s out array(w2n(n+n2w 1)%w) /\w2n te+200<=w2n array.
Definition Ybxq {F}(start:state 64 F):=forall s out,reached QG.entry_call start Ybx8 s ->Yn s out ->Ybxp s out.
Lemma Ybxr:forall off e,In(off,e)YbxF ->off<200.
Proof. intros off e[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]];lia. Qed.
Lemma Ybxs:spine_check(tl YbxA)YbxB YbxB Ybx9=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ybxt {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Ybxq start ->YbxN start.
Proof.
intros M Base Inputs last msg At Msg;destruct(YeX _ _ _ _ _ _ YbxC(proj1 M)At)as(en&Site&q&v& [= <-] &Edge&Path).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(Ymq _ _ _ _ _ _ _ _ en v YbxC(proj1 Me)Edge)as(pc&ls&rt&ret&mid& (vs&Args&Look&Tick) &Call& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Me),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(Yd8 st mid(n2w 32)ret(proj1 Me)eq_refl Call)as(out&Hp&Space&Lim& -> &Mem&G)end.
destruct(Inputs en out Site Hp)as(array&n&te&A&Nl&T&Min&End&Old&TeLow).
destruct(transaction_sponge_workspace start en Ybx8 M Base eq_refl Site)as(St&Pad&As&Ap&Above&Stop).
set(st:=YcZ)in*;set(pad:=YcY)in*.
assert(Rs:w2n st+200<=w2n array)by lia;assert(Rp:w2n pad+136<=w2n array)by lia.
destruct(transaction_array_heap start en Ybx8 M Base eq_refl Site)as(h&Hh&_&Fit&_).
change(Yn en out)in Hp;unfold Yn in Hp,Hh;rewrite Hp in Hh;injection Hh as<-.
specialize(Space Fit);change(w2n out+32<=w2n(Yac out(n2w 32)))in Space.
destruct(YbxL start en(proj1 M)Site)as(regular&floor&Intr).
lazymatch type of Path with follows_route _ _ ?st _ _=>set(b:=st)in Path end.
assert(Mb:mapped b)by exact(YI _ _ _ _ Call Me).
assert(Ob:Ya b(strlit "txh")out)by apply YaS.
assert(Tb:Ya b(strlit "te")te)by(apply Yat;[discriminate|exact T]).
assert(Stb:FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord st))by(change(globals b)with(globals mid);rewrite G,FLOOKUP_UPDATE;exact St).
assert(Pb:FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord pad))by(change(globals b)with(globals mid);rewrite G,FLOOKUP_UPDATE;exact Pad).
assert(Ib:FLOOKUP(locals b)(strlit "intrinsic")=Some(YaMh regular floor))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Intr).
pose proof(YtS(tl YbxA)YbxB YbxB Ybx9 Y2C b last(proj2 YbxC)Ybxs(proj1 Mb)Path)as Prefix.
destruct(YfS _ _ _ _ _ Prefix)as(z&Run&Eq).
change(evaluate(before_mark YbxB Ybx9,b)=(None,z))in Run.
rewrite YbxH in Run;destruct(Ya5 _ _ _ _ Run)as(u&Hash&Fields).
pose proof(Yao _ _ YbxE(Seq Ybx3(write_receipt_fields YbxF),b) (proj1 Mb)eq_refl _ _ Run)as GH.
pose proof(f_equal snd Eq)as Gz;change(globals z=globals last)in Gz.
change(FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals mid)(strlit "heap_ptr"))in GH.
unfold Yn in Msg;rewrite Gz,Msg,G,FLOOKUP_UPDATE in GH;injection GH as ->.
pose proof(Yil _ _ _ _ Hash)as Lu.
assert(Tu:Ya u(strlit "te")te)by(unfold Ya;rewrite Lu;exact Tb).
assert(Ou:Ya u(strlit "txh")out)by(unfold Ya;rewrite Lu;exact Ob).
assert(OldB:YQo b out array(w2n(n+n2w 1)%w))by(unfold YQo;change(memory b)with(memory mid);rewrite Mem;exact Old).
pose proof(Ybx5 b u array out _ st pad out(proj1 Mb)Stb Pb Ob As Ap Rs Rp End ltac:(pose proof(w2n_lt(Yac out(n2w 32)));lia)OldB Hash)as Hashed.
pose proof(YbxI _ u z te array out _ Tu(YbxM u out regular floor Ou ltac:(rewrite Lu;exact Ib))Ybxr TeLow End Fields Hashed)as Written.
exists array,n;split;[unfold Ya;rewrite(YnB(tl YbxA)YbxB Ybx9 Y2C(strlit "al_addrs")b last(proj2 YbxC)eq_refl(proj1 Mb)Path);apply Yat;[discriminate|exact A]|split].
- unfold Ya;rewrite(YnB(tl YbxA)YbxB Ybx9 Y2C(strlit "nal")b last(proj2 YbxC)eq_refl(proj1 Mb)Path);apply Yat;[discriminate|exact Nl].
- split;[change(w2n YG)with 2701132496 in Min;lia|split;[lia|]];intros j J;destruct(Written j J)as(L&k&K&Bound).
pose proof(f_equal fst Eq)as Memz;change(memory z=memory last)in Memz;rewrite Memz in K;split;[lia|exists k;split;[exact K|lia]].
Qed.
End QaGQ.
Module QaGR.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import Q4w.
Lemma Ybxu {F}(s:state 64 F)tx records array old new n:w2n old<=w2n new ->YVx s tx records array old n ->YVx s tx records array new n.
Proof. intros Le(T&Low&All);split;[exact T|split;[exact Low|intros j J;destruct(All j J)as(R&k&K&Bound);split;[exact R|exists k;split;[exact K|lia]]]]. Qed.
End QaGR.
Module QaGS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qaj Qam Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO Qg2 QtU Qpy QiP.
Import alignment.
Import Qcf.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Qly QaZ Qaa QU.
Import asm.
Import QeL QxR Qaj Qly.
Definition Ybxv(k:mlstring):=Ydz(map strlit["al_addrs";"al_keys";"nkeys";"index"])k.
Definition Ybxw {F}(s:state 64 F):=forall k,Ybxv k=true ->forall v,FLOOKUP(locals s)k=Some v ->exists x,v=Val x.
Definition Ybxx(e:exp 64):=forall F(s:state 64 F)v,Ybxw s ->eval s e=Some v ->exists x,v=Val x.
Lemma Ybxy k:Ybxv k=true ->Ybxx(Var Local k).
Proof. intros H F s v All V;exact(All k H v V). Qed.
Lemma Ybxz ptr:Ybxx(panLang.Load One ptr).
Proof. intros F s v _;cbn[eval is_wf_shape];destruct(eval s ptr)as[[[a]| | ]|];try discriminate;unfold mem_load;cbn[mem_load_f];destruct(classical_dec _);try discriminate;intros[= <-];eauto. Qed.
Lemma Yby0 x y:Ybxx(Op Add[x;y]).
Proof. intros F s v _ V;destruct(YB5 s x y v V)as(a&b&_&_& ->);exists(panSem.Word(a+b)%w);reflexivity. Qed.
Definition Yby1(p:prog 64):=forall F(s t:state 64 F)te,mapped s ->Ya s(strlit "te")te ->Ybxw s ->w2n te+200<dimword 64 ->evaluate(p,s)=(None,t) ->globals t=globals s/\ forall a,w2n te+200<=w2n a ->memory t a=memory s a.
Lemma Yby2 off e:off+8<=200 ->Ybxx e ->Yby1(panLang.Store(increment(strlit "te")(n2w off))e).
Proof.
intros L Width F s t te M Te Values Fit Run;split;[exact(proj2(Ybr _ _ _ _ Run))|].
intros a High;destruct(Yvb _ _ _ _ Run)as(v&V);destruct(Width _ _ _ Values V)as(x& ->).
apply(Yac0 _ _ _ _ _ _(Ybj _ _ _ _ Te)V Run);intro Eq;rewrite Eq,Yq in High by lia;lia.
Qed.
Definition Yby3:=Ydz(map strlit["tx_is_blob";"tx_is_setcode"]).
Lemma Yby4 {F}:@read_env F Yby3.
Proof.
intros f H vs p ls rt L;apply Ync in H;destruct H as[<-|[<-|[]]].
- assert(Fn:FLOOKUP Yi(strlit "tx_is_blob")=Some([(strlit "tx",One)],(Yh guestFn_tx_is_blob,One)))by(vm_compute;reflexivity).
pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn L)as Eq;subst p.
exact(@YgH F(fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_tx_is_blob)eq_refl).
- assert(Fn:FLOOKUP Yi(strlit "tx_is_setcode")=Some([(strlit "tx",One)],(Yh guestFn_tx_is_setcode,One)))by(vm_compute;reflexivity).
pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn L)as Eq;subst p.
exact(@YgH F(fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_tx_is_setcode)eq_refl).
Qed.
End QaGS.
Module QKG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs Qmo QG QcW Qlc QaI Qci QhB Qf7.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaI Qav QQm.
Import alignment.
Import QcW Qdy Qdh Qak Q4f QaX QeT QbN.
Definition Yfk(p:prog 64):=match p with DecCall k _ f[]_=>bool_decide(f=strlit "te_new")|_=>false end.
Example env_writers_exclusion:forallb(YaD Yfk writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example env_init_exclusion:forallb(YaD Yfk Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yby5 {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Yfk p=true ->reached QG.entry_call s p u ->YgZ u.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgO Ypq)x p u)in Tail end.
destruct(Ya3 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaR Yfk Ykd env_init_exclusion YgO(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgO,?st)=(None,?a) |- _=>pose proof(Yzy st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgZ a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YXK Ypq a 0)by(apply(Yb2p Ypq a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLe Ypq a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybdm Ypq a 0 C B Rel Yfk env_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
Definition YeH:=match find_binding(strlit "te")Yae with Some b=>b|_=>panLang.Skip end.
Definition Yby6:=match YeH with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition Yby7:=spine_route(YfK "al_addrs")Yby6.
Example environment_to_addresses:unique_route(binding_tail::Yby7)(YfK "al_addrs")YeH YoR/\ spine_check Yby7(YfK "al_addrs")(YfK "al_addrs")Yby6=true/\slot_route(strlit "te")Yby7 Yby6=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QKG.
Module QP1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qax Qa7 Qad Qre Qbe QbX.
Import Parameters.
Import lemmas.
Import Qlg QeM Qae Qa9z Qre QdS Qad.
Local Opaque evaluate Yi.
Theorem Yby8 {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->exists te,Yn s te/\ret=ValWord te/\Yn t(Yac te(n2w 200)) /\ (w2n te<=w2n Yy ->w2n te+200<=w2n(Yac te(n2w 200))).
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(Yd8 st u(n2w 200)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YrT _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(Yvs _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret)in V;rewrite M in V;injection V as<-.
apply YOg in End;subst last;exists m;split;[exact Hp|split;[reflexivity|split;[|exact Space]]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,Y0m in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbSd st z _ Ce Clear)as Gz end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac m(n2w 200))));rewrite Gz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yac m(n2w 200))));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QP1.
Module QaGT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO QdV QaB Qg2 QtU Qbl Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Q9G QaQ QaZ Qaa QU.
Import asm.
Import QxR QaB QdV.
Definition be_address(off:N):exp 64:=Op Add[Var Global(strlit "be");panLang.Const(n2w off)].
Definition Yby9:=panLang.Store(be_address 32)(panLang.Load One(increment(strlit "hdr")(n2w 24))).
Fixpoint after_beneficiary(p:prog 64):prog 64:=match p with|Seq(panLang.Store(Op Add[Var Global nm;panLang.Const off])_)b=>if(w2n off=?32) &&bool_decide(nm=strlit "be")then b else after_beneficiary b|Seq _ b=>after_beneficiary b|_=>panLang.Skip end.
Definition YbyA:=after_beneficiary YavF.
Definition YbyB:=before_mark(Ylo "execute_block")YbyA.
Lemma YbyC {F}(s:state 64 F)be off:FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->eval s(be_address off)=Some(ValWord(be+n2w off)%w).
Proof. intro H;cbn[be_address eval extra.OPT_MMAP];rewrite H;change(Some(ValWord(be+(n2w off+n2w 0))%w)=Some(ValWord(be+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Definition YbyD(p:prog 64):=forall F(s t:state 64 F)be,mapped s ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->w2n be+120<dimword 64 ->evaluate(p,s)=(None,t) ->globals t=globals s/\memory t(be+n2w 32)%w=memory s(be+n2w 32)%w.
Lemma YbyE off e:40<=off<120 ->YbyD(panLang.Store(be_address off)e).
Proof. intros L F s t be M B Fit Run;split;[exact(proj2(Ybr _ _ _ _ Run))|].
apply(YtE s t(be_address off)e(be+n2w off)%w(w2n be+40)M(YbyC s be off B));[rewrite Yq by lia;lia|exact Run|rewrite Yq by lia;lia].
Qed.
Lemma YbyF p q:YbyD p ->YbyD q ->YbyD(Seq p q).
Proof. intros P Q F s t be M B Fit Run;destruct(Ya5 _ _ _ _ Run)as(u&X&Y);destruct(P F s u be M B Fit X)as(G&W);destruct(Q F u t be(YI _ _ _ _ X M)ltac:(rewrite G;exact B)Fit Y)as(Gt&Wt);split;congruence. Qed.
Lemma YbyG:YbyD YbyB.
Proof. repeat first[apply YbyF|apply YbyE;lia|solve[intros F s t be M B Fit E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;auto]]. Qed.
Theorem YbyH {F}(s t:state 64 F)be hdr key:mapped s ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->Ya s(strlit "hdr")hdr ->w2n be+120<dimword 64 ->memory s(hdr+n2w 24)%w=panSem.Word key ->evaluate(Seq Yby9 YbyB,s)=(None,t) ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\memory t(be+n2w 32)%w=panSem.Word key.
Proof.
intros M B H Fit K Run;destruct(Ya5 _ _ _ _ Run)as(u&Put&Rest).
pose proof(proj1(copy_address_value s u _ _ _ _ key(YbyC _ _ _ B)(Ybj _ _ _ _ H)K Put))as Cell.
pose proof(proj2(Ybr _ _ _ _ Put))as G;assert(Bu:FLOOKUP(globals u)(strlit "be")=Some(ValWord be))by(rewrite G;exact B).
destruct(YbyG F u t be(YI _ _ _ _ Put M)Bu Fit Rest)as(Gt&Keep);split;[rewrite Gt;exact Bu|rewrite Keep;exact Cell].
Qed.
End QaGT.
Module QaGU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qdy Qg2 QtU QbN Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaZ.
Import asm.
Import QxR Qep.
Definition YbyI(p:prog 64):=match p with Seq(panLang.Store(Op Add[Var Local dst;panLang.Const off])(Op Add[Var Local src;panLang.Const delta]))_=>bool_decide(dst=strlit "h") &&bool_decide(src=strlit "raw") &&(w2n off=?24)&&(w2n delta=?32)|_=>false end.
Definition YbyJ:=match prefix_target YbyI[]byte_tail with Some q=>q|_=>panLang.Skip end.
Definition YbyK:=match YgG with Dec _ _ _(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition YbyL:=spine_route Yb9T YbyK.
Definition YbyM:=spine_route YbyI byte_tail.
Definition YbyN:=YLk(seq_second::YbyM)YbyI.
Example raw_header_route:unique_route(declaration_tail::declaration_tail::YbyL)YbyN YgG(Seq Yb9U byte_tail) /\ slot_route(strlit "raw")YbyL YbyK=true/\ unique_route(seq_second::YbyM)YbyI(Seq Yb9U byte_tail)YbyJ/\ slot_route(strlit "raw")YbyM byte_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaGU.
Module QaGV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qaa Qbe QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qpy QaA QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaY Qaa QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Lemma YbyO {F}(s t:state 64 F)ret:evaluate(Yh guestFn_ssz_fail,s)<>(Some(panSem.Return ret),t).
Proof.
intro E;change(evaluate(Seq(Raise(strlit "SszErr")(loc "code"))(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP(eshapes s)_),(eval s(loc "code"));try discriminate;destruct(_&&_)%bool;discriminate.
Qed.
Definition YbyP:prog 64:=If(Cmp Lower(loc "len")(panLang.Const(n2w 540)))(discard "ssz_fail"[panLang.Const(n2w 50)])panLang.Skip.
Lemma YbyQ {F}(s t:state 64 F)ret n:code s=Yi ->Ya s(strlit "len")n ->evaluate(decoder,s)=(Some(panSem.Return ret),t) ->540<=w2n n.
Proof.
intros C Len Run;set(tail:=match decoder with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq YbyP tail,s)=(Some(panSem.Return ret),t))in Run.
destruct(YaG YbyP tail s t ret eq_refl Run)as(u&Gate&_).
unfold YbyP,loc in Gate;rewrite evaluate_eqn in Gate;cbn[evaluate_body eval]in Gate;rewrite Len in Gate;cbn[ValWord word_cmp]in Gate;rewrite word_lo_w2n in Gate;change(w2n(n2w 540:word 64))with 540 in Gate.
destruct(N.ltb_spec(w2n n)540)as[Low|Good]in Gate;[|lia].
change(evaluate(discard "ssz_fail"[panLang.Const(n2w 50)],s)=(None,u))in Gate.
destruct(YbP _ _ _ _ _ Gate Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Body&_).
assert(Fn:FLOOKUP Yi(strlit "ssz_fail")=Some([(strlit "code",One)],(Yh guestFn_ssz_fail,One)))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
exfalso;eapply YbyO;exact Body.
Qed.
Lemma YbyR {F}(s t:state 64 F)ret(raw n bound:word 64):code s=Yi ->Ya s(strlit "len")n ->evaluate(decoder,s)=(Some(panSem.Return ret),t) ->w2n raw+w2n n<=w2n bound ->w2n(raw+n2w 32)%w+27<=w2n bound.
Proof. intros C L E Fit;pose proof(YbyQ s t ret n C L E);rewrite Yq by(pose proof(w2n_lt bound);lia);lia. Qed.
End QaGV.
Module QaGW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR QgI.
Import list.
Import option.
Definition YbyS(bits:N)(e:exp 64):=forall F(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w/\w2n w<2^bits.
Lemma YbyT x y bits:0<bits ->x<2^bits ->y<2^bits ->N.lor x y<2^bits.
Proof.
intros B X Y;destruct(N.eq_dec x 0)as[->|Nx];[rewrite N.lor_0_l;exact Y|].
destruct(N.eq_dec y 0)as[->|Ny];[rewrite N.lor_0_r;exact X|].
destruct(N.eq_dec(N.lor x y)0)as[->|Nz];[lia|].
apply(proj2(N.log2_lt_pow2(N.lor x y)bits ltac:(lia)));rewrite N.log2_lor;apply N.max_lub_lt;[apply(proj1(N.log2_lt_pow2 x bits ltac:(lia))),X|apply(proj1(N.log2_lt_pow2 y bits ltac:(lia))),Y].
Qed.
Lemma YbyU e:YbyS 8(LoadByte e).
Proof.
intros F s v V;cbn[eval]in V;destruct(eval s e)as[[[a]| | ]|]in V;try discriminate V.
destruct(mem_load_byte _ _ _ _)as[x|]in V;try discriminate V;injection V as<-.
exists(w2w x);split;[reflexivity|unfold w2w;rewrite w2n_n2w;pose proof(w2n_lt x)as X;change(w2n x<256)in X;rewrite N.mod_small;[exact X|change(w2n x<18446744073709551616);lia]].
Qed.
Lemma YbyV e bits shift:shift<64 ->YbyS bits e ->YbyS(bits+shift)(panLang.Shift ast.Lsl e(panLang.Const(n2w shift))).
Proof.
intros Small Bound F s v V;cbn[eval]in V;destruct(eval s e)as[x|]eqn:First in V;try discriminate V.
destruct(Bound F s x First)as(w& -> &Fit);change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl w(w2n(n2w shift:word 64)))=Some v)in V;rewrite w2n_n2w,N.mod_small in V by(change(shift<18446744073709551616);lia).
unfold wordLang.word_sh in V;change(dimindex 64)with 64 in V;rewrite(proj2(N.leb_gt _ _)Small)in V;rewrite andb_false_r in V;injection V as<-.
exists(word_lsl w shift);split;[reflexivity|unfold word_lsl;change(dimindex 64-1)with 63;destruct(N.ltb_spec 63 shift);[lia|]].
rewrite w2n_n2w,N.pow_add_r;eapply N.le_lt_trans;[apply N.mod_le;discriminate|apply N.mul_lt_mono_pos_r;[pose proof(N.pow_nonzero 2 shift ltac:(discriminate));lia|exact Fit]].
Qed.
Lemma YbyW small big e:small<=big ->YbyS small e ->YbyS big e.
Proof. intros Le B F s v V;destruct(B F s v V)as(w& -> &W);exists w;split;[reflexivity|eapply N.lt_le_trans;[exact W|apply N.pow_le_mono_r;lia]]. Qed.
Lemma YbyX {F}(s:state 64 F)bits es:0<bits ->List.Forall(YbyS bits)es ->forall ws,extra.OPT_MMAP(eval s)es=Some ws ->exists words0,ws=map ValWord words0/\ w2n(FOLDR word_or(n2w 0)words0:word 64)<2^bits.
Proof.
intros B All;induction All as[|e es E Rest IH];intros ws V;cbn[extra.OPT_MMAP]in V.
- injection V as<-;exists[];split;[reflexivity|change(0<2^bits);pose proof(N.pow_nonzero 2 bits ltac:(discriminate));lia].
- destruct(eval s e)as[v|]eqn:Ev in V;try discriminate V;destruct(extra.OPT_MMAP(eval s)es)as[tail|]eqn:T in V;try discriminate V;injection V as<-.
destruct(E F s v Ev)as(w& -> &W);destruct(IH tail T)as(words0& -> &Fold).
exists(w::words0);split;[reflexivity|cbn[FOLDR];unfold word_or at 1;rewrite w2n_n2w;eapply N.le_lt_trans;[apply N.mod_le;discriminate|apply YbyT;assumption]].
Qed.
Lemma YbyY es bits:0<bits ->List.Forall(YbyS bits)es ->YbyS bits(Op Or es).
Proof.
intros B All F s v V;cbn[eval]in V;destruct(extra.OPT_MMAP(eval s)es)as[ws|]eqn:E in V;try discriminate V.
destruct(YbyX s bits es B All ws E)as(words0& -> &W).
destruct(EVERY _ _)in V;try discriminate V.
assert(Ids:MAP(fun x:panSem.v 64=>match x with Val(Word w)=>w|_=>ARB end)(map ValWord words0)=words0)by(clear -words0;induction words0 as[|w ws IH];[reflexivity|cbn[MAP map ValWord];f_equal;exact IH]).
rewrite Ids in V;injection V as<-;eexists;split;[reflexivity|exact W].
Qed.
End QaGW.
Module Q4g.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM Qdh QaX QaN Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy Qbg QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QU.
Import asm.
Import QxR QgI.
Import list.
Import QaGW.
Definition YbyZ:=Yh guestFn_ssz_split_var_list.
Definition Ybya:=match declaration_named(strlit "first")YbyZ with Some p=>p|_=>panLang.Skip end.
Definition Ybyb:=match Ybya with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition Ybyc:=match Ybya with Dec _ _ _ b=>b|_=>panLang.Skip end.
Example installed_split_first:YbyS 32 Ybyb.
Proof.
apply YbyY;[reflexivity|].
constructor;[apply(YbyW 8 32);[lia|apply YbyU]|].
constructor;[apply(YbyW(8+8)32);[lia|apply YbyV;[reflexivity|apply YbyU]]|].
constructor;[apply(YbyW(8+16)32);[lia|apply YbyV;[reflexivity|apply YbyU]]|].
constructor;[apply(YbyW(8+24)32);[lia|apply YbyV;[reflexivity|apply YbyU]]|constructor].
Qed.
Definition Ybyd:=match declaration_named(strlit "count")Ybyc with Some(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition Ybye:=match find_binding(strlit "arr")Ybyd with Some p=>p|_=>panLang.Skip end.
Definition Ybyf(p:prog 64):=match p with DecCall k _ f[Panop Mul[Var Local n;panLang.Const stride]] (Dec i _ _(Dec prev _ _ _))=>bool_decide(k=strlit "arr")&&bool_decide(f=strlit "alloc")&&bool_decide(n=strlit "count")&&(w2n stride=?16)&&bool_decide(prev=strlit "prev")|_=>false end.
Lemma Ybyg:unique_route[declaration_tail;seq_second;declaration_tail;seq_second]Ybyf Ybya Ybye.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ybyh {F}(start last:state 64 F):code start=Yi ->reached QG.entry_call start Ybye last ->exists count,Ya last(strlit "count")count/\w2n count<1073741824.
Proof.
intros C At;destruct(YeX _ _ _ _ _ _ Ybyg C At)as(s&Site&q1&u& [= <-] &D1&q2&v& [= <-] &Guard&q3&w& [= <-] &D2&q4&z& [= <-] &Lim&_& ->).
inversion D1;subst;inversion Guard;subst;inversion D2;subst;inversion Lim;subst.
lazymatch goal with V:eval s _=Some ?v|-_=>destruct(installed_split_first F s v V)as(first& -> &Small)end.
lazymatch goal with V:eval ?st(panLang.Shift _ _ _)=Some ?v|-_=>assert(I:Ya st(strlit "first")first)by(unfold Ya;lazymatch goal with G:evaluate(?guard,?u)=(None,st)|-_=>rewrite(QaN.Ybg(strlit "first")guard eq_refl u st _ G Logic.I);apply YaS end);cbn[eval]in V;rewrite I in V;injection V as<- end.
exists(word_lsr first 2);split.
- unfold Ya;lazymatch goal with E:evaluate(?guard,_)=(None,?st)|-FLOOKUP(locals ?st)_=_=>rewrite(QaN.Ybg(strlit "count")guard eq_refl _ _ _ E Logic.I);apply YaS end.
- rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in Small;lia.
Qed.
End Q4g.
Module Q3a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QdV Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QhC QaQ Qaa QU.
Import asm.
Import QxR QdV.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import QhC Qaa QdV.
Definition Ybyi(k:mlstring):exp 64:=Op Add[loc "arr";Panop Mul[Op Sub[Var Local k;panLang.Const(n2w 1)];panLang.Const(n2w 16)];panLang.Const(n2w 8)].
Lemma Ybyj {F}(s:state 64 F)k arr j:Ya s(strlit "arr")arr ->Ya s k(n2w j) ->eval s(Ybyi k)=Some(ValWord((arr-n2w 8)+n2w(j*16))%w).
Proof.
intros A I;cbn[Ybyi loc eval extra.OPT_MMAP];rewrite A,I.
change(Some(ValWord(arr+(((n2w j-n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((arr-n2w 8)+n2w(j*16))%w)).
rewrite<-word_mul_n2w;assert(W:(arr+(((n2w j-n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w=((arr-n2w 8)+n2w j*n2w 16)%w)by stack_removeProof.wring;rewrite W;reflexivity.
Qed.
Definition Ybyk {F}(s t:state 64 F) (arr:word 64):=forall a,w2n a+16<=w2n arr ->memory t a=memory s a.
Lemma Ybyl {F}(s t:state 64 F)k e arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s k(n2w j) ->8<=w2n arr<=w2n Yy ->j<1073741824 ->evaluate(panLang.Store(Ybyi k)e,s)=(None,t) ->Ybyk s t arr.
Proof.
intros M A I Range J Run;pose proof(Ybyj s k arr j A I)as Addr.
assert(P:w2n(arr-n2w 8)%w=w2n arr-8)by(rewrite word_sub_w2n by(apply WORD_LS;exact(proj1 Range));reflexivity).
intros a Low;apply(YtE s t(Ybyi k)e _(w2n arr-8)M Addr);[rewrite Yq by(change(w2n Yy)with 2952790016 in Range;change(dimword 64)with 18446744073709551616;lia);lia|exact Run|lia].
Qed.
Lemma Ybym {F}(s t:state 64 F)e arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->w2n arr<=w2n Yy ->j<1073741824 ->evaluate(panLang.Store(indexed_address(strlit "arr")(strlit "i")16)e,s)=(None,t) ->Ybyk s t arr.
Proof.
intros M A I Fit J Run;intros a Low;apply(YtE s t(indexed_address(strlit "arr")(strlit "i")16)e _(w2n arr)M(Yvy _ _ _ _ _ _ A I));[unfold Yg1;rewrite word_mul_n2w,Yq by(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia);lia|exact Run|lia].
Qed.
End Q3a.
Module Q2t.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QaN Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy Qbg QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QhC QaQ QaZ QU QbC.
Import asm.
Import QaC QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV QfV Qbf Qa6l.
Import QhC Qdo Q4g Q3a.
Definition Ybyn:=match Ybye with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition split_row:=match Ybyn with Dec _ _ _(Dec _ _ _(Seq(While _ row)_))=>row|_=>panLang.Skip end.
Definition YPb:=Cmp Less(loc "i")(loc "count"):exp 64.
Definition Ybyo:=panLang.Store(Ybyi(strlit "i"))(Op Sub[loc "o";loc "prev"]).
Definition Ybyp:prog 64:=If(Cmp Less(panLang.Const(n2w 0))(loc "i"))Ybyo panLang.Skip.
Definition Ybyq:=panLang.Store(indexed_address(strlit "arr")(strlit "i")16)(Op Add[loc "p";loc "o"]).
Definition Ybyr:=match split_row with Dec _ _ _(Seq g _)=>g|_=>panLang.Skip end.
Definition Ybys:=match split_row with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Lemma Ybyt:split_row=Dec(strlit "o")One Ybys(Seq Ybyr(Seq Ybyp(Seq Ybyq(Seq(panLang.Assign Local(strlit "prev")(loc "o"))(panLang.Assign Local(strlit "i")(increment(strlit "i")(n2w 1))))))).
Proof. reflexivity. Qed.
Lemma Ybyu {F}(s t:state 64 F)arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->8<=w2n arr<=w2n Yy ->j<1073741824 ->evaluate(Ybyp,s)=(None,t) ->Ybyk s t arr.
Proof.
intros M A I Fit J E;unfold Ybyp in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s(Cmp Less(panLang.Const(n2w 0))(loc "i")))as[[[w]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[exact(Ybyl s t _ _ arr j M A I Fit J E)|rewrite evaluate_eqn in E;injection E as<-;intros a _;reflexivity].
Qed.
Theorem Ybyv {F}(s t:state 64 F)arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->8<=w2n arr<=w2n Yy ->j<1073741824 ->evaluate(split_row,s)=(None,t) ->Ybyk s t arr/\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros M A I Fit J Run;pose proof Run as Orig;rewrite Ybyt in Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(o&last&Ov&Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Ya5 _ _ _ _ Body)as(u&Check&Rest);destruct(Ya5 _ _ _ _ Rest)as(v&Maybe&R);destruct(Ya5 _ _ _ _ R)as(z&Put&Bumps).
assert(Me:mapped en)by exact M.
pose proof(YdJ _(Yt3 3)Ybyr eq_refl en u _(proj1 Me)Check)as Data.
assert(Ae:Ya en(strlit "arr")arr)by(apply Yat;[discriminate|exact A]);assert(Ie:Ya en(strlit "i")(n2w j))by(apply Yat;[discriminate|exact I]).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaN.Ybg _ Ybyr eq_refl _ _ _ Check Logic.I);exact Ae).
assert(Iu:Ya u(strlit "i")(n2w j))by(unfold Ya;rewrite(QaN.Ybg _ Ybyr eq_refl _ _ _ Check Logic.I);exact Ie).
assert(Av:Ya v(strlit "arr")arr)by(unfold Ya;rewrite(QaN.Ybg _ Ybyp eq_refl _ _ _ Maybe Logic.I);exact Au).
assert(Iv:Ya v(strlit "i")(n2w j))by(unfold Ya;rewrite(QaN.Ybg _ Ybyp eq_refl _ _ _ Maybe Logic.I);exact Iu).
pose proof(YI _ _ _ _ Check Me)as Mu;pose proof(Ybyu u v arr j Mu Au Iu Fit J Maybe)as P.
pose proof(Ybym v z _ arr j(YI _ _ _ _ Maybe Mu)Av Iv(proj2 Fit)J Put)as W.
destruct(Ya5 _ _ _ _ Bumps)as(y&Prev&Next);destruct(Yc5 _ _ _ _ Prev)as(pv&Pv& ->);destruct(Yc5 _ _ _ _ Next)as(iv&Iv0& ->).
split.
- intros a Low;change(memory z a=memory s a);rewrite W,P by exact Low;pose proof(f_equal fst Data)as D;change(memory u=memory s)in D;rewrite D;reflexivity.
- pose proof(YhI(strlit "i")split_row 1 eq_refl s _ I)as N;rewrite Orig in N;rewrite word_add_n2w in N;exact N.
Qed.
End Q2t.
Module Q5i.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QaN Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qd0 Qf0 QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Qd0.
Lemma Ybyw {F}(s:state 64 F)j n:Ya s(strlit "i")(n2w j) ->Ya s(strlit "count")(n2w n) ->j<=n ->n<1073741824 ->eval s YPb=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I C Le Small;cbn[YPb loc eval];rewrite I,C;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem Ybyx {F} arr n:forall j(s t:state 64 F),mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "count")(n2w n) ->8<=w2n arr<=w2n Yy ->j<=n ->n<1073741824 ->evaluate(While YPb split_row,s)=(None,t) ->Ybyk s t arr.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t M A I C Fit J N Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybyw s j n I C J N)in Run.
destruct(N.ltb_spec j n)as[Lt|Done]in Run.
2:{ cbn in Run;injection Run as<-;intros a _;reflexivity. }
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfU split_row eq_refl _ _ _ Row)as Flow;destruct r;try discriminate;contradiction. }
destruct(Ybyv(dec_clock s)u arr j M A I Fit ltac:(lia)Row)as(W&Id).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaN.Ybg(strlit "arr")split_row eq_refl _ _ _ Row Logic.I);exact A).
assert(Cu:Ya u(strlit "count")(n2w n))by(unfold Ya;rewrite(QaN.Ybg(strlit "count")split_row eq_refl _ _ _ Row Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
pose proof(IH(clock u)ltac:(lia) (j+1)u eq_refl t(YI _ _ _ _ Row M)Au Id Cu Fit ltac:(lia)N Run)as Rest.
intros a L;exact(eq_trans(Rest a L)(W a L)).
Qed.
End Q5i.
Module QaGX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QaN Qa2 Qax Qa7 Qad Qam Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qa1 Qg2 QtU Qpy Qbg QaA QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qd0 Qf0 QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q4g Q3a Q2t Qd0 Q5i Qa1.
Definition Ybyy:=panLang.Store(Ybyi(strlit "count"))(Op Sub[loc "len";loc "prev"]).
Definition Ybyz:=panLang.Return(panLang.RStruct[loc "arr";loc "count"]).
Lemma Ybz0:Ybyn=Dec(strlit "i")One(panLang.Const(n2w 0))(Dec(strlit "prev")One(loc "first")(Seq(While YPb split_row)(Seq Ybyy Ybyz))).
Proof. reflexivity. Qed.
Lemma Ybz1 {F}(s t:state 64 F)ret arr n:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "count")(n2w n) ->8<=w2n arr<=w2n Yy ->n<1073741824 ->evaluate(Ybyn,s)=(Some(panSem.Return ret),t) ->Ybyk s t arr.
Proof.
intros M A C Fit N Run;rewrite Ybz0 in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i&u& [= <-] &U& ->).
destruct(returned_decl _ _ _ _ _ _ _ U)as(prev&v&P&V& ->).
lazymatch type of V with evaluate(_,?st)=_=>set(en:=st)in V end.
assert(Ae:Ya en(strlit "arr")arr)by(apply Yat;[discriminate|apply Yat;[discriminate|exact A]]).
assert(Ce:Ya en(strlit "count")(n2w n))by(apply Yat;[discriminate|apply Yat;[discriminate|exact C]]).
assert(I:Ya en(strlit "i")(n2w 0))by(apply Yat;[discriminate|apply YaS]).
destruct(QaA.YdO(While YPb split_row)_ _ _ _(fun st fin r E=>YfU(While YPb split_row)eq_refl st fin(Some(panSem.Return r))E)V)as(z&Loop&Finish).
pose proof(Ybyx arr n 0 en z M Ae I Ce Fit(N.le_0_l _)N Loop)as Keep.
assert(Az:Ya z(strlit "arr")arr)by(unfold Ya;rewrite(QaN.Ybg(strlit "arr") (While YPb split_row)eq_refl _ _ _ Loop Logic.I);exact Ae).
assert(Cz:Ya z(strlit "count")(n2w n))by(unfold Ya;rewrite(QaN.Ybg(strlit "count") (While YPb split_row)eq_refl _ _ _ Loop Logic.I);exact Ce).
destruct(Yc4 _ _ _ _ _ _ Finish)as(last&Put&End).
pose proof(Ybyl z last _ _ arr n(YI _ _ _ _ Loop M)Az Cz Fit N Put)as W.
unfold Ybyz in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval last _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _<-|discriminate End];intros a L;change(memory last a=memory s a);exact(eq_trans(W a L)(Keep a L)).
Qed.
Theorem Ybz2 {F}(s t:state 64 F)ret arr n:mapped s ->Yn s arr ->8<=w2n arr<=w2n Yy ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->evaluate(Ybye,s)=(Some(panSem.Return ret),t) ->Ybyk s t arr.
Proof.
intros M H Fit Count N Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&u&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(Yd8 st u _ val(proj1 M)eq_refl Call)as(h&Hp&_&_& -> &Mem&_)end.
change(Yn s h)in Hp;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in Tail end.
assert(Ce:Ya en(strlit "count")(n2w n))by(apply Yat;[discriminate|exact Count]).
pose proof(Ybz1 en last ret arr n(YI _ _ _ _ Call M) (YaS _ _ _)Ce Fit N Tail)as W.
intros a L;change(memory last a=memory s a);rewrite W by exact L;exact(f_equal(fun mem=>mem a)Mem).
Qed.
End QaGX.
Module QaGY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qad Qaj Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QfX Qg2 QtU Qbl QcA Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QaZ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV QfV Qbf Qa6l.
Import Q4g Q3a Q2t Q5i QaGX.
Definition Ybz3:=match YbyZ with Seq g _=>g|_=>panLang.Skip end.
Definition YX2:=match YbyZ with Seq _ p=>p|_=>panLang.Skip end.
Lemma Ybz4:prefix_target Ybyf[]YX2=Some Ybye.
Proof. reflexivity. Qed.
Theorem Ybz5 {F}(start s t:state 64 F)ret arr:mapped start ->mapped s ->reached QG.entry_call start YbyZ s ->Yn s arr ->8<=w2n arr<=w2n Yy ->evaluate(YbyZ,s)=(Some(panSem.Return ret),t) ->Ybyk s t arr.
Proof.
intros Ms M Site H Fit Run;pose proof(proj1 Ms)as Cs;change(evaluate(Seq Ybz3 YX2,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ybz3,s))as[r u]eqn:G in Run.
pose proof(YdJ _(Yt3 3)Ybz3 eq_refl s u r(proj1 M)G)as MG.
destruct r as[r|]in G,MG,Run.
{ injection Run as _<-;intros a _;exact(f_equal(fun obs=>fst obs a)MG). }
assert(Su:reached QG.entry_call start YX2 u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ G)]).
destruct(Yhh _ _ _ _ Ybz4 _ _ _ _ _ Su Run)as(b&last&P&At&_&Body).
destruct(YfS _ _ _ _ _ P)as(pre&Cut&Before).
pose proof(YI _ _ _ _ G M)as Mu.
pose proof(YdJ _(Yt3 3) (before_mark Ybyf YX2)eq_refl u pre _(proj1 Mu)Cut)as Clean.
assert(B:Yx b=Yx s)by(exact(eq_trans(eq_sym Before)(eq_trans Clean MG))).
assert(Hb:Yn b arr)by(unfold Yn;rewrite(f_equal snd B:globals b=globals s);exact H).
destruct(Ybyh start b Cs At)as(cnt&Count&Limit).
rewrite<-(n2w_w2n cnt)in Count.
assert(Mb:mapped b)by exact(path_mapped _ _ _ _ Ms At).
pose proof(Ybz2 b last ret arr(w2n cnt)Mb Hb Fit Count Limit Body)as W.
destruct(YsJ _ _ _ _ _ P _ _ Body)as(z&R&Out);rewrite Run in R;injection R as<-.
intros a L;rewrite(f_equal fst Out:memory t=memory last),W by exact L;exact(f_equal(fun obs=>fst obs a)B).
Qed.
End QaGY.
Module QaGZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaZ.
Import asm.
Import QxR Qep.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV.
Definition Ybz6(p:prog 64):=match p with Seq(panLang.Store(Op Add[Var Local k;panLang.Const off])(Var Local src))_=>bool_decide(k=strlit "pl") &&(w2n off=?0)&&bool_decide(src=strlit "p")|_=>false end.
Definition Ybz7:=marked_tail Ybz6 decoder.
End QaGZ.
Module Q1U.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qax Qa7 Qaj Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV QfV Qbf Qdb Qa6l Qpo.
Lemma Ybz8 {F}(s t:state 64 F)r b:code s=Yi ->Ya s(strlit "b")b ->b<>n2w 0 ->evaluate(Yh guestFn_udivmod,s)=(r,t) ->Yx t=Yx s.
Proof.
intros C B NZ E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yb5S,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb5S Yh guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[word_cmp ValWord];rewrite(bool_decide_eq_false_2(b=n2w 0)NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(YgH no_reads Yh3(Seq Yb5T Yb5R)eq_refl s t r C E).
Qed.
Lemma Ybz9 {F}:@Y59 F(Yh guestFn_ssz_check_offsets).
Proof. apply(YdJ _(Yt3 3)_);vm_compute;reflexivity. Qed.
Definition YbzA:=match Yh guestFn_ssz_fixed_list_count with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem YbzB {F}(s t:state 64 F)ret size:code s=Yi ->Ya s(strlit "sz")size ->size<>n2w 0 ->evaluate(Yh guestFn_ssz_fixed_list_count,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros C Size Nonzero E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Body&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args;destruct(FLOOKUP(locals s)(strlit "len"))as[v|]eqn:L in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Body with evaluate(_,?entry)=_=>pose proof(Ybz8 entry z _ size C eq_refl Nonzero Body)as D end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(YdJ _(Yt3 3)YbzA eq_refl st last _(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)Tail)as Rem end.
exact(eq_trans Rem D).
Qed.
End Q1U.
Module QaGa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX QaN Qa2 Qa7 Qam Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO QdV Qg2 QtU Qbl Qpy Qbg QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Qly QaZ Qaa QU.
Import asm.
Import QaC QxR QdV.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import Qaa QdV Q3a Q2t Q5i QaGY QaGZ Q1U Qly QgI.
Definition YbzC {F}(s:state 64 F)(keys:list mlstring):=forall k,List.In k keys ->forall v,FLOOKUP(locals s)k=Some v ->exists w,v=ValWord w.
Definition YbzD keys(p:prog 64):=forall F(s t:state 64 F)pl scratch,mapped s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n pl ->w2n pl+136<dimword 64 ->YbzC s keys ->evaluate(p,s)=(None,t) ->globals t=globals s/\memory t pl=memory s pl.
Lemma payload_protects_upper keys off e:0<off<136 ->YbzD keys(panLang.Store(increment(strlit "pl")(n2w off))e).
Proof.
intros O F s t pl scratch M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybr _ _ _ _ Put))|].
eapply(YtE s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybj _ _ _ _ Pl));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Definition YbzE(off:N):exp 64:=if off=?0 then Var Global(strlit "ssz_offs")else Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w off)].
Lemma payload_scratch_store keys off k:off<32 ->List.In k keys ->YbzD keys(panLang.Store(YbzE off)(Var Local k)).
Proof.
intros Off InK F s t pl scratch M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybr _ _ _ _ Put))|].
destruct(Yvb _ _ _ _ Put)as(v&V);destruct(Words k InK v V)as(w& ->).
assert(D:eval s(YbzE off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold YbzE;destruct(N.eqb_spec off 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn[eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
apply(Yac0 _ _ _ _ _ _ D V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
Lemma payload_readonly keys p:arithmetic_read_only(arithmetic_reader 5)p=true ->YbzD keys p.
Proof. intros H F s t pl scratch M _ _ _ _ _ E;pose proof(YdJ _(Yb3 5)p H s t None(proj1 M)E)as Eq;split;[exact(f_equal snd Eq)|exact(f_equal(fun obs=>fst obs pl)Eq)]. Qed.
Lemma payload_prefix_seq keys x y:(forall k,QaN.framed k x=true) ->YbzD keys x ->YbzD keys y ->YbzD keys(Seq x y).
Proof.
intros Frame X Y F s t pl scratch M P Sc Before Fit W E;destruct(Ya5 _ _ _ _ E)as(u&H&T).
destruct(X F s u pl scratch M P Sc Before Fit W H)as(G&Mem).
assert(L:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intro k;exact(QaN.Ybg k x(Frame k)_ _ _ H Logic.I)).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
assert(Wu:YbzC u keys)by(intros k K v;rewrite L;apply W,K).
destruct(Y F u t pl scratch(YI _ _ _ _ H M)Pu ltac:(rewrite G;exact Sc)Before Fit Wu T)as(Gt&M2);split;congruence.
Qed.
Lemma payload_prefix_declare keys k sh op args body:k<>strlit "pl" ->YbzD(k::keys)body ->YbzD keys(Dec k sh(Op op args)body).
Proof.
intros Diff Inner F s t pl scratch M P Sc Below Fit W E;destruct(Yd3 _ _ _ _ _ _ E)as(v&u&Ev&Body& ->).
destruct(Yyk s op args v Ev)as(w& ->).
assert(Wb:YbzC(set_var k(ValWord w)s)(k::keys)).
{ intros nm[<-|InK]v V;cbn[locals set_var set_locals]in V;rewrite FLOOKUP_UPDATE in V.
- destruct(decide(k=k))in V;[injection V as<-;exists w;reflexivity|congruence].
- destruct(decide(k=nm))as[->|Ne];[injection V as<-;eauto|exact(W nm InK v V)]. }
exact(Inner F(set_var k(ValWord w)s)u pl scratch M(Yat _ _ _ _ _ Diff P)Sc Below Fit Wb Body).
Qed.
Definition YbzF:=YfK "txs".
Definition YbzG:=before_mark YbzF Ybz7.
Theorem YbzH:YbzD[]YbzG.
Proof.
repeat first[apply payload_prefix_seq;[intro;reflexivity| |]|apply payload_prefix_declare;[discriminate|]|apply payload_protects_upper;lia|apply(payload_scratch_store _ 0);[lia|cbn;auto]|apply(payload_scratch_store _ 8);[lia|cbn;auto]|apply(payload_scratch_store _ 16);[lia|cbn;auto]|apply(payload_scratch_store _ 24);[lia|cbn;auto]|apply payload_readonly;vm_compute;reflexivity].
Qed.
End QaGa.
Module QaGb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM Qdh QaX Qa2 Qax Qa7 Qam Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QeM QaO QdV Qlg Qg2 QtU Qpy Qbg QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaZ Qaa QU.
Import asm.
Import QxR QdV.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Qaa QdV Q3a Q2t Q5i QaGY QaGZ Q1U QgI.
Definition YbzI(p:prog 64):=forall F(s t:state 64 F)pl ret,mapped s ->Ya s(strlit "pl")pl ->w2n pl+136<dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t pl=memory s pl.
Lemma payload_return_base:YbzI(panLang.Return(loc "pl")).
Proof. intros F s t pl ret M P Fit E;pose proof(Yvs _ _ _ _ E)as V;change(FLOOKUP(locals s)(strlit "pl")=Some ret)in V;rewrite P in V;injection V as<-;apply YOg in E;subst;auto. Qed.
Lemma payload_upper_step {F} off e(s t:state 64 F)pl:mapped s ->Ya s(strlit "pl")pl ->0<off<136 ->w2n pl+136<dimword 64 ->evaluate(panLang.Store(increment(strlit "pl")(n2w off))e,s)=(None,t) ->Ya t(strlit "pl")pl/\memory t pl=memory s pl.
Proof.
intros M P O Fit Put;split;[unfold Ya;rewrite(proj1(Ybr _ _ _ _ Put));exact P|].
apply(YtE s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybj _ _ _ _ P));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Lemma payload_upper_cons off e p:0<off<136 ->YbzI p ->YbzI(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)p).
Proof.
intros Off Tail F s t pl ret M P Fit E;destruct(Yc4 _ _ _ _ _ _ E)as(u&Put&End).
destruct(payload_upper_step off e s u pl M P Off Fit Put)as(Pu&W).
destruct(Tail F u t pl ret(YI _ _ _ _ Put M)Pu Fit End);split;congruence.
Qed.
Definition YbzJ:=match find_binding(strlit "nwd")(Yh guestFn_decode_payload)with Some(DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Example installed_payload_upper:YbzI YbzJ.
Proof. repeat first[apply payload_upper_cons;[lia|]|apply payload_return_base]. Qed.
Definition YbzK:=match find_binding(strlit "txs")(Yh guestFn_decode_payload)with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Lemma YbzL:YbzI YbzK.
Proof.
intros F s t pl ret M P Fit E;destruct(Yc4 _ _ _ _ _ _ E)as(u&Put&Rest);destruct(Yc4 _ _ _ _ _ _ Rest)as(v&Put2&Bind).
destruct(payload_upper_step 32 _ s u pl M P ltac:(lia)Fit Put)as(Pu&Wu);pose proof(YI _ _ _ _ Put M)as Mu.
destruct(payload_upper_step 40 _ u v pl Mu Pu ltac:(lia)Fit Put2)as(Pv&Wv);pose proof(YI _ _ _ _ Put2 Mu)as Mv.
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&rt&val&z&last&Args&Look&Body&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in Args;let e:=match type of Args with context[eval v ?e]=>e end in destruct(eval v e)as[x|]eqn:X in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(YbzB st z val(n2w 44) (proj1 Mv)eq_refl ltac:(discriminate)Body)as MG end.
set(bound:=set_var(strlit "nwd")val(set_locals(locals v)z)).
change(evaluate(YbzJ,bound)=(Some(panSem.Return ret),last))in Tail.
assert(Mb:mapped bound)by exact(YI _ _ _ _ Body Mv).
assert(Pb:Ya bound(strlit "pl")pl)by(apply Yat;[discriminate|exact Pv]).
destruct(installed_payload_upper F bound last pl ret Mb Pb Fit Tail)as(Eq&W).
split;[exact Eq|change(memory last pl=memory s pl);rewrite W;change(memory z pl=memory s pl);rewrite(f_equal fst MG:memory z=memory v);congruence].
Qed.
End QaGb.
Module QaGc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM Qdh QaX Qa2 Qax Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QfX Qg2 QtU QcA Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q4g Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY.
Definition YbzM:=match find_binding(strlit "txs")(Yh guestFn_decode_payload)with Some p=>p|_=>panLang.Skip end.
Example payload_split_point:prefix_target YbzF[strlit "pl"]Ybz7=Some YbzM.
Proof. reflexivity. Qed.
Theorem YbzN {F}(start s t:state 64 F)pl scratch hp ret:mapped start ->reached QG.entry_call start Ybz7 s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n pl ->Yn s hp ->w2n pl+136<=w2n hp ->w2n hp<=w2n Yy ->evaluate(Ybz7,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t pl=memory s pl.
Proof.
intros M Site Pl Sc Below H Room Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yhh _ _ _ _ payload_split_point _ _ _ _ _ Site E)as(b&last&Path&R&Slots&Run).
destruct(YfS _ _ _ _ _ Path)as(pre&Cut&Data).
assert(Small:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YbzH F s pre pl scratch Ms Pl Sc Below Small ltac:(intros k Bad;contradiction)Cut)as(G&W).
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl;change(memory pre=memory b)in Mem;change(globals pre=globals b)in Gl.
assert(Hb:Yn b hp)by(unfold Yn;rewrite<-Gl,G;exact H).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Pl).
pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ R Run)as(vs&pc&ls&rt&val&z&last2&Args&Look&Visit&Call&Rc&Body).
assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(YbyZ,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Mb)in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as Eq;subst pc.
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Ybz5 start st z val hp M Mb Visit Hb ltac:(lia)Call pl ltac:(lia))as Keep end.
lazymatch type of Body with evaluate(_,?bound)=_=>assert(P:Ya bound(strlit "pl")pl)by(apply Yat;[discriminate|exact Pb]);destruct(YbzL F bound last2 pl ret(path_mapped _ _ _ _ M Rc)P Small Body)as(Out&End)end.
destruct(YsJ _ _ _ _ _ Path _ _ Run)as(final&Run2&D);rewrite E in Run2;injection Run2 as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs2&pc2&ls2&rt2&v2&z2&last3&Args2&Look2&Call2&Body2& ->).
rewrite Args in Args2;injection Args2 as<-;rewrite(proj1 Mb),Look in Look2;injection Look2 as<- <- <-.
rewrite Call in Call2;injection Call2 as<- <-;rewrite Body in Body2;injection Body2 as<-.
split;[exact Out|pose proof(f_equal fst D)as Dt;change(memory t=memory last2)in Dt;rewrite Dt;rewrite End;change(memory z pl=memory s pl);rewrite Keep;change(memory b pl=memory s pl);rewrite<-Mem;exact W].
Qed.
End QaGc.
Module QaGd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QaN Qa2 Qax Qa7 Qad Qam Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO QaK QaB Qg2 QtU Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV QfV Qbf Qa6l.
Import Q3a Q2t Q5i Q1U QgI QaGc QaGZ QaGY.
Theorem YbzO {F}(start s t:state 64 F)raw pl scratch ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_payload)s ->Ya s(strlit "p")raw ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n pl ->w2n pl<=w2n Yy ->evaluate(Yh guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t pl=panSem.Word raw.
Proof.
intros M Site P Hp Sc Below Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(tail:=match Yh guestFn_decode_payload with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq YbyP tail,s)=(Some(panSem.Return ret),t))in E.
destruct(YaG YbyP tail s t ret eq_refl E)as(a&Gate&Rest).
pose proof(YdJ _(Yt3 3)YbyP eq_refl s a _(proj1 Ms)Gate)as Data.
assert(Sa:reached QG.entry_call start tail a)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Gate)]).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Sa Rest)as(vs&pc&ls&rt&val&z&end_&Args&Look&Visit&Alloc&Bound&Stores).
injection Args as<-;pose proof(YI _ _ _ _ Gate Ms)as Ma.
unfold lookup_code in Look;rewrite(proj1 Ma),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(Yd8 st z(n2w 136)val(proj1 Ma)eq_refl Alloc)as(h&Ptr&Room&Lim& -> &Mem&G)end.
change(Yn a h)in Ptr;unfold Yn in Ptr,Hp;rewrite(f_equal snd Data:globals a=globals s),Hp in Ptr;injection Ptr as<-.
specialize(Room Fit);change(w2n pl+136<=w2n(Yac pl(n2w 136)))in Room.
lazymatch type of Stores with evaluate(_,?st)=_=>set(b:=st)in Stores,Bound end.
assert(Pl:Ya b(strlit "pl")pl)by apply YaS.
assert(Raw:Ya b(strlit "p")raw)by(apply Yat;[discriminate|change(Ya a(strlit "p")raw);unfold Ya;rewrite(QaN.Ybg(strlit "p")YbyP eq_refl _ _ _ Gate Logic.I);exact P]).
destruct(Yc4 _ _ _ _ _ _ Stores)as(u&Put&End).
pose proof(Ybj b(strlit "pl")pl(n2w 0)Pl)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbT b u _(loc "p")pl raw Dest Raw Put)as(_&Cell&_).
destruct(Ybr _ _ _ _ Put)as(L&G2).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact Pl).
assert(Gu:globals u=globals s|+ (strlit "heap_ptr",ValWord(Yac pl(n2w 136))))by(rewrite G2;change(globals b)with(globals z);rewrite G;change(globals a|+ (strlit "heap_ptr",ValWord(Yac pl(n2w 136)))=globals s|+ (strlit "heap_ptr",ValWord(Yac pl(n2w 136))));rewrite(f_equal snd Data:globals a=globals s);reflexivity).
assert(Su:reached QG.entry_call start Ybz7 u)by(eapply reached_child;[exact Bound|exact(seq_right_run _ _ _ _ Put)]).
destruct(YbzN start u end_ pl scratch(Yac pl(n2w 136))ret M Su Pu ltac:(rewrite Gu,FLOOKUP_UPDATE;exact Sc)Below ltac:(unfold Yn;rewrite Gu,FLOOKUP_UPDATE;reflexivity)Room Lim End)as(Rv&W).
destruct(Ybd _ _ _ _ _ _ _ _ Rest)as(args2&body2&loc2&sh2&val2&end2&final&Args2&Look2&Call2&Tail2& ->).
injection Args2 as<-;unfold lookup_code in Look2;rewrite(proj1 Ma),Yey in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst body2 loc2 sh2|discriminate Look2].
rewrite Alloc in Call2;injection Call2 as<- <-;unfold b in Stores;rewrite Stores in Tail2;injection Tail2 as<-;split;[exact Rv|change(memory end_ pl=panSem.Word raw);rewrite W;exact Cell].
Qed.
End QaGd.
Module QaGe.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QaN QZ Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import QaB Qa1 Qg2 QtU Qpy Qbg QaA QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaY Qiv QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import Q3a Q2t Q5i Qa1 QaGZ Q1U QgI QaGa QaGb QaGY Qa00 QTP.
Lemma YbzP {F}(s t:state 64 F)g err:code s=Yi ->evaluate(If g(discard "ssz_fail" [panLang.Const err])panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intros C G;rewrite evaluate_eqn in G;cbn[evaluate_body]in G.
destruct(eval s g)as[[[w]| | ]|]eqn:Test in G;try discriminate G.
destruct(decide(w=n2w 0))as[->|NZ];[exact Test|].
rewrite(bool_decide_eq_false_2 _ NZ)in G.
destruct(YbP _ _ _ _ _ G Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Body&_).
assert(Fn:FLOOKUP Yi(strlit "ssz_fail")=Some([(strlit "code",One)],(Yh guestFn_ssz_fail,One)))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
exfalso;eapply YbyO;exact Body.
Qed.
Lemma YbzQ {F}(s t:state 64 F)offs fixed ret:code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->evaluate(Ya2e,s)=(Some(panSem.Return ret),t) ->memory s offs=panSem.Word fixed.
Proof.
intros C O Fv E.
set(g:=Cmp NotEqual(panLang.Load One(loc "offs"))(loc "fixed"):exp 64).
change(evaluate(Seq(If g(discard "ssz_fail"[panLang.Const(n2w 12)])panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaG(If g(discard "ssz_fail"[panLang.Const(n2w 12)])panLang.Skip)_ _ _ _ eq_refl E)as(u&Gate&_).
pose proof(YbzP _ _ _ _ C Gate)as Test.
destruct(eval s(panLang.Load One(loc "offs")))as[[[w]| | ]|]eqn:Read.
2-4:change(match eval s(panLang.Load One(loc "offs"))with Some(Val(Word w))=>match eval s(loc "fixed")with Some(Val(Word y))=>Some(ValWord(if word_cmp NotEqual w y then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(ValWord(n2w 0:word 64)))in Test;rewrite Read in Test;discriminate Test.
- pose proof(YavB s _ _ _ Read Test)as Eq;change(Ya s(strlit "fixed")w)in Eq;unfold Ya in Eq,Fv;rewrite Fv in Eq;injection Eq as<-.
exact(YlY s(loc "offs")offs fixed O Read).
Qed.
Import QjB QaA.
Definition YbzR:=While(Cmp Less(loc "i")(loc "n"))Ya2d.
Theorem YbzS {F}(s t:state 64 F)offs fixed n ret:code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "n")n ->n<>n2w 0 ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->memory s offs=panSem.Word fixed.
Proof.
intros C O Fix N NZ E.
change(evaluate(Seq Ya2c(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YbzR Ya2e)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(Ya2c,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn[evaluate_body eval loc];rewrite N;cbn[word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&Init&Run&_).
set(en:=set_var(strlit "i")v s)in Run.
assert(No:@YaMa F(fun _=>False)YbzR)by(apply YaMb;intros a b w R;exact(Ys8 Ya2d eq_refl _ _ _ R)).
destruct(YdO _ _ _ _ _ No Run)as(u&Loop&Tail).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)).
assert(Still:forall k,QaN.framed k YbzR=true ->FLOOKUP(locals u)k=FLOOKUP(locals en)k)by(intros k Q;exact(QaN.Ybg _ _ Q _ _ _ Loop Logic.I)).
assert(Ou:Ya u(strlit "offs")offs)by(unfold Ya;rewrite Still by reflexivity;apply Yat;[discriminate|exact O]).
assert(Fu:Ya u(strlit "fixed")fixed)by(unfold Ya;rewrite Still by reflexivity;apply Yat;[discriminate|exact Fix]).
pose proof(YbzQ _ _ _ _ _ Cu Ou Fu Tail)as Cell.
pose proof(YdJ _(Yb3 3)YbzR eq_refl en u _ C Loop)as Data.
rewrite(f_equal fst Data:memory u=memory s)in Cell;exact Cell.
Qed.
End QaGe.
Module QaGf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QZ Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy Qbg QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QhC QaQ QaY QaZ QU.
Import asm.
Import QaC QxR Qdd.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import QhC Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY Qa00 QaGe.
Definition YbzT:exp 64:=Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Lower(loc "o")(loc "fixed");Cmp Lower(loc "len")(loc "o")]).
Lemma YbzU {F}(s:state 64 F)o fixed len:Ya s(strlit "o")o ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->eval s YbzT=Some(ValWord(n2w 0)) ->w2n fixed<=w2n o<=w2n len.
Proof.
intros O Fix L Test;cbn[YbzT loc eval extra.OPT_MMAP]in Test;rewrite O,Fix,L in Test;cbn[ValWord word_cmp]in Test;rewrite !word_lo_w2n in Test.
destruct(N.ltb_spec(w2n o)(w2n fixed)),(N.ltb_spec(w2n len)(w2n o));try discriminate Test;lia.
Qed.
Definition YbzV:=match Ya2d with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem YbzW {F}(s t:state 64 F)offs i fixed len:code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "i")i ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->evaluate(Ya2d,s)=(None,t) ->exists o,memory s(Yg1 offs i 8)=panSem.Word o/\w2n fixed<=w2n o<=w2n len.
Proof.
intros C O I Fix L E.
change(evaluate(Dec(strlit "o")One(panLang.Load One(indexed_address(strlit "offs")(strlit "i")8))(Seq(If YbzT(discard "ssz_fail"[panLang.Const(n2w 10)])panLang.Skip)YbzV),s)=(None,t))in E.
destruct(Yd3 _ _ _ _ _ _ E)as(v&last&Read&Run&_).
destruct(YgT _ _ _ Read)as(o& ->);pose proof(Yvy _ _ _ _ _ 8 O I)as Addr.
destruct(Ya5 _ _ _ _ Run)as(u&Gate&_).
set(en:=set_var(strlit "o")(ValWord o)s)in Gate.
pose proof(YbzP en u YbzT(n2w 10)C Gate)as Good.
assert(Fen:Ya en(strlit "fixed")fixed)by(apply Yat;[discriminate|exact Fix]).
assert(Len:Ya en(strlit "len")len)by(apply Yat;[discriminate|exact L]).
exists o;split;[exact(YlY _ _ _ _ Addr Read)|exact(YbzU en o fixed len ltac:(apply YaS)Fen Len Good)].
Qed.
End QaGf.
Module QaGg.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QaN Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QhC QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import QhC Qdo Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY Qa00 QaGe QaGf QjB.
Lemma YbzX {F}(s:state 64 F)j n:Ya s(strlit "i")(n2w j) ->Ya s(strlit "n")(n2w n) ->j<=n ->n<1073741824 ->eval s(Cmp Less(loc "i")(loc "n"))=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I C Le Small;cbn[loc eval];rewrite I,C;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Definition YbzY {F}(s:state 64 F) (offs fixed len:word 64)k:=exists o,memory s(Yg1 offs(n2w k)8)=panSem.Word o/\w2n fixed<=w2n o<=w2n len.
Theorem YbzZ {F} offs fixed len n k:forall j(s t:state 64 F),code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w j) ->j<=k<n ->n<1073741824 ->evaluate(YbzR,s)=(None,t) ->YbzY s offs fixed len k.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t C O Fix L N I Bounds Small Run.
unfold YbzR in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(YbzX s j n I N ltac:(lia)Small),(proj2(N.ltb_lt j n)ltac:(lia))in Run.
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ya2d,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(Ys8 Ya2d eq_refl _ _ _ Row)as Flow;destruct r;try discriminate Run;contradiction. }
destruct(N.eq_dec j k)as[->|Later];[exact(YbzW(dec_clock s)u offs(n2w k)fixed len C O I Fix L Row)|].
assert(Stay:forall key,QaN.framed key Ya2d=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key)by(intros key Q;exact(QaN.Ybg _ _ Q _ _ _ Row Logic.I)).
assert(Id:Ya u(strlit "i")(n2w(j+1)))by(pose proof(YhI(strlit "i")Ya2d 1 eq_refl(dec_clock s)_ I)as Inc;rewrite Row,word_add_n2w in Inc;exact Inc).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)).
assert(Transfer:forall key w,QaN.framed key Ya2d=true ->Ya s key w ->Ya u key w)by(intros key w Frame;unfold Ya;rewrite(Stay key Frame);auto).
destruct(IH(clock u)ltac:(lia) (j+1)u eq_refl t Cu(Transfer(strlit "offs")_ eq_refl O) (Transfer(strlit "fixed")_ eq_refl Fix) (Transfer(strlit "len")_ eq_refl L) (Transfer(strlit "n")_ eq_refl N)Id ltac:(lia)Small Run)as(o&Read&Range).
pose proof(YdJ _(Yb3 3)Ya2d eq_refl(dec_clock s)u _ C Row)as D;exists o;split;[rewrite<-(f_equal fst D:memory u=memory s);exact Read|exact Range].
Qed.
End QaGg.
Module QaGh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qa1 Qg2 QtU Qpy Qbg QaA QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Qiv QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i Qa1 QaGZ Q1U QgI QaGa QaGb QaGY Qa00 QaGe QaGf QjB QaA QaGg.
Theorem Ybza {F}(s t:state 64 F)offs fixed len n k ret:code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->k<n ->n<1073741824 ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->YbzY s offs fixed len k.
Proof.
intros C O Fix L N K Small E.
assert(NZ:(n2w n:word 64)<>n2w 0)by(intro Eq;apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0)in Eq;lia).
change(evaluate(Seq Ya2c(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YbzR Ya2e)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(Ya2c,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn[evaluate_body eval loc];rewrite N;cbn[word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&Init&Run&_).
set(en:=set_var(strlit "i")v s)in Run.
assert(No:@YaMa F(fun _=>False)YbzR)by(apply YaMb;intros a b w R;exact(Ys8 Ya2d eq_refl _ _ _ R)).
destruct(YdO _ _ _ _ _ No Run)as(u&Loop&Tail).
injection Init as<-.
assert(Pass:forall key w,key<>strlit "i" ->Ya s key w ->Ya(set_var(strlit "i")(ValWord(n2w 0))s)key w)by(intros key w Ne H;apply Yat;congruence).
exact(YbzZ offs fixed len n k 0 en u C(Pass(strlit "offs")offs ltac:(discriminate)O) (Pass(strlit "fixed")fixed ltac:(discriminate)Fix) (Pass(strlit "len")len ltac:(discriminate)L) (Pass(strlit "n") (n2w n)ltac:(discriminate)N)ltac:(apply YaS)ltac:(lia)Small Loop).
Qed.
Theorem Ybzb {F}(s t:state 64 F)offs fixed len n ret(base high:word 64):code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->1<n<1073741824 ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->w2n base+w2n len<=w2n high ->exists lo hi,memory s offs=panSem.Word lo/\memory s(offs+n2w 8)%w=panSem.Word hi/\lo=fixed/\ w2n(base+lo)%w+w2n(hi-lo)%w<=w2n high.
Proof.
intros C O Fix L N Count E Fit.
assert(NZ:(n2w n:word 64)<>n2w 0)by(intro Eq;apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0)in Eq;lia).
pose proof(YbzS s t offs fixed(n2w n)ret C O Fix N NZ E)as First.
destruct(Ybza s t offs fixed len n 1 ret C O Fix L N ltac:(lia)ltac:(lia)E)as(hi&Read&Range).
exists fixed,hi;split;[exact First|];split;[exact Read|];split;[reflexivity|].
rewrite word_sub_w2n by(apply WORD_LS;lia);unfold word_add;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt high);lia);lia.
Qed.
End QaGh.
Module QaGi.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QaA QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaY.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY Qa00 QaGe QaGf QaA QaGg QaGh.
Theorem Ybzc {F}(s t:state 64 F)args offs fixed len n(base high:word 64):code s=Yi ->extra.OPT_MMAP(eval s)args=Some[ValWord offs;ValWord(n2w n);ValWord fixed;ValWord len] ->1<n<1073741824 ->evaluate(discard "ssz_check_offsets" args,s)=(None,t) ->w2n base+w2n len<=w2n high ->exists hi,memory t offs=panSem.Word fixed/\memory t(offs+n2w 8)%w=panSem.Word hi/\w2n(base+fixed)%w+w2n(hi-fixed)%w<=w2n high.
Proof.
intros C A Count Run Fit;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Call&_& ->).
rewrite A in Args;injection Args as<-;unfold lookup_code in Look;rewrite C,offsets_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls sh|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct(Ybzb en z offs fixed len n val base high C eq_refl eq_refl eq_refl eq_refl Count Call Fit)as(lo&hi&First&Second& -> &Bound).
pose proof(Ybz9 en z _ C Call)as Data;exists hi;change(memory z offs=panSem.Word fixed/\memory z(offs+n2w 8)%w=panSem.Word hi/\w2n(base+fixed)%w+w2n(hi-fixed)%w<=w2n high);rewrite(f_equal fst Data:memory z=memory en);tauto.
Qed.
End QaGi.
Module QaGj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM Qdh QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd.
Definition Ybzd:list(exp 64):=[Op Add[loc "np";loc "o_pl"];Op Sub[loc "o_vh";loc "o_pl"]].
Definition Ybze:=panLang.Store(increment(strlit "si")(n2w 0))(loc "pl").
Definition Ybzf:=match find_binding(strlit "pl")(Yh guestFn_decode_stateless_input)with Some(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition YRK:=DecCall(strlit "pl")One(strlit "decode_payload")Ybzd(Seq Ybze Ybzf).
End QaGj.
Module QaGk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qaa Qbe QbX.
Import Parameters.
Import lemmas.
Import QaO QaK Qg2 QtU Qbl Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaY QaZ Qaa QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj.
Definition Ybzg:=match prefix_target(fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "o_rq")|_=>false end) [] (Yh guestFn_decode_stateless_input)with Some(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition Ybzh:=before_mark(YfK "pl")Ybzg.
Definition Ybzi off key:=panLang.Store(YbzE off)(Var Local key).
Definition Ybzj:=discard "ssz_check_offsets"[Var Global(strlit "ssz_offs");panLang.Const(n2w 3);panLang.Const(n2w 44);loc "nlen"].
Lemma Ybzk:Ybzh=Seq(Ybzi 0(strlit "o_pl"))(Seq(Ybzi 8(strlit "o_vh"))(Seq(Ybzi 16(strlit "o_rq"))(Seq Ybzj panLang.Skip))).
Proof. reflexivity. Qed.
Lemma Ybzl {F}(s t:state 64 F)off key scratch w:FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s key w ->evaluate(Ybzi off key,s)=(None,t) ->locals t=locals s/\globals t=globals s/\memory t(scratch+n2w off)%w=panSem.Word w/\ (forall a,a<>(scratch+n2w off)%w ->memory t a=memory s a).
Proof.
intros Sc V Put;assert(A:eval s(YbzE off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold YbzE;destruct(N.eqb_spec off 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn[eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Ybr _ _ _ _ Put)as(L&G);destruct(YbT s t _(Var Local key)_ _ A V Put)as(_&Read&Other);tauto.
Qed.
Theorem Ybzm {F}(s t:state 64 F)scratch lo hi rq n base(limit:word 64):code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "o_pl")lo ->Ya s(strlit "o_vh")hi ->Ya s(strlit "o_rq")rq ->Ya s(strlit "nlen")n ->w2n scratch+16<dimword 64 ->w2n base+w2n n<=w2n limit ->evaluate(Ybzh,s)=(None,t) ->lo=n2w 44/\w2n(base+lo)%w+w2n(hi-lo)%w<=w2n limit.
Proof.
intros C Sc Lo Hi Rq Len Room Fits E;rewrite Ybzk in E.
destruct(Ya5 _ _ _ _ E)as(a&S0&T0);destruct(Ya5 _ _ _ _ T0)as(b&S1&T1);destruct(Ya5 _ _ _ _ T1)as(c&S2&T2);destruct(Ya5 _ _ _ _ T2)as(d&Check&_).
destruct(Ybzl _ _ _ _ _ _ Sc Lo S0)as(La&Ga&Wa&_);rewrite(proj1 WORD_ADD_0)in Wa.
destruct(Ybzl a b 8(strlit "o_vh")scratch hi ltac:(rewrite Ga;exact Sc)ltac:(unfold Ya;rewrite La;exact Hi)S1)as(Lb&Gb&Wb&B).
destruct(Ybzl b c 16(strlit "o_rq")scratch rq ltac:(rewrite Gb,Ga;exact Sc)ltac:(unfold Ya;rewrite Lb,La;exact Rq)S2)as(Lc&Gc&Wc&D).
assert(A8:w2n(scratch+n2w 8)%w=w2n scratch+8)by(apply Yq;lia).
assert(A16:w2n(scratch+n2w 16)%w=w2n scratch+16)by(apply Yq;lia).
assert(R0:memory c scratch=panSem.Word lo)by(rewrite D,B by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Wa).
assert(R8:memory c(scratch+n2w 8)%w=panSem.Word hi)by(rewrite D by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Wb).
assert(Cc:code c=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ S2),(evaluate_code_invariant _ _ _ _ S1),(evaluate_code_invariant _ _ _ _ S0);exact C).
assert(Args:extra.OPT_MMAP(eval c)[Var Global(strlit "ssz_offs");panLang.Const(n2w 3);panLang.Const(n2w 44);loc "nlen"]=Some[ValWord scratch;ValWord(n2w 3);ValWord(n2w 44);ValWord n])by(cbn[extra.OPT_MMAP eval loc];rewrite Gc,Gb,Ga,Sc,Lc,Lb,La,Len;reflexivity).
destruct(Ybzc c d _ scratch(n2w 44)n 3 base limit Cc Args ltac:(lia)Check Fits)as(vh&X&Y&Bound).
pose proof(YdJ _(Yb3 5)Ybzj eq_refl c d _ Cc Check)as Data.
rewrite(f_equal fst Data:memory d=memory c),R0 in X;injection X as ->;rewrite(f_equal fst Data:memory d=memory c),R8 in Y;injection Y as<-;auto.
Qed.
End QaGk.
Module QaGl.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk.
Definition request_keys:=map strlit["si";"np";"o_pl";"o_vh"].
Lemma Ybzn:prefix_target(YfK "pl")request_keys Ybzg=Some YRK.
Proof. reflexivity. Qed.
End QaGl.
Module QaGm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl.
Definition YZl:=match prefix_target(fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "o_pl")|_=>false end) [] (Yh guestFn_decode_stateless_input)with Some p=>p|_=>panLang.Skip end.
End QaGm.
Module QaGn.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB Qda QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaY.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGm.
Definition Ybzo:=match prefix_target(fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "np")|_=>false end) [] (Yh guestFn_decode_stateless_input)with Some p=>p|_=>panLang.Skip end.
Definition Ybzp:=If(Cmp Lower(loc "nlen")(panLang.Const(n2w 44)))(discard "ssz_fail"[panLang.Const(n2w 81)])panLang.Skip.
End QaGn.
Module QaGo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM Qdh QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm.
Definition Ybzq:=match find_binding(strlit "si")(Yh guestFn_decode_stateless_input)with Some q=>q|_=>panLang.Skip end.
End QaGo.
Module QaGp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB Qda QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaY.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo.
Definition Ybzr:=YavE "ssz_check_offsets"(Yh guestFn_decode_stateless_input).
Definition Ybzs:=discard "ssz_check_offsets"[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"].
Definition Ybzt:=match Ybzr with Seq _ q=>q|_=>panLang.Skip end.
End QaGp.
Module Q13.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaY.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Local Definition Ybzu:=Yh guestFn_decode_stateless_input.
Fixpoint skip_input_prefix(j:nat)(p:prog 64):prog 64:=match j,p with S k,Seq _ q=>skip_input_prefix k q|_,_=>p end.
Definition YLb j:=skip_input_prefix j Ybzu.
Definition Ybzv j:=match YLb j with Seq x _=>x|_=>panLang.Skip end.
Lemma YPV {F}(s t:state 64 F)g e:code s=Yi ->evaluate(If g(discard "ssz_fail"[panLang.Const e])panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)) /\t=s.
Proof.
intros C E;pose proof(YbzP s t g e C E)as G;split;[exact G|];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E;auto.
Qed.
End Q13.
Module QaGq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qa1g Qa0h Qa01 QU Qa1 QaA Qf0 Qad QT QN Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfC Qag QuK Qaa.
Lemma Ybzw {F}(s t:state 64 F)ret key:code s=Yi ->evaluate(copy_tail,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C E;exact(Yao key(fun _=>false)(Yb2j key)(copy_tail,s)C eq_refl _ _ E). Qed.
Theorem Ybzx input base(s t:state 64 HostMemory)ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(blob,s)=(Some(panSem.Return ret),t) ->let next:=Yac base(n2w(LENGTH input)+n2w 8)%w in ret=panSem.RStruct[ValWord base;ValWord(n2w(LENGTH input))] /\Yy6 input<=YaMj/\ FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\ w2n base+Yy6 input+8<=w2n next/\w2n next<=w2n Yy/\ FLOOKUP(globals t)(strlit "ssz_offs")=FLOOKUP(globals s)(strlit "ssz_offs").
Proof.
intros C Hp BaseFit Align Oracle Host Domain E;cbv zeta.
destruct(YaMs input base s t ret C Hp Align Oracle Host Domain E)as(Result&Size&_).
split;[exact Result|];split;[exact Size|].
destruct(returned_decl _ _ _ _ _ _ _ E)as(len&fin& [= <-] &Main& ->).
lazymatch type of Main with evaluate(_,?a)=_=>set(start:=a)in*end.
destruct(YdO _ _ start fin ret(YaMn _ _ _)Main)as(u&LengthRead&Guard).
assert(D:sh_memaddrs start(n2w(inputStart+8)))by(change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact YaMr).
destruct(YaC4 input Local(strlit "len")start Oracle Host D)as(read&Read& ->).
rewrite evaluate_eqn in LengthRead;cbn[evaluate_body eval lookup_kvar]in LengthRead.
assert(Z:Ya start(strlit "len")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in LengthRead;change(sh_mem_load Local(strlit "len") (n2w(inputStart+8))0 start=(None,u))in LengthRead;rewrite Read in LengthRead;injection LengthRead as<-.
lazymatch type of Guard with evaluate(_,?a)=_=>set(after:=a)in*end.
apply Y6Y in Guard;[destruct Guard as[_ Bind]|exact C].
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&sh&val&mid&last&Args&L&Run&Tail& ->).
assert(Len:Ya after(strlit "len")(n2w(LENGTH input)))by(unfold after,Ya;cbn[set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(extra.OPT_MMAP(eval after)[increment(strlit "len")(n2w 8)]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite(Ybj after _ _(n2w 8)Len)in Args;injection Args as<-.
unfold lookup_code in L;rewrite(C:code after=Yi),Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a)in*end.
assert(Narg:Ya entry(strlit "n")(n2w(LENGTH input)+n2w 8)%w)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yd8 entry mid _ _ C Narg Run)as(p&At&Space&Ceiling& -> &_&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in At;rewrite Hp in At;injection At as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Cm:code cont=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)).
assert(Obs:forall key,FLOOKUP(globals last)key=FLOOKUP(globals mid)key)by(intro key;exact(Ybzw cont last ret key Cm Tail)).
change(w2n(n2w(LENGTH input):word 64)<=134217712)in Size.
specialize(Space BaseFit);rewrite Yq in Space by(change(dimword 64)with 18446744073709551616;lia).
split;[change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(Yac base(n2w(LENGTH input)+n2w 8)%w)));rewrite Obs,G,FLOOKUP_UPDATE;reflexivity|].
split;[unfold Yy6;lia|];split;[exact Ceiling|].
change(FLOOKUP(globals last)(strlit "ssz_offs")=FLOOKUP(globals s)(strlit "ssz_offs"));rewrite Obs,G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QaGq.
Module QaGr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qaa Qax QdV Qa1 QaM Q1U Qdh Qam QaO Qbg QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ybzy key size(p:prog 64):=forall F(s t:state 64 F)ptr a ret,mapped s ->Ya s key ptr ->w2n ptr+size<dimword 64 ->w2n a<w2n ptr ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma Ybzz key size e:Ybzy key size(panLang.Return e).
Proof. intros F s t ptr a ret M P Fit Before E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _<-;reflexivity. Qed.
Lemma Yc00 key size off e q:off<size ->Ybzy key size q ->Ybzy key size(Seq(panLang.Store(increment key(n2w off))e)q).
Proof.
intros Off Tail F s t ptr a ret M P Fit Before E;destruct(Yc4 _ _ _ _ _ _ E)as(u&Put&Run).
assert(Pu:Ya u key ptr)by(unfold Ya;rewrite(proj1(Ybr _ _ _ _ Put));exact P).
rewrite(Tail F u t ptr a ret(YI _ _ _ _ Put M)Pu Fit Before Run).
apply(YtE s u(increment key(n2w off))e _(w2n ptr)M(Ybj _ _ _ _ P));[rewrite Yq by lia;lia|exact Put|exact Before].
Qed.
Lemma Yc01 key size k sh e q:k<>key ->Ybzy key size q ->Ybzy key size(Dec k sh e q).
Proof.
intros Diff Tail F s t ptr a ret M P Fit Before E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u&_&Run& ->).
exact(Tail F(set_var k v s)u ptr a ret M(Yat _ _ _ _ _ Diff P)Fit Before Run).
Qed.
Lemma Yc02 key size k e sz lim q:k<>key ->sz<>n2w 0 ->Ybzy key size q ->Ybzy key size(DecCall k One(strlit "ssz_fixed_list_count")[e;panLang.Const sz;panLang.Const lim]q).
Proof.
intros Diff NZ Tail F s t ptr a ret M P Fit Before E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in Args;destruct(eval s e)as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YbzB st z val sz(proj1 M)eq_refl NZ Call)as Clean end.
lazymatch type of Run with evaluate(_,?st)=_=>pose proof(Tail F st last ptr a ret(YI _ _ _ _ Call M) (Yat _ _ _ _ _ Diff P)Fit Before Run)as W end.
exact(eq_trans W(f_equal(fun obs=>fst obs a)Clean)).
Qed.
Definition Yc03:=match find_binding(strlit "rq")(Yh guestFn_decode_requests)with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem Yc04:Ybzy(strlit "rq")80 Yc03.
Proof. repeat first[apply Yc01;[discriminate|]|apply Yc02;[discriminate|discriminate|]|apply Yc00;[lia|]|apply Ybzz]. Qed.
End QaGr.
Module QaGs.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qam Qaa Qbe QbX.
Import Parameters.
Import lemmas.
Import QaO Qg2 QtU Qpy Qbg QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qd0 Qf0 QaQ Qly QaZ Qaa QU QbC.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Qaa Q3a Q2t Qd0 QgI Qly.
Definition scratch_index:exp 64:=Op Add[Var Global(strlit "ssz_offs");Panop Mul[loc "i";panLang.Const(n2w 8)]].
Definition scratch_row args:=Seq(panLang.Store scratch_index(Op Or args))(panLang.Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Lemma Yc05 {F} args(s t:state 64 F)scratch a j:FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "i")(n2w j) ->w2n scratch+8*j<w2n a ->evaluate(scratch_row args,s)=(None,t) ->memory t a=memory s a/\globals t=globals s/\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros Sc I Before Run;destruct(Ya5 _ _ _ _ Run)as(u&Put&Assign).
assert(Addr:eval s scratch_index=Some(ValWord(scratch+n2w(j*8))%w)).
{ cbn[scratch_index loc eval extra.OPT_MMAP];rewrite Sc,I;change(Some(ValWord(scratch+(n2w j*n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w(j*8))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
destruct(Yvb _ _ _ _ Put)as(v&V);destruct(Yyk _ _ _ _ V)as(w& ->).
assert(Diff:a<>(scratch+n2w(j*8))%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt a);lia);lia).
pose proof(Yac0 s u _ _ _ _ Addr V Put a Diff)as Safe.
destruct(Ybr _ _ _ _ Put)as(L&G).
assert(Iu:Ya u(strlit "i")(n2w j))by(unfold Ya;rewrite L;exact I).
destruct(Yc5 _ _ _ _ Assign)as(v&V1& ->);rewrite(Ybj _ _ _ _ Iu),word_add_n2w in V1;injection V1 as<-.
split;[exact Safe|];split;[exact G|apply YaS].
Qed.
Lemma Yc06 {F}(s:state 64 F)j n:Ya s(strlit "i")(n2w j) ->j<=n ->n<1073741824 ->eval s(Cmp Less(loc "i")(panLang.Const(n2w n)))=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I Le Small;cbn[loc eval];rewrite I;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem Yc07 {F} args n scratch a:forall j(s t:state 64 F),FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "i")(n2w j) ->j<=n ->n<1073741824 ->w2n scratch+8*n<=w2n a ->evaluate(While(Cmp Less(loc "i")(panLang.Const(n2w n)))(scratch_row args),s)=(None,t) ->memory t a=memory s a/\globals t=globals s.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t Sc I J Small Fit Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Yc06 s j n I J Small)in Run.
destruct(N.ltb_spec j n)as[Next|Done]in Run;[|cbn in Run;injection Run as<-;auto].
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(scratch_row args,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfU(scratch_row args)eq_refl _ _ _ Row)as Flow;destruct r;try discriminate Run;contradiction. }
destruct(Yc05 args(dec_clock s)u scratch a j Sc I ltac:(lia)Row)as(Mem&G&Iu).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
destruct(IH(clock u)ltac:(lia) (j+1)u eq_refl t ltac:(rewrite G;exact Sc)Iu ltac:(lia)Small Fit Run)as(Mt&Gt).
split;[exact(eq_trans Mt Mem)|exact(eq_trans Gt G)].
Qed.
End QaGs.
Module QaGt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t QgI.
Import list.
Definition Yc08 {F}(s:state 64 F)(ctx:list(mlstring*shape)):=forall k sh,ALOOKUP ctx k=Some sh ->forall v,FLOOKUP(locals s)k=Some v ->shape_of v=sh.
Lemma Yc09 {F}(s:state 64 F)ctx k v sh:Yc08 s ctx ->shape_of v=sh ->Yc08(set_var k v s)((k,sh)::ctx).
Proof.
intros Prev Shape key expected Look val Read;cbn[ALOOKUP]in Look;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(decide(k=key))as[->|Apart].
- injection Read as<-;injection Look as<-;exact Shape.
- exact(Prev key expected Look val Read).
Qed.
Definition Yc0A ctx(e:exp 64):=forall F(s:state 64 F)v,Yc08 s ctx ->eval s e=Some v ->exists w,v=Val w.
Lemma Yc0B ctx op args:Yc0A ctx(Op op args).
Proof. intros F s v _ V;destruct(Yyk _ _ _ _ V)as(w& ->);eexists;reflexivity. Qed.
Lemma Yc0C ctx k:ALOOKUP ctx k=Some One ->Yc0A ctx(Var Local k).
Proof. intros K F s v T V;pose proof(T k One K v V)as S;destruct v;[eauto|discriminate S|discriminate S]. Qed.
Lemma Yc0D ctx k j:j<2 ->ALOOKUP ctx k=Some(Comb[One;One]) ->Yc0A ctx(RField j(Var Local k)).
Proof.
intros J K F s v T V;cbn[eval]in V;destruct(FLOOKUP(locals s)k)as[x|]eqn:X in V;[|discriminate V].
pose proof(T k _ K x X)as Shape;destruct x as[w|vs|nm fs];try discriminate Shape.
destruct vs as[|v0[|v1 vs]];try discriminate Shape;destruct vs;try discriminate Shape;cbn[shape_of MAP]in Shape;injection Shape as S0 S1.
assert(J2:j=0 \/j=1)by lia;destruct J2 as[->| ->];injection V as<-.
- destruct v0;[eauto|discriminate S0|discriminate S0].
- destruct v1;[eauto|discriminate S1|discriminate S1].
Qed.
End QaGt.
Module QaGu.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qc6 QaS Qa4 Qfs Qbq Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY.
Definition Yc0E name:=YPq name||preserves_key(strlit "heap_ptr")3 name.
Lemma Yc0F {F} floor:@YtF(YaJ floor)F Yc0E.
Proof.
intros f Test;apply Bool.orb_true_iff in Test as[Alloc|Frame];[exact(YbJn floor f Alloc)|].
intros vs p ls sh Look s t v M(hp&H&Limits)E;exists hp;split;[|exact Limits].
rewrite(YbM(strlit "heap_ptr")3 f Frame vs p ls sh Look(set_locals ls s)t _(proj1 M)E);exact H.
Qed.
Definition Yc0G:=map strlit["trap_with";"udivmod";"ssz_fail";"ssz_check_offsets";"ssz_fixed_list_count";"ssz_split_var_list";"decode_bytes_list";"decode_requests";"decode_payload"].
Definition Yc0H:=fold_left YrI Yc0G Yc0E.
Lemma decoder_heap_sound {F} floor:@YtF(YaJ floor)F Yc0H.
Proof. exact(Yp4 YrI(@YtF(YaJ floor)F) (@YE3(YaJ floor)(Yts floor)F)Yc0G Yc0E(Yc0F floor)). Qed.
End QaGu.
Module QaGv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY.
Definition Yc0I:=match Yh guestFn_decode_bytes_list with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
End QaGv.
Module QaGw.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qax Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaB Qa1 Qg2 QtU Qpy Qbg QaA QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Qiv.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import Q3a Q2t Q5i Qa1 Q1U QgI QaGc QaGZ QaGY QaGr QaGs Q13 QaGe QjB QaA.
Definition Yc0J:=Yh guestFn_decode_requests.
Definition Yc0K:=match Yc0J with Seq g _=>g|_=>panLang.Skip end.
Definition Yg5:=match Yc0J with Seq _ q=>q|_=>panLang.Skip end.
Definition request_loop:=match Yg5 with Dec _ _ _(Seq l _)=>l|_=>panLang.Skip end.
Definition Yc0L:=match request_loop with While _(Seq(panLang.Store _(Op Or args))_)=>args|_=>[]end.
Definition Yc0M:=match Yg5 with Dec _ _ _(Seq _(Seq c _))=>c|_=>panLang.Skip end.
Definition Yc0N:=DecCall(strlit "rq")One(strlit "alloc")[panLang.Const(n2w 80)]Yc03.
Lemma Yc0O {F}(s t:state 64 F)ret a hp:mapped s ->Yn s hp ->w2n a<w2n hp ->w2n hp<=w2n Yy ->evaluate(Yc0N,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Hp Earlier Fit E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Alloc&Tail& ->).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 80)val(proj1 M)eq_refl Alloc)as(p&Ptr&Room&Cap& -> &Mem&G);pose proof(YI _ _ _ _ Alloc(M:mapped en))as Mz end.
change(Yn s p)in Ptr;unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-;specialize(Room Fit);change(w2n hp+80<=w2n(Yac hp(n2w 80)))in Room.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(Yc04 F en last hp a ret Mz ltac:(apply YaS)ltac:(pose proof(w2n_lt(Yac hp(n2w 80)));lia)Earlier Tail)as W end.
change(memory last a=memory s a);rewrite W;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Theorem Yc0P {F}(s t:state 64 F)scratch hp a ret:mapped s ->Yn s hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n a ->w2n a<w2n hp ->w2n hp<=w2n Yy ->evaluate(Yc0J,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M H Sc Low Earlier Fit E;destruct(YaG Yc0K Yg5 s t ret eq_refl E)as(b&Gate&Rest).
destruct(YPV s b _ _(proj1 M)Gate)as(_& ->).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v&last&Init&Run& ->);injection Init as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in Run.
assert(No:@YaMa F(fun _=>False)request_loop)by(apply YaMb;intros x y v Run0;exact(Ys8(scratch_row Yc0L)eq_refl _ _ _ Run0)).
destruct(YdO request_loop(Seq Yc0M Yc0N)en last ret No Run)as(u&Scan&Rest2).
destruct(Yc07 Yc0L 5 scratch a 0 en u Sc ltac:(apply YaS)ltac:(lia)ltac:(lia)Low Scan)as(W&Gu).
pose proof(YI _ _ _ _ Scan(M:mapped en))as Mu.
destruct(YaG Yc0M Yc0N u last ret eq_refl Rest2)as(z&Check&Alloc).
pose proof(YdJ _(Yb3 4)Yc0M eq_refl u z _(proj1 Mu)Check)as Read.
assert(Hz:Yn z hp)by(unfold Yn;rewrite(f_equal snd Read:globals z=globals u),Gu;exact H).
pose proof(Yc0O z last ret a hp(YI _ _ _ _ Check Mu)Hz Earlier Fit Alloc)as Result.
change(memory last a=memory s a);rewrite Result,(f_equal fst Read:memory z=memory u);exact W.
Qed.
End QaGw.
Module QaGx.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qam Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO QaS Qa1 Qg2 QtU Qpy Qbg QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS QaQ Qly QaZ Qaa QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Qaa Q3a Q2t Q5i Qa1 Q1U Qly QgI QaGc QaGZ QaGY QaGs Q13 QaGe QaGt QaGu QaGv QaGw.
Definition Yc0Q {F}(s:state 64 F) (si a scratch:word 64)ctx:=Ya s(strlit "si")si/\Yc08 s ctx/\ FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\YaJ(w2n a+8)(globals s).
Definition Yc0R first ctx(p:prog 64):=forall F(start s t:state 64 F)si a scratch ret,mapped start ->reached QG.entry_call start p s ->Yc0Q s si a scratch ctx ->w2n si+96<dimword 64 ->w2n scratch+40<=w2n a ->(w2n a<w2n si+first \/w2n si+96<=w2n a) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma Yc0S first ctx e:Yc0R first ctx(panLang.Return e).
Proof. intros F start s t si a scratch ret M R L Fit Low Sep E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _<-;reflexivity. Qed.
Lemma Yc0T {F}(s:state 64 F)si a scratch ctx k v sh:k<>strlit "si" ->shape_of v=sh ->Yc0Q s si a scratch ctx ->Yc0Q(set_var k v s)si a scratch((k,sh)::ctx).
Proof. intros Ne Sh(Si&T&Sc&Floor);split;[apply Yat;assumption|];split;[exact(Yc09 s ctx k v sh T Sh)|auto]. Qed.
Lemma Yc0U first ctx k sh e q:k<>strlit "si" ->Yc0R first((k,sh)::ctx)q ->Yc0R first ctx(Dec k sh e q).
Proof.
intros Ne Rest F start s t si a scratch ret M R L Fit Low Sep E.
destruct(YDA _ _ _ _ _ _ _ _ _ R E)as(v&last&V&Sh&At&Body).
destruct(returned_decl _ _ _ _ _ _ _ E)as(v2&last2&V2&Body2& ->).
rewrite V in V2;injection V2 as<-;rewrite Body in Body2;injection Body2 as<-.
exact(Rest F start(set_var k v s)last si a scratch ret M At(Yc0T s si a scratch ctx k v sh Ne Sh L)Fit Low Sep Body).
Qed.
Lemma Yc0V {F}(s u:state 64 F)si a scratch ctx:locals u=locals s ->globals u=globals s ->Yc0Q s si a scratch ctx ->Yc0Q u si a scratch ctx.
Proof. intros L G;unfold Yc0Q,Ya,Yc08;rewrite L,G;auto. Qed.
Lemma Yc0W first ctx off e q:first<=off<96 ->Yc0A ctx e ->Yc0R first ctx q ->Yc0R first ctx(Seq(panLang.Store(increment(strlit "si")(n2w off))e)q).
Proof.
intros Off Scalar Rest F start s t si a scratch ret M R L Fit Low Sep E;destruct(Yc4 _ _ _ _ _ _ E)as(u&Put&Body).
destruct(Ybr _ _ _ _ Put)as(Locs&Globs).
assert(At:reached QG.entry_call start q u)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Put)]).
rewrite(Rest F start u t si a scratch ret M At(Yc0V s u si a scratch ctx Locs Globs L)Fit Low Sep Body).
destruct(Yvb _ _ _ _ Put)as(v&V);destruct(Scalar F s v(proj1(proj2 L))V)as(x& ->).
apply(Yac0 s u _ _ _ x(Ybj _ _ _ _(proj1 L))V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
End QaGx.
Module QLW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qa4 Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS Qac QaQ.
Import asm.
Import QaC QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i Q1U QgI QaGc QaGZ QaGY QaGs Q13 QaGe QaGt QaGu QaGv QaGw QaGx.
Definition Yc0X f args:=forall F(start s:state 64 F)vs pc ls rt(z:state 64 F)val a scratch,mapped start ->mapped s ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->reached QG.entry_call start pc(set_locals ls(dec_clock s)) ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->YaJ(w2n a+8)(globals s) ->w2n scratch+40<=w2n a ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->memory z a=memory s a.
Lemma Ysj {F} k sh f args q root(start s t:state 64 F)ret:reached root start(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ shape_of val=sh/\reached root start q(set_var k val(set_locals(locals s)z)) /\ evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last) /\t=YcX s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
assert(Entry:QJ.entry_call s f args b ls rt)by(exists vs;auto).
exists vs,b,ls,rt,v,z,last;split;[reflexivity|];split;[exact L|];split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[congruence|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|];auto.
Qed.
Lemma Yc0Y first ctx k sh f args q:k<>strlit "si" ->Yc0H f=true ->preserves_key(strlit "ssz_offs")6 f=true ->Yc0X f args ->Yc0R first((k,sh)::ctx)q ->Yc0R first ctx(DecCall k sh f args q).
Proof.
intros Diff KeepsHeap KeepsScratch Preserve Rest F start s t si a scratch ret M R L Fit Low Sep E.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Shape&At&Body& ->).
pose proof(path_mapped _ _ _ _ M R)as Ms;destruct L as(Si&Types&Sc&Floor).
pose proof(Preserve F start s vs pc ls rt z val a scratch M Ms Args Look Visit Sc Floor Low Call)as W.
rewrite(proj1 Ms)in Look.
pose proof(decoder_heap_sound(w2n a+8)f KeepsHeap vs pc ls rt Look(dec_clock s)z val Ms Floor Call)as Fz.
pose proof(YbM(strlit "ssz_offs")6 f KeepsScratch vs pc ls rt Look(set_locals ls(dec_clock s))z _(proj1 Ms)Call)as Sz.
assert(Base:Yc0Q(set_locals(locals s)z)si a scratch ctx)by(exact(conj Si(conj Types(conj(eq_trans Sz Sc)Fz)))).
lazymatch type of Body with evaluate(_,?st)=_=>exact(eq_trans(Rest F start st last si a scratch ret M At(Yc0T _ _ _ _ _ _ _ _ Diff Shape Base)Fit Low Sep Body)W)end.
Qed.
End QLW.
Module QaGy.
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
Import QN QT QU Qaa QdV QaM Qda Qbg QaN QJ QQ Qad Qbf QfV Q3a Q2t Q5i Qdo Qd0 QbC QaC QaZ QhC QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yc0Z {F}(s t:state 64 F)(arr:word 64):=forall a,w2n a<w2n arr ->memory t a=memory s a.
Lemma Yc0a {F}(s t:state 64 F)k e arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s k(n2w j) ->8<=w2n arr<=w2n Yy ->0<j<1073741824 ->evaluate(panLang.Store(Ybyi k)e,s)=(None,t) ->Yc0Z s t arr.
Proof.
intros M A I Range J Run;pose proof(Ybyj s k arr j A I)as Addr.
assert(P:w2n(arr-n2w 8)%w=w2n arr-8)by(rewrite word_sub_w2n by(apply WORD_LS;exact(proj1 Range));reflexivity).
intros a Low;apply(YtE s t(Ybyi k)e _(w2n arr)M Addr);[rewrite Yq by(change(w2n Yy)with 2952790016 in Range;change(dimword 64)with 18446744073709551616;lia);lia|exact Run|exact Low].
Qed.
Lemma Yc0b {F}(s t:state 64 F)arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->8<=w2n arr<=w2n Yy ->j<1073741824 ->evaluate(Ybyp,s)=(None,t) ->Yc0Z s t arr.
Proof.
intros M A I Fit J E;unfold Ybyp in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(N.eq_dec j 0)as[->|Pos].
- assert(Z:eval s(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 0)))by(cbn[eval loc];rewrite I;reflexivity).
rewrite Z in E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;intros a _;reflexivity.
- destruct(eval s(Cmp Less(panLang.Const(n2w 0))(loc "i")))as[[[w]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[exact(Yc0a s t _ _ arr j M A I Fit ltac:(lia)E)|rewrite evaluate_eqn in E;injection E as<-;intros a _;reflexivity].
Qed.
Lemma Yc0c {F}(s t:state 64 F)e arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->w2n arr<=w2n Yy ->j<1073741824 ->evaluate(panLang.Store(indexed_address(strlit "arr")(strlit "i")16)e,s)=(None,t) ->Yc0Z s t arr.
Proof.
intros M A I Fit J Run;intros a Low;apply(YtE s t(indexed_address(strlit "arr")(strlit "i")16)e _(w2n arr)M(Yvy _ _ _ _ _ _ A I));[unfold Yg1;rewrite word_mul_n2w,Yq by(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia);lia|exact Run|exact Low].
Qed.
Theorem Yc0d {F}(s t:state 64 F)arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->8<=w2n arr<=w2n Yy ->j<1073741824 ->evaluate(split_row,s)=(None,t) ->Yc0Z s t arr/\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros M A I Fit J Run;pose proof Run as Orig;rewrite Ybyt in Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(o&last&Ov&Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Ya5 _ _ _ _ Body)as(u&Check&Rest);destruct(Ya5 _ _ _ _ Rest)as(v&Maybe&R);destruct(Ya5 _ _ _ _ R)as(z&Put&Bumps).
assert(Me:mapped en)by exact M.
pose proof(YdJ _(Yt3 3)Ybyr eq_refl en u _(proj1 Me)Check)as Data.
assert(Ae:Ya en(strlit "arr")arr)by(apply Yat;[discriminate|exact A]);assert(Ie:Ya en(strlit "i")(n2w j))by(apply Yat;[discriminate|exact I]).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaN.Ybg _ Ybyr eq_refl _ _ _ Check Logic.I);exact Ae).
assert(Iu:Ya u(strlit "i")(n2w j))by(unfold Ya;rewrite(QaN.Ybg _ Ybyr eq_refl _ _ _ Check Logic.I);exact Ie).
assert(Av:Ya v(strlit "arr")arr)by(unfold Ya;rewrite(QaN.Ybg _ Ybyp eq_refl _ _ _ Maybe Logic.I);exact Au).
assert(Iv:Ya v(strlit "i")(n2w j))by(unfold Ya;rewrite(QaN.Ybg _ Ybyp eq_refl _ _ _ Maybe Logic.I);exact Iu).
pose proof(YI _ _ _ _ Check Me)as Mu;pose proof(Yc0b u v arr j Mu Au Iu Fit J Maybe)as P.
pose proof(Yc0c v z _ arr j(YI _ _ _ _ Maybe Mu)Av Iv(proj2 Fit)J Put)as W.
destruct(Ya5 _ _ _ _ Bumps)as(y&Prev&Next);destruct(Yc5 _ _ _ _ Prev)as(pv&Pv& ->);destruct(Yc5 _ _ _ _ Next)as(iv&Iv0& ->).
split.
- intros a Low;change(memory z a=memory s a);rewrite W,P by exact Low;pose proof(f_equal fst Data)as D;change(memory u=memory s)in D;rewrite D;reflexivity.
- pose proof(YhI(strlit "i")split_row 1 eq_refl s _ I)as N;rewrite Orig in N;rewrite word_add_n2w in N;exact N.
Qed.
Theorem Yc0e {F} arr n:forall j(s t:state 64 F),mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "count")(n2w n) ->8<=w2n arr<=w2n Yy ->j<=n ->n<1073741824 ->evaluate(While YPb split_row,s)=(None,t) ->Yc0Z s t arr.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t M A I C Fit J N Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybyw s j n I C J N)in Run.
destruct(N.ltb_spec j n)as[Lt|Done]in Run.
2:{ cbn in Run;injection Run as<-;intros a _;reflexivity. }
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfU split_row eq_refl _ _ _ Row)as Flow;destruct r;try discriminate;contradiction. }
destruct(Yc0d(dec_clock s)u arr j M A I Fit ltac:(lia)Row)as(W&Id).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaN.Ybg(strlit "arr")split_row eq_refl _ _ _ Row Logic.I);exact A).
assert(Cu:Ya u(strlit "count")(n2w n))by(unfold Ya;rewrite(QaN.Ybg(strlit "count")split_row eq_refl _ _ _ Row Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
pose proof(IH(clock u)ltac:(lia) (j+1)u eq_refl t(YI _ _ _ _ Row M)Au Id Cu Fit ltac:(lia)N Run)as Rest.
intros a L;exact(eq_trans(Rest a L)(W a L)).
Qed.
End QaGy.
Module QaGz.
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
Import QN QT QU QaM Qda Qbg QaN QJ Q4g QaX Qa5 Q13 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition first_offset_test:=match Ybyc with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Lemma Yc0f {F}(s:state 64 F)first:Ya s(strlit "first")first ->eval s first_offset_test=Some(ValWord(n2w 0)) ->0<w2n(word_lsr first 2).
Proof.
intros V G;rewrite w2n_lsr;change(0<w2n first/4).
destruct(N.lt_ge_cases(w2n first)4)as[Small|Enough];[|lia].
assert(Cases:first=n2w 0 \/first=n2w 1 \/first=n2w 2 \/first=n2w 3).
{ rewrite<-(n2w_w2n first)at 1 2 3 4;assert(w2n first=0 \/w2n first=1 \/w2n first=2 \/w2n first=3)by lia;intuition congruence. }
change(eval s(Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Equal(loc "first")(panLang.Const(n2w 0));Cmp NotEqual(Op And[loc "first";panLang.Const(n2w 3)])(panLang.Const(n2w 0));Cmp Lower(loc "len")(loc "first")]))=Some(ValWord(n2w 0)))in G.
cbn[eval loc extra.OPT_MMAP]in G;rewrite V in G;destruct Cases as[->|[->|[->| ->]]];destruct(FLOOKUP(locals s)(strlit "len"))as[[[len]| | ]|]in G;cbn[ValWord word_cmp]in G;try lazymatch type of G with context[(?a<+ ?b)%w]=>destruct(a<+b)%w in G end;discriminate G.
Qed.
Theorem Yc0g {F}(start last:state 64 F):code start=Yi ->reached QG.entry_call start Ybye last ->exists count,Ya last(strlit "count")count/\0<w2n count<1073741824.
Proof.
intros C At;destruct(YeX _ _ _ _ _ _ Ybyg C At)as(s&Site&q1&u& [= <-] &D1&q2&v& [= <-] &Guard&q3&w& [= <-] &D2&q4&z& [= <-] &Lim&_& ->).
inversion D1;subst;inversion Guard;subst;inversion D2;subst;inversion Lim;subst.
lazymatch goal with V:eval s _=Some ?v|-_=>destruct(installed_split_first F s v V)as(first& -> &Small)end.
assert(Positive:0<w2n(word_lsr first 2)).
{ set(st:=set_var(strlit "first")(ValWord first)s).
apply(Yc0f st first(YaS _ _ _)).
assert(Cs:code st=Yi)by(exact(eq_trans(YlT _ _ _ _ Site)C)).
lazymatch goal with G:evaluate(_,set_var _(ValWord first)s)=(None,?u)|-_=>exact(proj1(YPV st u first_offset_test(n2w 21)Cs G))end. }
lazymatch goal with V:eval ?st(panLang.Shift _ _ _)=Some ?v|-_=>assert(I:Ya st(strlit "first")first)by(unfold Ya;lazymatch goal with G:evaluate(?guard,?u)=(None,st)|-_=>rewrite(QaN.Ybg(strlit "first")guard eq_refl u st _ G Logic.I);apply YaS end);cbn[eval]in V;rewrite I in V;injection V as<- end.
exists(word_lsr first 2);split.
- unfold Ya;lazymatch goal with E:evaluate(?guard,_)=(None,?st)|-FLOOKUP(locals ?st)_=_=>rewrite(QaN.Ybg(strlit "count")guard eq_refl _ _ _ E Logic.I);apply YaS end.
- split;[exact Positive|rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in Small;lia].
Qed.
End QaGz.
Module QaH0.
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
Import QN QT QU QaM Qbg QaN Qam QJ QQ Qad Qbf QfV Q4g Q2t Qd0 QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGy QaGz QaGX QaGY QaGv Qa1 QaA Qax Qac Qad Qae QxR Qbl QcA QfX Qaj Qbf.
Lemma Yc0h {F}(s t:state 64 F)ret arr n:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "count")(n2w n) ->8<=w2n arr<=w2n Yy ->0<n<1073741824 ->evaluate(Ybyn,s)=(Some(panSem.Return ret),t) ->Yc0Z s t arr.
Proof.
intros M A C Fit N Run;rewrite Ybz0 in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i&u& [= <-] &U& ->).
destruct(returned_decl _ _ _ _ _ _ _ U)as(prev&v&P&V& ->).
lazymatch type of V with evaluate(_,?st)=_=>set(en:=st)in V end.
assert(Ae:Ya en(strlit "arr")arr)by(apply Yat;[discriminate|apply Yat;[discriminate|exact A]]).
assert(Ce:Ya en(strlit "count")(n2w n))by(apply Yat;[discriminate|apply Yat;[discriminate|exact C]]).
assert(I:Ya en(strlit "i")(n2w 0))by(apply Yat;[discriminate|apply YaS]).
destruct(QaA.YdO(While YPb split_row)_ _ _ _(fun st fin r E=>YfU(While YPb split_row)eq_refl st fin(Some(panSem.Return r))E)V)as(z&Loop&Finish).
pose proof(Yc0e arr n 0 en z M Ae I Ce Fit(N.le_0_l _) (proj2 N)Loop)as Keep.
assert(Az:Ya z(strlit "arr")arr)by(unfold Ya;rewrite(QaN.Ybg(strlit "arr") (While YPb split_row)eq_refl _ _ _ Loop Logic.I);exact Ae).
assert(Cz:Ya z(strlit "count")(n2w n))by(unfold Ya;rewrite(QaN.Ybg(strlit "count") (While YPb split_row)eq_refl _ _ _ Loop Logic.I);exact Ce).
destruct(Yc4 _ _ _ _ _ _ Finish)as(last&Put&End).
pose proof(Yc0a z last _ _ arr n(YI _ _ _ _ Loop M)Az Cz Fit N Put)as W.
unfold Ybyz in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval last _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _<-|discriminate End];intros a L;change(memory last a=memory s a);exact(eq_trans(W a L)(Keep a L)).
Qed.
Theorem Yc0i {F}(s t:state 64 F)ret arr n:mapped s ->Yn s arr ->8<=w2n arr<=w2n Yy ->Ya s(strlit "count")(n2w n) ->0<n<1073741824 ->evaluate(Ybye,s)=(Some(panSem.Return ret),t) ->Yc0Z s t arr.
Proof.
intros M H Fit Count N Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&u&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(Yd8 st u _ val(proj1 M)eq_refl Call)as(h&Hp&_&_& -> &Mem&_)end.
change(Yn s h)in Hp;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in Tail end.
assert(Ce:Ya en(strlit "count")(n2w n))by(apply Yat;[discriminate|exact Count]).
pose proof(Yc0h en last ret arr n(YI _ _ _ _ Call M) (YaS _ _ _)Ce Fit N Tail)as W.
intros a L;change(memory last a=memory s a);rewrite W by exact L;exact(f_equal(fun mem=>mem a)Mem).
Qed.
Theorem Yc0j {F}(start s t:state 64 F)ret arr:mapped start ->mapped s ->reached QG.entry_call start YbyZ s ->Yn s arr ->8<=w2n arr<=w2n Yy ->evaluate(YbyZ,s)=(Some(panSem.Return ret),t) ->Yc0Z s t arr.
Proof.
intros Ms M Site H Fit Run;pose proof(proj1 Ms)as Cs;change(evaluate(Seq Ybz3 YX2,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ybz3,s))as[r u]eqn:G in Run.
pose proof(YdJ _(Yt3 3)Ybz3 eq_refl s u r(proj1 M)G)as MG.
destruct r as[r|]in G,MG,Run.
{ injection Run as _<-;intros a _;exact(f_equal(fun obs=>fst obs a)MG). }
assert(Su:reached QG.entry_call start YX2 u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ G)]).
destruct(Yhh _ _ _ _ Ybz4 _ _ _ _ _ Su Run)as(b&last&P&At&_&Body).
destruct(YfS _ _ _ _ _ P)as(pre&Cut&Before).
pose proof(YI _ _ _ _ G M)as Mu.
pose proof(YdJ _(Yt3 3) (before_mark Ybyf YX2)eq_refl u pre _(proj1 Mu)Cut)as Clean.
assert(B:Yx b=Yx s)by(exact(eq_trans(eq_sym Before)(eq_trans Clean MG))).
assert(Hb:Yn b arr)by(unfold Yn;rewrite(f_equal snd B:globals b=globals s);exact H).
destruct(Yc0g start b Cs At)as(cnt&Count&Limit).
rewrite<-(n2w_w2n cnt)in Count.
assert(Mb:mapped b)by exact(path_mapped _ _ _ _ Ms At).
pose proof(Yc0i b last ret arr(w2n cnt)Mb Hb Fit Count Limit Body)as W.
destruct(YsJ _ _ _ _ _ P _ _ Body)as(z&R&Out);rewrite Run in R;injection R as<-.
intros a L;rewrite(f_equal fst Out:memory t=memory last),W by exact L;exact(f_equal(fun obs=>fst obs a)B).
Qed.
Theorem Yc0k {F}(start s t:state 64 F)ret arr:mapped start ->reached QG.entry_call start(Yh guestFn_decode_bytes_list)s ->Yn s arr ->8<=w2n arr<=w2n Yy ->evaluate(Yh guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->Yc0Z s t arr.
Proof.
intros M R Hp Fit E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Cont&Tail).
assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(YbyZ,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Ms)in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as Eq;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(Yc0j start entry z val arr M Ms Visit Hp Fit Call)as Keep end.
lazymatch type of Tail with evaluate(_,?bound)=_=>pose proof(YdJ _(Yb3 3)Yc0I eq_refl bound last _(proj1(path_mapped _ _ _ _ M Cont))Tail)as Clean end.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs2&pc2&ls2&rt2&v2&z2&last2&Args2&Look2&Call2&Tail2& ->).
rewrite Args in Args2;injection Args2 as<-;rewrite(proj1 Ms),Look in Look2;injection Look2 as<- <- <-.
rewrite Call in Call2;injection Call2 as<- <-;rewrite Tail in Tail2;injection Tail2 as<-.
intros a Earlier;change(memory last a=memory s a);rewrite(f_equal fst Clean:memory last=memory z);apply Keep,Earlier.
Qed.
End QaH0.
Module QaH1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i Q1U QgI QaGc QaGZ QaGY QaGs Q13 QaGe QaGt QaGu QaGv QaGw QaGx QLW QaH0.
Lemma Yc0l args:Yc0X(strlit "decode_requests")args.
Proof.
intros F start s vs pc ls rt z val a scratch M Ms A Look R Sc(hp&H&Earlier&Fit)Low E.
assert(Fn:FLOOKUP Yi(strlit "decode_requests")=Some([(strlit "p",One);(strlit "len",One)],(Yc0J,One)))by(vm_compute;reflexivity).
rewrite(proj1 Ms)in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
exact(Yc0P(set_locals ls(dec_clock s))z scratch hp a val Ms H Sc Low ltac:(lia)Fit E).
Qed.
Lemma Yc0m args:Yc0X(strlit "decode_bytes_list")args.
Proof.
intros F start s vs pc ls rt z val a scratch M Ms A Look R Sc(hp&H&Earlier&Fit)Low E.
assert(Fn:FLOOKUP Yi(strlit "decode_bytes_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One);(strlit "maxb",One)],(Yh guestFn_decode_bytes_list,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Ms)in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
exact(Yc0k start(set_locals ls(dec_clock s))z val hp M R H ltac:(lia)E a ltac:(lia)).
Qed.
Lemma Yc0n e sz lim:sz<>n2w 0 ->Yc0X(strlit "ssz_fixed_list_count")[e;panLang.Const sz;panLang.Const lim].
Proof.
intros NZ F start s vs pc ls rt z val a scratch M Ms A Look R Sc Floor Low E.
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in A;destruct(eval s e)as[v|]eqn:V in A;[injection A as<-|discriminate A].
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of E with evaluate(_,?st)=_=>exact(f_equal(fun obs=>fst obs a)(YbzB st z val sz(proj1 Ms)eq_refl NZ E))end.
Qed.
End QaH1.
Module QaH2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QaN Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import QaB Qa1 Qg2 QtU Qpy Qbg QaA QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ Qiv QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import Q3a Q2t Q5i Qa1 Q1U QgI QaGc QaGZ QaGY QaGs Q13 QaGe QaGt QaGu QaGv QaGw QaGx QjB QaA.
Lemma Yc0o first ctx p q:(forall k,QaN.framed k p=true) ->arithmetic_read_only(arithmetic_reader 5)p=true ->QcL.falls_through p=true ->Yc0R first ctx q ->Yc0R first ctx(Seq p q).
Proof.
intros Frame Safe Fall Rest F start s t si a scratch ret M R(Si&Types&Sc&Floor)Fit Low Sep E.
destruct(YaG p q s t ret Fall E)as(u&Read&Body).
pose proof(YdJ _(Yb3 5)p Safe s u _(proj1(path_mapped _ _ _ _ M R))Read)as Data.
assert(At:reached QG.entry_call start q u)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Read)]).
assert(K:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intro k;exact(QaN.Ybg k p(Frame k)_ _ _ Read Logic.I)).
assert(L:Yc0Q u si a scratch ctx).
{ split;[unfold Ya;rewrite K;exact Si|];split;[intros k sh A v;rewrite K;exact(Types k sh A v)|];rewrite(f_equal snd Data:globals u=globals s);auto. }
rewrite(Rest F start u t si a scratch ret M At L Fit Low Sep Body);exact(f_equal(fun obs=>fst obs a)Data).
Qed.
Definition witness_scan args:=While(Cmp Less(loc "i")(panLang.Const(n2w 3)))(scratch_row args).
Lemma Yc0p first ctx args q:ALOOKUP ctx(strlit "i")=None ->Yc0R first ctx q ->Yc0R first ctx(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(witness_scan args)q)).
Proof.
intros Fresh Rest F start s t si a scratch ret M R(Si&Types&Sc&Floor)Fit Low Sep E.
destruct(YDA _ _ _ _ _ _ _ _ _ R E)as(v&last&Init&_&Rb&Run);injection Init as<-.
set(b:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
assert(No:@YaMa F(fun _=>False)(witness_scan args))by(apply YaMb;intros x y w Bad;exact(Ys8(scratch_row args)eq_refl _ _ _ Bad)).
destruct(YdO(witness_scan args)q b last ret No Run)as(u&Loop&Body).
assert(Ru:reached QG.entry_call start q u)by(eapply reached_child;[exact Rb|exact(seq_right_run _ _ _ _ Loop)]).
destruct(Yc07 args 3 scratch a 0 b u Sc ltac:(apply YaS)ltac:(lia)ltac:(lia)ltac:(lia)Loop)as(W&G).
assert(K:forall k,k<>strlit "i" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k Ne;assert(Frame:QaN.framed k(witness_scan args)=true)by(change(negb(bool_decide(k=strlit "i"))=true);rewrite bool_decide_eq_false_2 by exact Ne;reflexivity).
rewrite(QaN.Ybg k _ Frame _ _ _ Loop Logic.I);unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(L:Yc0Q u si a scratch ctx).
{ split;[unfold Ya;rewrite K by discriminate;exact Si|];split.
- intros k sh A v;rewrite K by(intro Eq;subst k;congruence);exact(Types k sh A v).
- rewrite G;auto. }
pose proof(Rest F start u last si a scratch ret M Ru L Fit Low Sep Body)as End.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v2&final&Init&Run2& ->);injection Init as<-;unfold b in Run;rewrite Run in Run2;injection Run2 as<-;exact(eq_trans End W).
Qed.
End QaH2.
Module QaH3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM Qdh QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i Q1U QgI QaGc QaGZ QaGY QaGs Q13 QaGe QaGt QaGu QaGv QaGw QaGx QLW QaH1 QaH2 QaGj.
Ltac verify_input_tail:=repeat first[apply Yc0W;[lia|first[apply Yc0B|apply Yc0C;reflexivity|apply Yc0D;[lia|reflexivity]]|]|apply Yc0Y;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity|first[apply Yc0l|apply Yc0m|apply Yc0n;discriminate]|]|apply Yc0p;[reflexivity|]|apply Yc0U;[discriminate|]|apply Yc0o;[intro;reflexivity|vm_compute;reflexivity|reflexivity|]|apply Yc0S].
Theorem Yc0q:Yc0R 8[]Ybzf.
Proof. verify_input_tail. Qed.
Definition Yc0r:=match Qdh.find_binding(strlit "rq")Ybzf with|Some(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Theorem Yc0s:Yc0R 40[]Yc0r.
Proof. verify_input_tail. Qed.
End QaH3.
Module QaH4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qax Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaB Qc6 QaS Qbq Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS QaQ.
Import asm.
Import QxR QaB Qep.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGu.
Theorem Yc0t {F}(s t:state 64 F)name sh body bytes hp ret:arena_check Yc0H body=true ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(DecCall name sh(strlit "alloc")[panLang.Const bytes]body,s)=(Some(panSem.Return ret),t) ->YaJ(w2n hp+w2n bytes)(globals t).
Proof.
intros Safe M Hp Fit E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u&Args&Look&Alloc&Run& ->).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(Yd8 en z bytes v(proj1 M)eq_refl Alloc)as(p&H&Room&Cap& -> &_&G);pose proof(YI _ _ _ _ Alloc(M:mapped en))as Mz end.
change(Yn s p)in H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(Floor:YaJ(w2n hp+w2n bytes)(globals z))by(exists(Yac hp bytes);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|split;auto]).
lazymatch type of Run with evaluate(_,?en)=_=>exact(Yqo _(Yts _)_(decoder_heap_sound _)body Safe en u _ Mz Floor Run Logic.I)end.
Qed.
Definition payload_fields_body:=match Yh guestFn_decode_payload with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem Yc0u {F}(s t:state 64 F)pl ret:mapped s ->Yn s pl ->w2n pl<=w2n Yy ->evaluate(Yh guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->YaJ(w2n pl+136)(globals t).
Proof.
intros M H Fit E;destruct(YaG YbyP(DecCall(strlit "pl")One(strlit "alloc")[panLang.Const(n2w 136)]payload_fields_body)s t ret eq_refl E)as(a&Gate&Run).
pose proof(YdJ _(Yb3 3)YbyP eq_refl s a _(proj1 M)Gate)as Clean.
exact(Yc0t a t _ _ payload_fields_body(n2w 136)pl ret eq_refl(YI _ _ _ _ Gate M)ltac:(unfold Yn;rewrite(f_equal snd Clean:globals a=globals s);exact H)Fit Run).
Qed.
End QaH4.
Module QaH5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qam Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QeM QaO QaK Qa4 Qg2 QtU Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV QBe Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGj QaH3 QLW QaGx QaH4.
Lemma Yc0v {F}(start s t:state 64 F)si ret:reached QG.entry_call start Ybzf s ->Ya s(strlit "si")si ->evaluate(Ybzf,s)=(Some(panSem.Return ret),t) ->ret=ValWord si.
Proof.
intros R Si E;assert(Site:prefix_target return_mark[strlit "si"]Ybzf=Some(panLang.Return(loc "si")))by reflexivity.
destruct(checked_prefix _ _ _ _ Site _ _ _ _ _ R E)as(b&last&At&Slots&Run).
apply Yvs in Run;change(FLOOKUP(locals b)(strlit "si")=Some ret)in Run;rewrite(Slots _(or_introl eq_refl)),Si in Run;congruence.
Qed.
Theorem Yc0w {F}(start s t:state 64 F)si pl scratch raw n ret:mapped start ->reached QG.entry_call start YRK s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->extra.OPT_MMAP(eval s)Ybzd=Some[ValWord raw;ValWord n] ->evaluate(YRK,s)=(Some(panSem.Return ret),t) ->ret=ValWord si/\memory t si=panSem.Word pl/\memory t pl=panSem.Word raw/\ (forall bound:word 64,w2n raw+w2n n<=w2n bound ->w2n(raw+n2w 32)%w+27<=w2n bound).
Proof.
intros M Site Si Hp Sc Gap Order Fit A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Shape&Cont&Body& ->).
rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_payload,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(P:Ya entry(strlit "p")raw)by reflexivity.
assert(L:Ya entry(strlit "len")n)by reflexivity.
destruct(YbzO start entry z raw pl scratch val M Visit P Hp Sc ltac:(lia)Fit Call)as(-> &Raw).
destruct(Yc4 _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(install:=b)in*end.
assert(SiB:Ya install(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
assert(PlB:Ya install(strlit "pl")pl)by apply YaS.
pose proof(Ybj install(strlit "si")si(n2w 0)SiB)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbT install u _(loc "pl")si pl Dest PlB Put)as(_&W&Rest).
assert(At:reached QG.entry_call start Ybzf u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
destruct(Ybr _ _ _ _ Put)as(Locs&G).
assert(Siu:Ya u(strlit "si")si)by(unfold Ya;rewrite Locs;exact SiB).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbU(strlit "ssz_offs")_(YbM(strlit "ssz_offs")6) (Yh guestFn_decode_payload)eq_refl entry z _(proj1 Ms)Call);exact Sc. }
destruct(Yc0u entry z pl(ValWord pl)Ms Hp Fit Call)as(hp&Hz&Room&Cap).
assert(Hu:Yn u hp)by(unfold Yn;rewrite G;exact Hz).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sz).
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(a=si \/w2n si+96<=w2n a) ->memory last a=memory u a).
{ intros a Low Earlier Where;apply(Yc0q F start u last si a scratch ret M At);[|pose proof(w2n_lt pl);lia|exact Low|destruct Where as[->|];[left;lia|right;assumption]|exact Tail].
split;[exact Siu|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;auto]. }
split;[exact(Yc0v start u last si ret At Siu Tail)|].
split;[change(memory last si=panSem.Word pl);rewrite(Keep si Gap ltac:(lia) (or_introl eq_refl));exact W|];split.
- change(memory last pl=panSem.Word raw);rewrite(Keep pl ltac:(lia)ltac:(lia) (or_intror Order)),Rest by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Raw.
- intros bound Room0;exact(YbyR entry z _ raw n bound(proj1 Ms)L Call Room0).
Qed.
End QaH5.
Module QaH6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QfX Qa4 Qa1 Qg2 QtU QcA Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i Qa1 QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaH5.
Definition Yc0x {F}(t:state 64 F)ret si pl raw:=ret=ValWord si/\memory t si=panSem.Word pl/\memory t pl=panSem.Word raw.
Lemma Yc0y {F}(s t:state 64 F)ret si pl raw:memory t=memory s ->Yc0x s ret si pl raw ->Yc0x t ret si pl raw.
Proof. unfold Yc0x;intros ->;auto. Qed.
Lemma Yc0z {F} k sh e q root(start s t:state 64 F)ret:reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->exists v u,eval s e=Some v/\reached root start q(set_var k v s) /\evaluate(q,set_var k v s)=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intros At Run;destruct(YDA _ _ _ _ _ _ _ _ _ At Run)as(v&u&Ev&Sh&R&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v2&u2&Ev2&Tail2& ->);rewrite Ev in Ev2;injection Ev2 as<-;rewrite Tail in Tail2;injection Tail2 as<-;exists v,u;auto.
Qed.
Theorem Yc10 {F}(start s t:state 64 F)scratch lo hi rq n base(limit si pl:word 64)ret:mapped start ->reached QG.entry_call start Ybzg s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s pl ->Ya s(strlit "si")si ->Ya s(strlit "np")base ->Ya s(strlit "o_pl")lo ->Ya s(strlit "o_vh")hi ->Ya s(strlit "o_rq")rq ->Ya s(strlit "nlen")n ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n base+w2n n<=w2n limit ->evaluate(Ybzg,s)=(Some(panSem.Return ret),t) ->Yc0x t ret si pl(base+n2w 44)%w/\w2n((base+n2w 44)+n2w 32)%w+27<=w2n limit.
Proof.
intros M Site Sc Hp Si Np Lo Hi Rq Len Gap Order Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
destruct(Yhh _ _ _ _ Ybzn _ _ _ _ _ Site E)as(b&last&Path&At&Slots&Run).
destruct(YfS _ _ _ _ _ Path)as(pre&Cut&Data).
destruct(Ybzm s pre scratch lo hi rq n base limit C Sc Lo Hi Rq Len ltac:(pose proof(w2n_lt pl);lia)Room Cut)as(-> &Bound).
assert(Keys:forall k,List.In k request_keys ->forall w,Ya s k w ->Ya b k w)by(intros k InK w Word;unfold Ya;rewrite(Slots k InK);exact Word).
assert(Globals:forall key,call_global_check key(preserves_key key 5)Ybzh=true ->FLOOKUP(globals b)key=FLOOKUP(globals s)key).
{ intros key Check;rewrite<-(f_equal snd Data:globals pre=globals b);exact(YbU _ _(YbM _ 5)_ Check s pre None C Cut). }
assert(Args:extra.OPT_MMAP(eval b)Ybzd=Some[ValWord(base+n2w 44)%w;ValWord(hi-n2w 44)%w]).
{ cbn[Ybzd extra.OPT_MMAP loc eval].
rewrite(Keys(strlit "np")ltac:(cbn;auto)_ Np),(Keys(strlit "o_pl")ltac:(cbn;auto)_ Lo),(Keys(strlit "o_vh")ltac:(cbn;auto)_ Hi).
change(Some[ValWord(base+(n2w 44+n2w 0))%w;ValWord(hi-n2w 44)%w]=Some[ValWord(base+n2w 44)%w;ValWord(hi-n2w 44)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Yc0w start b last si pl scratch(base+n2w 44)%w(hi-n2w 44)%w ret M At(Keys(strlit "si")ltac:(cbn;auto)_ Si)ltac:(unfold Yn;rewrite Globals by reflexivity;exact Hp)ltac:(rewrite Globals by reflexivity;exact Sc)Gap Order Fit Args Run)as(Out&Obj&Raw&Range).
destruct(YsJ _ _ _ _ _ Path _ _ Run)as(z&Run2&Data2);rewrite E in Run2;injection Run2 as<-.
split;[apply(Yc0y last t _ _ _ _(f_equal fst Data2));exact(conj Out(conj Obj Raw))|exact(Range limit Bound)].
Qed.
End QaH6.
Module QaH7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX QaN Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaH6 QaGm QaGn.
Theorem Yc11 {F}(start s t:state 64 F)scratch n base(limit si pl:word 64)ret:mapped start ->reached QG.entry_call start YZl s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s pl ->Ya s(strlit "si")si ->Ya s(strlit "np")base ->Ya s(strlit "nlen")n ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n base+w2n n<=w2n limit ->evaluate(YZl,s)=(Some(panSem.Return ret),t) ->Yc0x t ret si pl(base+n2w 44)%w/\w2n((base+n2w 44)+n2w 32)%w+27<=w2n limit.
Proof.
intros M Site Sc Hp Si Np Len Gap Order Fit Room E.
destruct(Yc0z _ _ _ _ _ _ _ _ _ Site E)as(v0&t0&Eval0&Site0&E0&Mem0).
destruct(Yyk _ _ _ _ Eval0)as(lo& ->).
destruct(Yc0z _ _ _ _ _ _ _ _ _ Site0 E0)as(v1&t1&Eval1&Site1&E1&Mem1).
destruct(Yyk _ _ _ _ Eval1)as(hi& ->).
destruct(Yc0z _ _ _ _ _ _ _ _ _ Site1 E1)as(v2&t2&Eval2&Site2&E2&Mem2).
destruct(Yyk _ _ _ _ Eval2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Old:forall k w,k<>strlit "o_rq" ->k<>strlit "o_vh" ->k<>strlit "o_pl" ->Ya s k w ->Ya b k w).
{ intros k w X Y Z H;unfold b;apply Yat;[congruence|apply Yat;[congruence|apply Yat;congruence]]. }
assert(Lo:Ya b(strlit "o_pl")lo)by(unfold b;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(Hi:Ya b(strlit "o_vh")hi)by(unfold b;apply Yat;[discriminate|apply YaS]).
destruct(Yc10 start b t2 scratch lo hi rq n base limit si pl ret M Site2 Sc Hp(Old(strlit "si")_ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Si) (Old(strlit "np")_ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Np)Lo Hi ltac:(apply YaS) (Old(strlit "nlen")_ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Len)Gap Order Fit Room E2)as(Cells&Range);split;[eapply Yc0y;[exact(eq_trans Mem0(eq_trans Mem1 Mem2))|exact Cells]|exact Range].
Qed.
Theorem Yc12 {F}(start s t:state 64 F)p wit si ret:reached QG.entry_call start Ybzo s ->code s=Yi ->Ya s(strlit "p")p ->Ya s(strlit "si")si ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->evaluate(Ybzo,s)=(Some(panSem.Return ret),t) ->exists u last,reached QG.entry_call start YZl u/\ evaluate(YZl,u)=(Some(panSem.Return ret),last) /\memory t=memory last/\globals u=globals s/\ Ya u(strlit "si")si/\Ya u(strlit "np")(p+n2w 16)%w/\Ya u(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(Yc0z _ _ _ _ _ _ _ _ _ Site E)as(v&last&A&R&Run&M1).
cbn[eval extra.OPT_MMAP]in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0)in A;injection A as<-.
destruct(Yc0z _ _ _ _ _ _ _ _ _ R Run)as(n&last2&B&R2&Run2&M2).
lazymatch type of B with eval ?st _=_=>set(en:=st)in*end.
assert(Oe:Ya en(strlit "o_npr")(n2w 16))by(apply Yat;[discriminate|exact O]).
assert(We:Ya en(strlit "o_wit")wit)by(apply Yat;[discriminate|exact W]).
cbn[eval extra.OPT_MMAP]in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n)in B;injection B as<-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YaG Ybzp YZl bound last2 ret eq_refl Run2)as(u&Gate&Tail).
pose proof(YdJ _(Yb3 3)Ybzp eq_refl bound u None C Gate)as D.
assert(K:forall key w,Ya bound key w ->Ya u key w)by(intros key w;unfold Ya;rewrite(QaN.Ybg key Ybzp eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
repeat split;apply K;unfold bound,en;repeat first[apply YaS|apply Yat;[discriminate|]|assumption].
Qed.
End QaH7.
Module QaH8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qax Qa7 Qad Qam Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO Qg2 QtU Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaH6 QaH7 QaGo QLW.
Theorem Yc13 {F}(start s t:state 64 F)scratch p wit si(limit:word 64)ret:mapped start ->reached QG.entry_call start Ybzq s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s si ->Ya s(strlit "p")p ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit ->evaluate(Ybzq,s)=(Some(panSem.Return ret),t) ->Yc0x t ret si(Yac si(n2w 96)) (p+n2w 60)%w/\w2n(p+n2w 92)%w+27<=w2n limit.
Proof.
intros M R Sc H P O W Low Fit Bound E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Alloc&_&Cont&Body& ->).
injection Args as<-;unfold lookup_code in Look;rewrite C,Yey in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 96)val C eq_refl Alloc)as(h&Ptr&Room&Limit& -> &Mem&G)end.
change(Yn s h)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-;specialize(Room Fit).
change(w2n si+96<=w2n(Yac si(n2w 96)))in Room.
destruct(Yc4 _ _ _ _ _ _ Body)as(a&Put&Tail);destruct(Ybr _ _ _ _ Put)as(La&Ga).
assert(Ra:reached QG.entry_call start Ybzo a)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->Ya s key w ->Ya a key w)by(intros key w Ne V;unfold Ya;rewrite La;apply Yat;[congruence|exact V]).
assert(Si:Ya a(strlit "si")si)by(unfold Ya;rewrite La;apply YaS).
destruct(Yc12 start a last p wit si ret Ra(proj1(path_mapped _ _ _ _ M Ra)) (Keep(strlit "p")_ ltac:(discriminate)P)Si(Keep(strlit "o_npr")_ ltac:(discriminate)O) (Keep(strlit "o_wit")_ ltac:(discriminate)W)Tail)as(b&done_&Rb&Run&MemLast&Gb&Sb&Np&Len).
assert(Globals:globals b=globals s|+ (strlit "heap_ptr",ValWord(Yac si(n2w 96))))by(rewrite Gb,Ga;exact G).
destruct(Yc11 start b done_ scratch(wit-n2w 16)%w(p+n2w 16)%w limit si(Yac si(n2w 96))ret M Rb ltac:(rewrite Globals,FLOOKUP_UPDATE;exact Sc)ltac:(unfold Yn;rewrite Globals,FLOOKUP_UPDATE;reflexivity)Sb Np Len Low Room Limit Bound Run)as(Cells&Range).
rewrite<-WORD_ADD_ASSOC,word_add_n2w in Cells;rewrite<-WORD_ADD_ASSOC,word_add_n2w,<-WORD_ADD_ASSOC,word_add_n2w in Range.
split;[apply(Yc0y done_ _ _ _ _ _ MemLast);exact Cells|exact Range].
Qed.
End QaH8.
Module QaH9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QaN QZ Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QU.
Import asm.
Import QxR QaB Qdd.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaH8 QaH6.
Theorem Yc14 {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:mapped start ->reached QG.entry_call start Ybzr s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->w2n p+w2n n<=w2n limit ->evaluate(Ybzr,s)=(Some(panSem.Return ret),t) ->Yc0x t ret si(Yac si(n2w 96)) (p+n2w 60)%w/\w2n(p+n2w 92)%w+27<=w2n limit.
Proof.
intros M R Sc Hp P Len Low Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(YaG Ybzs Ybzt s t ret eq_refl E)as(a&Check&Run).
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord n])by(cbn[extra.OPT_MMAP eval loc];rewrite Sc,Len;reflexivity).
destruct(Ybzc s a _ scratch(n2w 16)n 2 p limit C Args ltac:(lia)Check Room)as(wit&F0&F1&Bound).
pose proof(YdJ _(Yb3 5)Ybzs eq_refl s a _ C Check)as Data.
assert(G:globals a=globals s)by exact(f_equal snd Data).
assert(Sca:FLOOKUP(globals a)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite(QaN.Ybg(strlit "p")Ybzs eq_refl _ _ _ Check Logic.I);exact P).
assert(Ra:reached QG.entry_call start Ybzt a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Check)]).
destruct(Yc0z _ _ _ _ _ _ _ _ _ Ra Run)as(v&last&Read&R1&Run1&M1).
destruct(YgT _ _ _ Read)as(w& ->);pose proof(YlY a(Var Global(strlit "ssz_offs"))scratch w Sca Read)as First;rewrite F0 in First;injection First as<-.
destruct(Yc0z _ _ _ _ _ _ _ _ _ R1 Run1)as(val&last2&Read2&R2&Run2&M2).
lazymatch type of Read2 with eval ?st _=_=>set(b:=st)in*end.
destruct(YgT _ _ _ Read2)as(w& ->).
assert(Addr:eval b(YbzE 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval b(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn[eval extra.OPT_MMAP];rewrite(Sca:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(YlY b _ _ _ Addr Read2)as Second;change(memory a(scratch+n2w 8)%w=panSem.Word w)in Second;rewrite F1 in Second;injection Second as<-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Pe:Ya en(strlit "p")p)by(unfold en,b;apply Yat;[discriminate|apply Yat;[discriminate|exact Pa]]).
assert(O:Ya en(strlit "o_npr")(n2w 16))by(unfold en,b;apply Yat;[discriminate|apply YaS]).
destruct(Yc13 start en last2 scratch p wit si limit ret M R2 Sca ltac:(change(Yn a si);unfold Yn;rewrite G;exact Hp)Pe O ltac:(apply YaS)Low Fit Bound Run2)as(Cells&Range);split;[exact(Yc0y last2 t _ _ _ _(eq_trans M1 M2)Cells)|exact Range].
Qed.
End QaH9.
Module QaHA.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO QaB Qg2 QtU Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ Qaa QU QbC.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe Q13 QaH9 QaH6.
Theorem Yc15 {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_stateless_input)s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->w2n p+w2n n<=w2n limit ->evaluate((Yh guestFn_decode_stateless_input),s)=(Some(panSem.Return ret),t) ->Yc0x t ret si(Yac si(n2w 96)) (p+n2w 62)%w/\w2n(p+n2w 94)%w+27<=w2n limit.
Proof.
intros M R0 Sc Hp P Len Low Fit Room E0;pose proof(proj1(path_mapped _ _ _ _ M R0))as C.
destruct(YaG(Ybzv 0) (YLb 1)s t ret eq_refl E0)as(s1&H0&E1).
assert(R1:reached QG.entry_call start(YLb 1)s1)by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(YaG(Ybzv 1) (YLb 2)s1 t ret eq_refl E1)as(s2&H1&E2).
assert(R2:reached QG.entry_call start(YLb 2)s2)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(YaG(Ybzv 2) (YLb 3)s2 t ret eq_refl E2)as(s3&H2&E3).
assert(R3:reached QG.entry_call start(YLb 3)s3)by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(YaG(Ybzv 3) (YLb 4)s3 t ret eq_refl E3)as(s4&H3&E4).
assert(R4:reached QG.entry_call start(YLb 4)s4)by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(YaG(Ybzv 4) (YLb 5)s4 t ret eq_refl E4)as(s5&H4&E5).
assert(R5:reached QG.entry_call start(YLb 5)s5)by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(YaG(Ybzv 5) (YLb 6)s5 t ret eq_refl E5)as(s6&H5&E6).
assert(R6:reached QG.entry_call start(YLb 6)s6)by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(YaG(Ybzv 6) (YLb 7)s6 t ret eq_refl E6)as(s7&H6&E7).
assert(R7:reached QG.entry_call start(YLb 7)s7)by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(YPV _ _ _ _ C H0)as(G& ->);destruct(YPV _ _ _ _ C H1)as(_& ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))in G;cbn[eval loc]in G;rewrite Len in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64))with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(Yc5 _ _ _ _ H2)as(v&V& ->);pose proof(Ybj s(strlit "p")p(n2w 2)P)as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v)in V;rewrite Val in V;injection V as<-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s)in*.
assert(La:Ya a(strlit "len")n)by(apply Yat;[discriminate|exact Len]).
destruct(Yc5 _ _ _ _ H3)as(v&V& ->);cbn[eval extra.OPT_MMAP]in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v)in V;injection V as<-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a)in*.
destruct(YPV b _ _ _ C H4)as(_& ->).
destruct(Ybr _ _ _ _ H5)as(L6&G6);destruct(Ybr _ _ _ _ H6)as(L7&G7).
assert(Lb:Ya s7(strlit "len")(n-n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply YaS).
assert(Pb:Ya s7(strlit "p")(p+n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply Yat;[discriminate|apply YaS]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit)by(rewrite Yq by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64))with 2;lia).
destruct(Yc14 start s7 t scratch(p+n2w 2)%w(n-n2w 2)%w si limit ret M R7 ltac:(rewrite G7,G6;exact Sc)ltac:(unfold Yn;rewrite G7,G6;exact Hp)Pb Lb Low Fit Bound E7)as(Cells&Range).
rewrite<-WORD_ADD_ASSOC,word_add_n2w in Cells,Range;auto.
Qed.
End QaHA.
Module QaHB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13.
Definition YRI:=match Yh guestFn_decode_host_input with Seq _ q=>q|_=>panLang.Skip end.
End QaHB.
Module QaHC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB Qda QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaGq QfC Qa01 QaHA QaH6 QaHB QLW.
Lemma returning_tail_memory {F}(s t:state 64 F)f args ret:evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption||reflexivity.
Qed.
Theorem Yc16 input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start YRI s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YRI,s)=(Some(panSem.Return ret),t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Yc0x t ret si(Yac si(n2w 96)) (base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M R Hp Sc Low Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ybzx input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(Yc15 start entry end_ scratch base(n2w(LENGTH input)) (Yac base(n2w(LENGTH input)+n2w 8)%w) (Yac base(n2w(LENGTH input)+n2w 8)%w)ret M EndR(eq_trans Snew Sc)Hnew eq_refl eq_refl ltac:(lia)Limit ltac:(unfold Yy6 in Space;lia)Run)as(Cells&Range)end.
split;[exact(Yc0y end_ last _ _ _ _ Mem Cells)|exact Range].
Qed.
End QaHC.
Module QaHD.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QQ Qg2 Qbq.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ffi.
Import HostMemory.
Import SourceSemantics.
Import list.
Definition Yc17 host(st:ffi_state HostMemory):=ffi_state_oracle st=sourceOracle/\ffi_state_ffi_state st=host.
Lemma Yc18 host st config bytes next response:Yc17 host st ->call_FFI st(SharedMem MappedRead)config bytes=FFI_return next response ->Yc17 host next.
Proof.
intros(Oracle&Data)Read;unfold call_FFI in Read;rewrite Oracle,Data in Read;cbn[sourceOracle sharedOracle]in Read.
change(negb(bool_decide(SharedMem MappedRead=ExtCall(strlit[]))))with true in Read;cbn iota in Read.
destruct(readHost _ _)in Read;[|discriminate Read];destruct(_=?_)in Read;[injection Read as<- <-;split;reflexivity|discriminate Read].
Qed.
Lemma Yc19 host vk key addr nb(s t:state 64 HostMemory)r:Yc17 host(panSem.ffi s) ->sh_mem_load vk key addr nb s=(r,t) ->Yc17 host(panSem.ffi t).
Proof.
intros H E;unfold sh_mem_load in E;destruct(nb=?0)in E;destruct(classical_dec _)in E;try solve[injection E as<- <-;exact H].
all:destruct(call_FFI _ _ _ _)eqn:Read in E;injection E as<- <-;first[exact H|eapply Yc18;[exact H|exact Read]].
Qed.
Definition Yc1A(initial:HostMemory)p:=forall(s t:state 64 HostMemory)r,mapped s ->Yc17 initial(panSem.ffi s) ->evaluate(p,s)=(r,t) ->successful r ->Yc17 initial(panSem.ffi t).
Definition Yc1B(initial:HostMemory)f:=forall(vs:list(panSem.v 64))p ls sh,lookup_code Yi f vs=Some(p,(ls,sh)) ->forall(s t:state 64 HostMemory)v,mapped s ->Yc17 initial(panSem.ffi s) ->evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) ->Yc17 initial(panSem.ffi t).
Definition read_env initial allow:=forall f,allow f=true ->Yc1B initial f.
Import finite_map.
Import string.
Definition Yc1C(p:prog 64) :=match p with|ShMemLoad _ _ _ _|Assign _ _ _|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|panLang.Return _|Raise _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Fixpoint Yc1D(allow:mlstring->bool) (p:prog 64) :=match p with|Seq a b|If _ a b=>Yc1D allow a&&Yc1D allow b|Dec _ _ _ b|While _ b=>Yc1D allow b|DecCall _ _ f _ b=>allow f&&Yc1D allow b|panLang.Call(Some(None,None))f _|panLang.Call None f _=>allow f|panLang.Call(Some(Some(k,key),None))f _=>allow f|_=>Yc1C p end.
Lemma Yc1E initial p:Yc1C p=true ->Yc1A initial p.
Proof.
destruct p;cbn[Yc1C];try discriminate;intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;try solve[repeat match type of E with context[match eval _ _ with _=>_ end]=>destruct(eval _ _)as[[[addr]| | ]|]eqn:V in E;try solve[injection E as<- <-;exact A]end;destruct(lookup_kvar _ _ _)as[[[w]| | ]|]in E;try solve[injection E as<- <-;exact A];eapply Yc19;[exact A|exact E]];repeat first[solve[injection E as<- <-;exact A]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
all:injection E as<- <-;destruct v;exact A.
Qed.
Lemma Yc1F initial g b:Yc1A initial b ->Yc1A initial(While g b).
Proof.
intros P s;remember(clock s)as fuel eqn:K;revert s K;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as<- <-;exact A].
destruct(bool_decide _);[injection E as<- <-;exact A|].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;exact A|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[dec_clock clock set_clock]in Le.
destruct o as[exit|];[destruct exit|];try solve[injection E as<- <-;eapply(P(dec_clock s)_ _ M A B);exact Ok||exact I];try solve[injection E as<- <-;contradiction].
all:exact(IH(clock u)ltac:(lia)u eq_refl t r(YI _ _ _ _ B M) (P(dec_clock s)_ _ M A B I)E Ok).
Qed.
Lemma Yc1G initial allow:read_env initial allow ->forall p,Yc1D allow p=true ->Yc1A initial p.
Proof.
intros Env p;induction p;cbn[Yc1D];try apply Yc1E;try apply IHp;try(intros Check;apply Yc1F,IHp,Check).
all:intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as<- <-;exact A];destruct(bool_decide _);[|injection E as<- <-;exact A].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;match type of B with evaluate(_,?u0)=_=>exact(IHp Check u0 _ _ M A B Ok)end.
- apply Bool.andb_true_iff in Check as[CL CR];destruct(evaluate(p1,st))as[[r1|]u]eqn:B;[injection E as<- <-;exact(IHp1 CL _ _ _ M A B Ok)|].
exact(IHp2 CR _ _ _(YI _ _ _ _ B M) (IHp1 CL _ _ _ M A B I)E Ok).
- apply Bool.andb_true_iff in Check as[CL CR];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;exact A].
destruct(negb _);[exact(IHp1 CL _ _ _ M A E Ok)|exact(IHp2 CR _ _ _ M A E Ok)].
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact A];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock st=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as[[[[kind key]|] [handler|]]|];try destruct handler as[tag[slot handler]];cbn[Yc1C]in Check;try discriminate Check.
all:destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
all:pose proof(Env _ Check _ _ _ _ L(dec_clock st)u _ M A B)as Post;destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;first[exact Post|destruct kind;exact Post].
- apply Bool.andb_true_iff in Check as[C1 C2];destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact A].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock st=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact(IHp C2 tail_state _ _(YI _ _ _ _ B M) (Env _ C1 _ _ _ _ L(dec_clock st)_ _ M A B)Tail Ok)end.
Qed.
Import finite_map.
Import string.
Definition Yc1H(allow:mlstring->bool)f:=match FLOOKUP Yi f with|Some(_,(p,_))=>if Yc1D allow p then fun name=>if decide(name=f)then true else allow name else allow|None=>allow end.
Lemma Yc1I initial allow f:read_env initial allow ->read_env initial(Yc1H allow f).
Proof.
intros Env;unfold Yc1H;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Decl;[|exact Env].
destruct(Yc1D allow body)eqn:Check;[|exact Env].
intros name;destruct(decide(name=f))as[->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact(Yc1G initial allow Env body Check st t _ M A Run I)end.
Qed.
Definition Yc1J:=map strlit["ssz_fail";"ssz_check_offsets";"host_input_byte";"host_input_le32";"precheck_host_ssz_header"].
Definition Yc1K:=fold_left Yc1H Yc1J(fun _=>false).
Lemma Yc1L host:read_env host Yc1K.
Proof. apply(Yp4 Yc1H(read_env host) (Yc1I host));intros f Bad;discriminate Bad. Qed.
End QaHD.
Module QaHE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHD Qa38 Qag.
Definition Yc1M f:=existsb(fun k=>bool_decide(f=k))Yc1J.
Lemma Yc1N key:forallb(entry_ok key Yc1M)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc1O {F}(s t:state 64 F)key:code s=Yi ->evaluate(Y8r,s)=(None,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C E;exact(Yao key Yc1M(Yc1N key)(Y8r,s)C eq_refl _ _ E). Qed.
Theorem Yc1P host(s t:state 64 HostMemory):mapped s ->Yc17 host(panSem.ffi s) ->evaluate(Y8r,s)=(None,t) ->Yc17 host(panSem.ffi t).
Proof. intros M Matches E;exact(Yc1G host _(Yc1L host)Y8r eq_refl s t None M Matches E Logic.I). Qed.
End QaHE.
Module QaHF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE Qa38.
Theorem Yc1Q input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Yc0x t ret si(Yac si(n2w 96)) (base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M R Hp Sc Gap Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaG Y8r YRI s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start YRI a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc1P(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
exact(Yc16 input start a t base scratch ret M Ra ltac:(unfold Yn;rewrite(Yc1O s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(Yc1O s a _(proj1 Ms)Pre);exact Sc)Gap Fit Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
End QaHF.
Module QaHG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qsg Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaF7 QjN QkL Qsg.
Theorem Yc1R input(start s t:state 64 HostMemory)base scratch:mapped start ->reached QG.entry_call start Yf4 s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Yf4,s)=(None,t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Ya t(strlit "si")si/\memory t si=panSem.Word(Yac si(n2w 96)) /\ memory t(Yac si(n2w 96))=panSem.Word(base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M Site Hp Sc Gap Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Yf4 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Ybrl L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(Yc1Q input start en u base scratch rv M At Hp Sc Gap Fit Al O H Dom Run)as((Eq&Obj&Raw) &Bound);subst rv end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
split;[apply YaS|exact(conj Obj(conj Raw Bound))].
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y7w Ya1b);[reflexivity|exact E].
Qed.
End QaHG.
Module QaHH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaB Qc6 QaS Qfs Qg2 QtU Qpy QiP.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS QaQ QcB.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGu.
Definition Yc1S {F}(s:state 64 F):=exists scratch,FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\YaJ(w2n scratch+32)(globals s).
Definition Yc1T:=match Yh guestFn_ssz_init with Seq g _=>g|_=>panLang.Skip end.
Definition Yc1U:=match Yh guestFn_ssz_init with Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition Yc1V f:=bool_decide(f=strlit "alloc" \/f=strlit "trap_with").
Lemma Yc1W:forallb(entry_ok(strlit "ssz_offs")Yc1V)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc1X {F}(s t:state 64 F)ret:mapped s ->Yc1S s ->evaluate(Yh guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->Yc1S t.
Proof.
intros M(old&S&hp&H&Gap&Fit)E.
change(evaluate(Seq Yc1T(Seq(Ymm(strlit "ssz_len_chunk")32)(Seq(Ymm(strlit "ssz_offs")64)Yc1U)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yc1T,s))as[r a]eqn:Guard in E.
pose proof(YdJ _(Yb3 2)Yc1T eq_refl s a r(proj1 M)Guard)as Data.
destruct r as[r|]in E,Guard,Data.
{ injection E as _<-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(YI _ _ _ _ Guard M)as Ma;destruct(YaG(Ymm(strlit "ssz_len_chunk")32)_ a t ret eq_refl E)as(b&First&E1).
destruct(YaG(Ymm(strlit "ssz_offs")64)_ b t ret eq_refl E1)as(c&Second&Tail).
destruct(Ytu a b _ 32 hp(proj1 Ma)ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H)Fit eq_refl First)as(Room1&Hi1&_&G1).
set(scratch:=Yac hp(n2w 32))in*;pose proof(YI _ _ _ _ First Ma)as Mb.
destruct(Ytu b c _ 64 scratch(proj1 Mb)ltac:(rewrite G1,!FLOOKUP_UPDATE;reflexivity)Hi1 eq_refl Second)as(Room2&Hi2&_&G2).
pose proof(YI _ _ _ _ Second Mb)as Mc.
assert(Floor:YaJ(w2n scratch+32)(globals c))by(exists(Yac scratch(n2w 64));split;[rewrite G2,!FLOOKUP_UPDATE;reflexivity|lia]).
exists scratch;split.
- rewrite(Yao _ _ Yc1W(Yc1U,c) (proj1 Mc)eq_refl _ _ Tail);change(FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch));rewrite G2,FLOOKUP_UPDATE;reflexivity.
- exact(Yqo _(Yts _)YPq(YbJn _)Yc1U eq_refl c t _ Mc Floor Tail Logic.I).
Qed.
End QaHH.
Module QaHI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Fixpoint declared_literal key(prior:option(word 64))(ds:list(decl 64)):=match ds with|[]=>prior|panLang.Decl _ name e::tail=>declared_literal key(if decide(key=name)then match e with panLang.Const w=>Some w|_=>None end else prior)tail|_::tail=>declared_literal key prior tail end.
Lemma Yc1Y {F} key ds(s t:state 64 F)prior: (forall w,prior=Some w ->FLOOKUP(globals s)key=Some(ValWord w)) ->evaluate_decls s ds=Some t ->forall w,declared_literal key prior ds=Some w ->FLOOKUP(globals t)key=Some(ValWord w).
Proof.
revert s prior;induction ds as[|d ds IH];intros s prior Before E w Quote.
- injection E as<-;exact(Before w Quote).
- rewrite evaluate_decls_cons_cases in E;destruct d;cbn[declared_literal]in Quote;try solve[destruct(andb _ _)in E;[refine(IH _ _ _ E w Quote);exact Before|discriminate E]|exact(IH s prior Before E w Quote)].
destruct(eval _ _)as[v|]eqn:V in E;[|discriminate E];destruct(bool_decide _)in E;[|discriminate E].
refine(IH _ _ _ E w Quote);cbn[set_globals globals];intros x Lit;rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Same|Different].
+subst.
lazymatch type of V with eval _ ?e=_=>destruct e;try discriminate Lit end;injection Lit as<-;destruct(decide(m=m));[exact(eq_sym V)|congruence].
+destruct(decide _)as[Eq|Ne];[congruence|apply Before,Lit].
Qed.
Theorem Yc1Z {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->FLOOKUP(globals t)(strlit "ssz_offs")=Some(ValWord(n2w 0)).
Proof. intro E;refine(Yc1Y _ guestAst s t None _ E _ _);[intros w Bad;discriminate Bad|vm_compute;reflexivity]. Qed.
End QaHI.
Module QaHJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe QaY Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs QmQ Qmo QG QbH Qlc Qaq Qce.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qce Qaq QbH Qav Qad Qe3.
Import alignment.
Import QmQ Qak Qqp QaHH Qfd Qd7.
Definition Yc1a:prog 64:=discard "ssz_init" [].
Definition Yc1b:=match YGs with Seq _ tail=>tail|_=>panLang.Skip end.
Definition decode_mark:=invokes_name(strlit "decode_host_input").
Definition Yc1c f:=existsb(fun k=>bool_decide(f=k))(map strlit["mem_init";"sha256_init";"keccak_init";"alloc";"trap_with"]).
Definition Yc1d f:=bool_decide(f=strlit "ssz_init")||Yc1c f.
Definition Yc1e(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "ssz_init")).
Example workspace_path_checks:forallb(YaD decode_mark Yc1d)(functions guestAst)=true/\ forallb(entry_ok(strlit "ssz_offs")Yc1c)(functions guestAst)=true/\ forallb(entry_ok(strlit "ssz_offs")Yc1e)(functions guestAst)=true/\ keeps_key(strlit "ssz_offs")Yc1e Yc1b=true/\ forallb(YaD decode_mark Qdc.writer_family)(functions guestAst)=true/\ excludes_site Ynb Yno Yc1b=true/\ check_marks[]Yc1b=true/\Yg8 Yc1b=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yc1f {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site decode_mark Yc1d a=true ->decode_mark p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C X Mark Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;[pose proof(YaR _ _(proj1 workspace_path_checks)_ _ _ _ C X Tail);congruence|eauto].
Qed.
Theorem Yc1g {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->decode_mark p=true ->reached QG.entry_call s p u ->Yc1S u.
Proof.
intros M Base Initial Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Yc1f YgO _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem)C)as Ca.
destruct(Yc1f YnI _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha)Ca)as Cb.
destruct(Yc1f Yn3 _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)as Cc.
destruct(Yc1f Yc1a Yc1b c u p Cc eq_refl Mark T3)as(d&SSZ&T4).
destruct workspace_path_checks as(_&Pre&Post&PostSafe&Ex&NoInit&Marks&Pure).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord(n2w 0))).
{ pose proof(Yao _ _ Pre(Yn3,b)Cb eq_refl _ _ Sponge)as Z3.
pose proof(Yao _ _ Pre(YnI,a)Ca eq_refl _ _ Sha)as Z2.
pose proof(Yao _ _ Pre(YgO,entry)C eq_refl _ _ Mem)as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(Ybxj entry a b c M Base Mem Sha Sponge)as(hp&Hp&Lo&Hi).
assert(Old:Yc1S c)by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n Yy);change(2701132496<=w2n hp)in Lo;lia]]).
destruct(YbP _ _ _ _ _ SSZ Logic.I)as(vs2&pc&ls2&sh2&rv&z&Args2&Look&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_init")=Some([],(Yh guestFn_ssz_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cc Fn Look)as ->.
assert(Mc:mapped c)by(exact(YI _ _ _ _ Sponge(YI _ _ _ _ Sha(YI _ _ _ _ Mem M)))).
destruct(Yc1X(set_locals ls2(dec_clock c))z rv Mc Old Run)as(scratch&Sc&Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc)as Cz.
set(d:=set_locals(locals c)z)in T4.
exists scratch;split;[rewrite(proj2(Yaf _ _ Post Yc1b d p u Cz PostSafe T4));exact Sc|].
refine(Yom Yc1b d(w2n scratch+32)Cz _ decode_mark Ex Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)Yc1b d q y Cz NoInit Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
End QaHJ.
Module QaHK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QiB QaM QaX Qa2 Qax Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QfC QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QkL QaHJ QaF9 QaF8 Qfd Qbs.
Definition Yc1h:=forallb(YaD decode_mark Yno)(functions guestAst)=true.
Lemma Yc1i:Yc1h.
Proof. vm_compute;reflexivity. Qed.
Lemma decoder_excluded {F} p(s u:state 64 F):code s=Yi ->excludes_site decode_mark Yno p=true ->reached p s Yf4 u ->False.
Proof. intros C X R;pose proof(YaR _ _ Yc1i _ _ _ _ C X R)as Bad;discriminate Bad. Qed.
Definition Yc1j(p:prog 64):=forall F(s u:state 64 F),mapped s ->reached p s Yf4 u ->panSem.ffi u=panSem.ffi s.
Lemma Yc1k p q:excludes_site decode_mark Yno p=true ->host_check Ybrx p=true ->Yc1j q ->Yc1j(Seq p q).
Proof.
intros X Safe Tail F s u M R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(b&t&Edge&More)];[discriminate Bad|].
inversion Edge;subst;[exfalso;eapply decoder_excluded;[exact(proj1 M)|exact X|exact More]|].
match goal with Run:evaluate(p,s)=(None,?a) |- _=>exact(eq_trans(Tail F a u(YI _ _ _ _ Run M)More)(Ybru _ _(Ybry(panSem.ffi s))p Safe s a None M eq_refl Run Logic.I))end.
Qed.
Lemma Yc1l k sh e q:Yc1j q ->Yc1j(Dec k sh e q).
Proof.
intros Tail F s u M R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(b&t&Edge&More)];[discriminate Bad|].
inversion Edge;subst;lazymatch type of More with reached _ ?st _ _=>exact(Tail F st u M More)end.
Qed.
Lemma Yc1m k sh args q:Yc1j q ->Yc1j(DecCall k sh(strlit "alloc")args q).
Proof.
intros Tail F s u M R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(b&t&Edge&More)];[discriminate Bad|].
inversion Edge;subst.
- match goal with En:QJ.entry_call s _ _ _ _ _|- _=>exfalso;lazymatch type of More with reached ?body ?en _ _=>exact(decoder_excluded body en u(proj1 M) (YeI _ _ Yc1i _ _ _ _ _ _(proj1 M)En eq_refl)More)end end.
- lazymatch goal with En:QJ.entry_call s _ _ ?pc _ _|- _=>destruct En as(vs&Args&Look&_);rewrite(proj1 M)in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Yey Look)as Eq;subst pc end.
lazymatch goal with Run:evaluate(Yh guestFn_alloc,?st)=(Some(panSem.Return ?v),?z) |- _=>lazymatch type of More with reached _ ?bound _ _=>exact(eq_trans(Tail F bound u(YI _ _ _ _ Run M)More)(YaMq st z v(proj1 M)Run))end end.
Qed.
Lemma Yc1n:Yc1j Yf4.
Proof.
intros F s u M R;destruct(Ya3 _ _ _ _ R)as[(_& <-)|(p&t&Edge&More)];[reflexivity|].
inversion Edge;subst.
- match goal with En:QJ.entry_call s _ _ _ _ _|- _=>exfalso;lazymatch type of More with reached ?body ?en _ _=>exact(decoder_excluded body en u(proj1 M) (YeI _ _ Yc1i _ _ _ _ _ _(proj1 M)En eq_refl)More)end end.
- exfalso;eapply decoder_excluded;[|exact(eq_refl:excludes_site decode_mark Yno Ya1b=true)|exact More].
exact(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root Yf4 s)Edge)).
Qed.
Lemma Yc1o:Yc1j(Seq Yf4 Ynw).
Proof.
intros F s u M R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(p&t&Edge&More)];[discriminate Bad|];inversion Edge;subst.
- exact(Yc1n F _ u M More).
- exfalso;eapply decoder_excluded;[|exact(eq_refl:excludes_site decode_mark Yno Ynw=true)|exact More].
exact(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root(Seq Yf4 Ynw)s)Edge)).
Qed.
Theorem Yc1p:Yc1j(Yh guestFn_main).
Proof. repeat first[exact Yc1o|apply Yc1k;[reflexivity|vm_compute;reflexivity|]|apply Yc1m|apply Yc1l]. Qed.
End QaHK.
Module QaHL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs Qmo QG QcW Qlc QaI Qci QhB Qf7.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaI Qav QQm.
Import alignment.
Import QaHJ.
Example decoder_init_exclusion:forallb(YaD decode_mark Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_writer_exclusion:forallb(YaD decode_mark Qlc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc1q {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->decode_mark p=true ->reached QG.entry_call s p u ->YgZ u.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgO Ypq)x p u)in Tail end.
destruct(Ya3 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaR decode_mark Ykd decoder_init_exclusion YgO(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgO,?st)=(None,?a) |- _=>pose proof(Yzy st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgZ a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YXK Ypq a 0)by(apply(Yb2p Ypq a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLe Ypq a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybdm Ypq a 0 C B Rel decode_mark decoder_writer_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QaHL.
Module QgN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QJ5.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qbs QJ5.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(YaD transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->exists d c,reached root start Yf4 d/\evaluate(Yf4,d)=(None,c) /\reached Ynw c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaR _ _ array_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaR _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Yf4 Ynw).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaR _ _ array_excluded_callers Yf4 _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End QgN.
Module QaHM.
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
Import QN QT QU QaM Qbg QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGm Qaj QaGk QaM QgI Qa1.
Lemma Yc1r {F} k sh e q root(start s t:state 64 F)ret:reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->exists v u,eval s e=Some v/\reached root start q(set_var k v s) /\evaluate(q,set_var k v s)=(Some(panSem.Return ret),u) /\Yx t=Yx u.
Proof.
intros R Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Ev&Body& ->).
destruct(YDA _ _ _ _ _ _ _ _ _ R Run)as(v2&u2&Ev2&Sh&At&Body2).
rewrite Ev in Ev2;injection Ev2 as<-;exists v,u;auto.
Qed.
Lemma Yc1s {F}(start s t:state 64 F)si np len ret:reached QG.entry_call start YZl s ->Ya s(strlit "si")si ->Ya s(strlit "np")np ->Ya s(strlit "nlen")len ->evaluate(YZl,s)=(Some(panSem.Return ret),t) ->exists u last lo vh rq,reached QG.entry_call start Ybzg u/\evaluate(Ybzg,u)=(Some(panSem.Return ret),last) /\ Yx t=Yx last/\globals u=globals s/\Ya u(strlit "si")si/\Ya u(strlit "np")np/\Ya u(strlit "nlen")len/\ Ya u(strlit "o_pl")lo/\Ya u(strlit "o_vh")vh/\Ya u(strlit "o_rq")rq.
Proof.
intros Site Si Np Len E;destruct(Yc1r _ _ _ _ _ _ _ _ _ Site E)as(v0&t0&V0&R0&E0&D0);destruct(Yyk _ _ _ _ V0)as(lo& ->).
destruct(Yc1r _ _ _ _ _ _ _ _ _ R0 E0)as(v1&t1&V1&R1&E1&D1);destruct(Yyk _ _ _ _ V1)as(vh& ->).
destruct(Yc1r _ _ _ _ _ _ _ _ _ R1 E1)as(v2&t2&V2&R2&E2&D2);destruct(Yyk _ _ _ _ V2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?u)=_=>exists u,t2,lo,vh,rq end.
split;[exact R2|];split;[exact E2|];split;[exact(eq_trans D0(eq_trans D1 D2))|];split;[reflexivity|].
repeat split;repeat first[apply YaS|apply Yat;[discriminate|]|assumption].
Qed.
End QaHM.
Module QaHN.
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
Import QN QT QU Qaa QaM Qda Qbg QJ QQ QbC QaX Q13 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI Qac QaB QaO Qae QaGp Qaa QbC Q13.
Definition Yc1t:=Yh guestFn_decode_stateless_input.
Theorem Yc1u {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:mapped start ->reached QG.entry_call start Yc1t s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n p+w2n n<=w2n limit ->evaluate(Yc1t,s)=(Some(panSem.Return ret),t) ->exists u,reached QG.entry_call start Ybzr u/\evaluate(Ybzr,u)=(Some(panSem.Return ret),t) /\globals u=globals s/\ Ya u(strlit "p")(p+n2w 2)%w/\Ya u(strlit "len")(n-n2w 2)%w/\w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit.
Proof.
intros M R0 Sc Hp P Len Room E0;pose proof(proj1(path_mapped _ _ _ _ M R0))as C.
destruct(YaG(Ybzv 0) (YLb 1)s t ret eq_refl E0)as(s1&H0&E1).
assert(R1:reached QG.entry_call start(YLb 1)s1)by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(YaG(Ybzv 1) (YLb 2)s1 t ret eq_refl E1)as(s2&H1&E2).
assert(R2:reached QG.entry_call start(YLb 2)s2)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(YaG(Ybzv 2) (YLb 3)s2 t ret eq_refl E2)as(s3&H2&E3).
assert(R3:reached QG.entry_call start(YLb 3)s3)by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(YaG(Ybzv 3) (YLb 4)s3 t ret eq_refl E3)as(s4&H3&E4).
assert(R4:reached QG.entry_call start(YLb 4)s4)by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(YaG(Ybzv 4) (YLb 5)s4 t ret eq_refl E4)as(s5&H4&E5).
assert(R5:reached QG.entry_call start(YLb 5)s5)by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(YaG(Ybzv 5) (YLb 6)s5 t ret eq_refl E5)as(s6&H5&E6).
assert(R6:reached QG.entry_call start(YLb 6)s6)by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(YaG(Ybzv 6) (YLb 7)s6 t ret eq_refl E6)as(s7&H6&E7).
assert(R7:reached QG.entry_call start(YLb 7)s7)by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(YPV _ _ _ _ C H0)as(G& ->);destruct(YPV _ _ _ _ C H1)as(_& ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))in G;cbn[eval loc]in G;rewrite Len in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64))with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(Yc5 _ _ _ _ H2)as(v&V& ->);pose proof(Ybj s(strlit "p")p(n2w 2)P)as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v)in V;rewrite Val in V;injection V as<-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s)in*.
assert(La:Ya a(strlit "len")n)by(apply Yat;[discriminate|exact Len]).
destruct(Yc5 _ _ _ _ H3)as(v&V& ->);cbn[eval extra.OPT_MMAP]in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v)in V;injection V as<-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a)in*.
destruct(YPV b _ _ _ C H4)as(_& ->).
destruct(Ybr _ _ _ _ H5)as(L6&G6);destruct(Ybr _ _ _ _ H6)as(L7&G7).
assert(Lb:Ya s7(strlit "len")(n-n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply YaS).
assert(Pb:Ya s7(strlit "p")(p+n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply Yat;[discriminate|apply YaS]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit)by(rewrite Yq by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64))with 2;lia).
exists s7;split;[exact R7|];split;[exact E7|];split;[rewrite G7,G6;reflexivity|];auto.
Qed.
End QaHN.
Module QaHO.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaGq QfC Qa01 QaHA QaH6 QaHB QLW QaHC QaHN Qgt.
Definition Yc1v input(start final:state 64 HostMemory)base scratch:=let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in exists entry last ret,reached QG.entry_call start Yc1t entry/\ evaluate(Yc1t,entry)=(Some(panSem.Return ret),last) /\memory final=memory last/\ Ya entry(strlit "p")base/\Ya entry(strlit "len")(n2w(LENGTH input)) /\ FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) /\Yn entry si/\ YaBx entry base input 0(Yy6 input) /\ w2n scratch+32<=w2n base/\w2n base+Yy6 input+8<=w2n si/\w2n si<=w2n Yy/\Yy6 input<=134217712.
Theorem Yc1w input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start YRI s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->be s=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YRI,s)=(Some(panSem.Return ret),t) ->Yc1v input start t base scratch.
Proof.
intros M R Hp Sc Low Fit BE Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(proj2(YaMt input base en z val C Hp Al BE Oracle Host Dom Call))as Bytes;destruct(Ybzx input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>exists entry,end_,ret end.
split;[exact EndR|];split;[exact Run|];split;[exact Mem|];split;[reflexivity|];split;[reflexivity|].
split;[exact(eq_trans Snew Sc)|];split;[exact Hnew|];split;[exact Bytes|];repeat split;assumption.
Qed.
End QaHO.
Module QaHP.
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
Import QN QT QU Qaa QaM Qda Qbg Qam QJ QQ Qbf QbC QaX Q13 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI Qac QaB QaO QaGp QaGi Qaa QaGa QbC Q13 QaHN Qgt Qgr Qam QtK QaK.
Import GasLimit.
Theorem Yc1x {F} input(start s t:state 64 F)scratch p n(limit:word 64)ret:mapped start ->reached QG.entry_call start Yc1t s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+8<dimword 64 ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n p+w2n n<=w2n limit ->YaBx s p input 0(w2n n) ->evaluate(Yc1t,s)=(Some(panSem.Return ret),t) ->Y6s input=18/\ exists u,reached QG.entry_call start Ybzr u/\ evaluate(Ybzr,u)=(Some(panSem.Return ret),t) /\ globals u=globals s/\Ya u(strlit "p")(p+n2w 2)%w/\Ya u(strlit "len")(n-n2w 2)%w/\ w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit/\ (forall a,a<>scratch ->a<>(scratch+n2w 8)%w ->memory u a=memory s a).
Proof.
intros M R0 Sc Scratch P Len Room Bytes E0;pose proof(proj1(path_mapped _ _ _ _ M R0))as C.
destruct(YaG(Ybzv 0) (YLb 1)s t ret eq_refl E0)as(s1&H0&E1).
assert(R1:reached QG.entry_call start(YLb 1)s1)by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(YaG(Ybzv 1) (YLb 2)s1 t ret eq_refl E1)as(s2&H1&E2).
assert(R2:reached QG.entry_call start(YLb 2)s2)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(YaG(Ybzv 2) (YLb 3)s2 t ret eq_refl E2)as(s3&H2&E3).
assert(R3:reached QG.entry_call start(YLb 3)s3)by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(YaG(Ybzv 3) (YLb 4)s3 t ret eq_refl E3)as(s4&H3&E4).
assert(R4:reached QG.entry_call start(YLb 4)s4)by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(YaG(Ybzv 4) (YLb 5)s4 t ret eq_refl E4)as(s5&H4&E5).
assert(R5:reached QG.entry_call start(YLb 5)s5)by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(YaG(Ybzv 5) (YLb 6)s5 t ret eq_refl E5)as(s6&H5&E6).
assert(R6:reached QG.entry_call start(YLb 6)s6)by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(YaG(Ybzv 6) (YLb 7)s6 t ret eq_refl E6)as(s7&H6&E7).
assert(R7:reached QG.entry_call start(YLb 7)s7)by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(YPV _ _ _ _ C H0)as(G& ->);destruct(YPV _ _ _ _ C H1)as(_& ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))in G;cbn[eval loc]in G;rewrite Len in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64))with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(Yc5 _ _ _ _ H2)as(v&V& ->);pose proof(Ybj s(strlit "p")p(n2w 2)P)as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v)in V;rewrite Val in V;injection V as<-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s)in*.
assert(La:Ya a(strlit "len")n)by(apply Yat;[discriminate|exact Len]).
destruct(Yc5 _ _ _ _ H3)as(v&V& ->);cbn[eval extra.OPT_MMAP]in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v)in V;injection V as<-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a)in*.
destruct(YPV b _ _ _ C H4)as(Size& ->).
destruct(Ybr _ _ _ _ H5)as(L6&G6);destruct(Ybr _ _ _ _ H6)as(L7&G7).
assert(Lb:Ya s7(strlit "len")(n-n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply YaS).
assert(Pb:Ya s7(strlit "p")(p+n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply Yat;[discriminate|apply YaS]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit)by(rewrite Yq by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64))with 2;lia).
assert(Nb:Ya b(strlit "len")(n-n2w 2)%w)by apply YaS.
destruct(YQu _ _ _ Size)as(short&fixed&Ns&Fixed&Enough).
change(Ya b(strlit "len")short)in Ns;unfold Ya in Nb,Ns;rewrite Nb in Ns;injection Ns as<-;injection Fixed as<-.
change(w2n(n2w 16:word 64))with 16 in Enough;rewrite word_sub_w2n in Enough by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64))with 2 in Enough.
assert(Bp:Ya b(strlit "p")(p+n2w 2)%w)by(unfold b,a;apply Yat;[discriminate|apply YaS]).
assert(Read:eval b(YaBw(strlit "p"))=Some(ValWord(n2w(le32 input 2))))by(apply(YaBy b _ _ input 2 Bp);exact(YaBz s p input 0(w2n n)2 4 Bytes ltac:(lia))).
destruct(YbT _ _ _ _ _ _(Sc:eval b(Var Global(strlit "ssz_offs"))=Some(ValWord scratch))Read H5)as(_&First&Miss).
assert(A8:eval s6(YbzE 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval s6(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn[eval extra.OPT_MMAP];rewrite G6,(Sc:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));(change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity). }
destruct(Yvb _ _ _ _ H6)as(v&V);destruct(Yyk _ _ _ _ V)as(w& ->).
destruct(YbT _ _ _ _ _ _ A8 V H6)as(_&_&Other).
destruct(YaG Ybzs Ybzt s7 t ret eq_refl E7)as(u&Check&_).
assert(Args:extra.OPT_MMAP(eval s7)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord(n-n2w 2)%w])by(cbn[extra.OPT_MMAP eval loc];rewrite G7,G6,(Sc:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch)),Lb;reflexivity).
pose proof(proj1(path_mapped _ _ _ _ M R7))as C7.
destruct(Ybzc s7 u _ scratch(n2w 16) (n-n2w 2)%w 2(p+n2w 2)%w limit C7 Args ltac:(lia)Check Bound)as(_&F0&_).
pose proof(YdJ _(Yb3 5)Ybzs eq_refl s7 u _ C7 Check)as Data.
assert(Ne:scratch<>(scratch+n2w 8)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by exact Scratch;lia).
rewrite(f_equal fst Data:memory u=memory s7),Other,First in F0 by exact Ne.
injection F0 as Eq;rewrite N.mod_small in Eq by(pose proof(YaBq input 2);change(le32 input 2<18446744073709551616);lia).
split;[unfold Y6s;change(16 mod dimword 64)with 16 in Eq;lia|].
exists s7;split;[exact R7|];split;[exact E7|];split;[rewrite G7,G6;reflexivity|];split;[exact Pb|];split;[exact Lb|];split;[exact Bound|].
intros addr Off0 Off8;rewrite Other,Miss by assumption;reflexivity.
Qed.
Theorem Yc1y {F} input(start s t:state 64 F)scratch p n(limit:word 64)ret:mapped start ->reached QG.entry_call start Yc1t s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+8<dimword 64 ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n p+w2n n<=w2n limit ->YaBx s p input 0(w2n n) ->evaluate(Yc1t,s)=(Some(panSem.Return ret),t) ->Y6s input=18.
Proof. intros M At Sc Space P Len Room Bytes Run;exact(proj1(Yc1x input start s t scratch p n limit ret M At Sc Space P Len Room Bytes Run)). Qed.
End QaHP.
Module QUd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qsg Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QfC QaHA QaH6 QaHB QLW QaHC QaHE Qa38 QaHF QaF7 QjN QkL Qsg QaHG QaHK QaHL QaHJ QaHH QaHI Qah Qaw QtQ Qog Qty Qbs QaHO QaHP Qgt.
Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intros R;induction R;[reflexivity|];rewrite<-IHR;destruct H;try reflexivity;match goal with E:evaluate(_,?st)=(_,?z) |- _=>destruct(evaluate_invariants _ _ _ _ E)as(_&_&Endian&_);exact Endian end.
Qed.
Lemma Yc1z {F} ds(s t:state 64 F):evaluate_decls s ds=Some t ->be t=be s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as<-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
Theorem Yc20 input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->Yc1v input start t base scratch.
Proof.
intros M R Hp Sc Gap Fit BE Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaG Y8r YRI s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start YRI a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc1P(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
exact(Yc1w input start a t base scratch ret M Ra ltac:(unfold Yn;rewrite(Yc1O s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(Yc1O s a _(proj1 Ms)Pre);exact Sc)Gap Fit(eq_trans(reached_byte_order _ _ _ _ Ra)BE)Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem Yc21 input(start s t:state 64 HostMemory)base scratch:mapped start ->reached QG.entry_call start Yf4 s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Yf4,s)=(None,t) ->Yc1v input start t base scratch.
Proof.
intros M Site Hp Sc Gap Fit BE Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Yf4 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Ybrl L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(Yc20 input start en u base scratch rv M At Hp Sc Gap Fit BE Al O H Dom Run)as Bytes end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exact Bytes.
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y7w Ya1b);[reflexivity|exact E].
Qed.
Theorem Yc22 input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yf4 s ->evaluate(Yf4,s)=(None,t) ->exists base scratch,Yn s base/\ Yc1v input(set_clock k s0)t base scratch.
Proof.
intros D At Run;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
destruct(Yc1g start s Yf4 M Base(Yc1Z _ _ D)eq_refl At)as(scratch&Sc&base&Hp&Low&Fit).
destruct(Yc1q start s Yf4 M Base eq_refl At)as(hp&Ptr&_&_&Align).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc1p HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(Ybs6 _ _ _ D))).
exists base,scratch;split;[exact Hp|].
exact(Yc21 input start s t base scratch M At Hp Sc Low Fit(Yc1z _ _ _ D)Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity) (eq_trans(Yajf _ _ _ _ At)(YamC guestAst _ s0 D))Run).
Qed.
Theorem Yc23 input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yf4 s ->evaluate(Yf4,s)=(None,t) ->Y6s input=18.
Proof.
intros D At Run;destruct(Yc22 input ctxt s0 k s t D At Run)as(base&scratch&_&en&last&ret&Visit&Ev&Mem&P&Len&Sc&Hp&Bytes&Low&Room&Cap&Size).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
exact(Yc1y input _ en last scratch base(n2w(LENGTH input))si ret M Visit Sc ltac:(change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia)P Len ltac:(unfold Yy6 in Room;lia)Bytes Ev).
Qed.
Corollary Yc24 input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yf4 s ->evaluate(Yf4,s)=(None,t) ->Yy6 input<=134217712.
Proof.
intros D At Run;destruct(Yc22 input ctxt s0 k s t D At Run)as(base&scratch&_&en&last&ret&Visit&Ev&Mem&P&Len&Sc&Hp&Bytes&Low&Room&Cap&Size);exact Size.
Qed.
End QUd.
Module QaHQ.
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
Import QN QT QU QaM Qda Qbg QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgN QJ5 Qav QxR Qbs QbN.
Definition attempt_body:=Yh guestFn_run_attempt.
Definition forwards_attempt_input(q:prog 64):=forall F(s u:state 64 F)p si,code s=Yi ->Ya s(strlit "si")si ->reached q s p u ->transaction_array_mark p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Lemma forwards_attempt_here:forwards_attempt_input attempt_body.
Proof. intros F s u p si C Si Path _;exists s;repeat split;assumption. Qed.
Lemma forwards_decl k sh e q:k<>strlit "si" ->forwards_attempt_input q ->forwards_attempt_input(Dec k sh e q).
Proof.
intros Ne Next F s u p si C Si Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C ltac:(apply Yat;assumption)Tail Mark)end.
Qed.
Lemma forwards_left q rest:excludes_site transaction_array_mark outside_array_callers rest=true ->forwards_attempt_input q ->forwards_attempt_input(Seq q rest).
Proof.
intros Ex Next F s u p si C Si Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply YfE;eassumption).
inversion Edge;subst;[eapply Next;eassumption|].
pose proof(YaR _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence.
Qed.
Lemma forwards_entry {F} f child sh(s u:state 64 F)si pc ls rt p:FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->code s=Yi ->Ya s(strlit "si")si ->QJ.entry_call s f[loc "si"]pc ls rt ->reached pc(set_locals ls(dec_clock s))p u ->transaction_array_mark p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Proof.
intros Fn Next C Si(vs&Args&Look&_)Tail Mark;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body L S;subst pc ls rt|discriminate].
lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C eq_refl Tail Mark)end.
Qed.
Lemma forwards_handler dst tag key handler f child sh:FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->excludes_site transaction_array_mark outside_array_callers handler=true ->forwards_attempt_input(panLang.Call(Some(dst,Some(tag,(key,handler))))f[loc "si"]).
Proof.
intros Fn Next Ex F s u p si C Si Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply YfE;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaR _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma forwards_binding key sh f child rt q:FLOOKUP Yi f=Some([(strlit "si",One)],(child,rt)) ->forwards_attempt_input child ->transaction_array_mark(DecCall key sh f[loc "si"]q)=false ->excludes_site transaction_array_mark outside_array_callers q=true ->forwards_attempt_input(DecCall key sh f[loc "si"]q).
Proof.
intros Fn Next NotHere Ex F s u p si C Si Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[congruence|].
assert(Cz:code z=Yi)by(eapply YfE;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaR _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
End QaHQ.
Module QaHR.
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
Import QN QT QU QaM Qbg QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ5 QxR Qbs QaHQ QZ Qdd QTP.
Definition attempt_validation:=match attempt_body with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Lemma attempt_validation_prefix:attempt_body=Dec(strlit "pl")One(YjY(strlit "si")0)(Seq panLang.Skip attempt_validation).
Proof. reflexivity. Qed.
Lemma attempt_reads_payload {F}(s u:state 64 F)p si pl:reached attempt_body s p u ->transaction_array_mark p=true ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->let v:=set_var(strlit "pl")(ValWord pl)s in reached attempt_validation v p u/\Ya v(strlit "pl")pl/\Ya v(strlit "si")si.
Proof.
intros Path Mark Si M v;rewrite attempt_validation_prefix in Path.
destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with H:eval _ _=Some ?w|-_=>destruct(YgT _ _ _ H)as(ptr& ->);pose proof(YlY _ _ _ _(Ybj _ _ _(n2w 0)Si)H)as X;rewrite(proj1 WORD_ADD_0),M in X;injection X as<- end.
split;[|split;[apply YaS|apply Yat;[discriminate|exact Si]]].
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(a&t&Step&More)];[discriminate Mark|].
inversion Step;subst.
- destruct(Ya3 _ _ _ _ More)as[(<- &_)|(q&z&Impossible&_)];[discriminate Mark|inversion Impossible].
- match goal with H:evaluate(panLang.Skip,_)=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;injection H as<- end;exact More.
Qed.
End QaHR.
Module QaHS.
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
Import QN QT QU QaM Qam QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgN QJ5 Qav QxR Qbs QZ Qdd QTP QaHR QtK.
Definition headers_body:=Yh guestFn_validate_headers.
Definition headers_result_shape:=Comb[One;One].
Definition headers_after:=match attempt_validation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example headers_prefix:attempt_validation=DecCall(strlit "vh")headers_result_shape(strlit "validate_headers") [YjY(strlit "si")72;YjY(strlit "si")80]headers_after.
Proof. reflexivity. Qed.
Lemma returning_header_count {F}(s t:state 64 F)ret:evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->exists n,Ya s(strlit "n")n/\w2n n<=256.
Proof.
intro E;destruct(YPm _ _ _ _ _ _ _ E)as(Test&_).
destruct(YQu _ _ _ Test)as(x&n&X&N&Le).
cbn[eval]in X;injection X as<-;exists n;split;[exact N|exact Le].
Qed.
Lemma headers_source_lookup(arr n:word 64)pc ls rt:lookup_code Yi(strlit "validate_headers")[ValWord arr;ValWord n]=Some(pc,(ls,rt)) ->pc=headers_body/\ls=(FEMPTY|+ (strlit "arr",ValWord arr) |+ (strlit "n",ValWord n)) /\rt=headers_result_shape.
Proof.
unfold lookup_code;assert(H:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,headers_result_shape)))by(vm_compute;reflexivity).
rewrite H;destruct(_&&_)%bool;[intros E;injection E as<- <- <-;repeat split;reflexivity|discriminate].
Qed.
Theorem attempt_passes_headers {F}(s u:state 64 F)p si:code s=Yi ->Ya s(strlit "si")si ->reached attempt_validation s p u ->transaction_array_mark p=true ->exists arr n en mid ret,Yl s si 72=panSem.Word arr/\Yl s si 80=panSem.Word n/\w2n n<=256/\ code en=code s/\memaddrs en=memaddrs s/\memory en=memory s/\globals en=globals s/\Ya en(strlit "arr")arr/\Ya en(strlit "n")n/\ evaluate(headers_body,en)=(Some(panSem.Return ret),mid) /\ reached headers_after(set_var(strlit "vh")ret(set_locals(locals s)mid))p u.
Proof.
intros C Si Path Mark;rewrite headers_prefix in Path.
destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeI _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl)as X end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaR _ _ array_excluded_callers _ en p u C X Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&_)end.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(YjY(strlit "si")72))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(YjY(strlit "si")80))as[b|]eqn:B;[|discriminate Args].
destruct(YgT _ _ _ A)as(arr& ->);destruct(YgT _ _ _ B)as(n& ->);injection Args as<-.
rewrite C in Look;apply headers_source_lookup in Look as(-> & -> &Shape).
match goal with E:evaluate(headers_body,?en)=(Some(panSem.Return ?ret),?mid)|-_=>exists arr,n,en,mid,ret;destruct(returning_header_count _ _ _ E)as(v&V&Le);change(Some(ValWord n)=Some(ValWord v))in V;injection V as<- end.
split;[exact(YlY _ _ _ _(Ybj _ _ _ _ Si)A)|].
split;[exact(YlY _ _ _ _(Ybj _ _ _ _ Si)B)|].
repeat split;assumption||reflexivity.
Qed.
End QaHS.
Module QFp.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qs5 QdV Qaa QT QU QQ.
Open Scope N_scope.
  Fixpoint stores_at_offsets(key:mlstring) (limit:N) (p:prog 64) :bool:=match p with|Seq(Store addr _)tail=>match YAp key addr with|Some off=> (off<=? limit) &&stores_at_offsets key limit tail|None=>false end|panLang.Return _=>true|_=>false end.
Theorem Yc25 {F} key limit p:stores_at_offsets key limit p=true ->forall(s t:state 64 F)base r,mapped s ->Ya s key base ->w2n base+limit<dimword 64 ->evaluate(p,s)=(r,t) ->forall a,w2n a<w2n base ->memory t a=memory s a.
Proof.
induction p;intros Q st t base r M K Room E a Low;try discriminate Q.
- destruct p1;try discriminate Q;cbn[stores_at_offsets]in Q.
destruct(YAp key e)as[off|]eqn:Addr;[|discriminate Q].
apply andb_true_iff in Q as(Le&Tail);apply N.leb_le in Le.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Store e e0,st))as[res u]eqn:Store.
assert(Frame:locals u=locals st/\ memory u a=memory st a).
{ rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store.
rewrite(YaeY _ _ _ _ _ Addr K)in Store.
destruct(eval st e0);[|injection Store as<- <-;auto].
cbn[ValWord]in Store;rewrite(proj2 M)in Store;destruct(mem_stores _ _ _ _)as[m|]eqn:W; [|injection Store as<- <-;auto].
injection Store as<- <-;split;[reflexivity|].
assert(B:w2n base<=w2n(base+n2w off)%w)by(rewrite Yq by lia;lia).
exact(stores_above _ _ _ _ _ B W a Low).
}
destruct Frame as(Loc&Mem);destruct res;[injection E as<- <-;exact Mem|].
rewrite(IHp2 Tail u t base r(YI _ _ _ _ Store M)ltac:(unfold Ya;rewrite Loc;exact K)Room E a Low);exact Mem.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;reflexivity.
Qed.
Definition Yc26 p:=p=Yh guestFn_ec_set_infinity \/p=Yh guestFn_ec_set_affine.
Corollary Yc27 {F} p(s t:state 64 F)pt r:Yc26 p ->mapped s ->Ya s(strlit "pt")pt ->w2n pt+96<=dimword 64 ->evaluate(p,s)=(r,t) ->forall a,w2n a<w2n pt ->memory t a=memory s a.
Proof.
intros Init M P Room;apply(Yc25(strlit "pt")64 p);try assumption;[destruct Init as[->| ->];reflexivity|lia].
Qed.
End QFp.
Module QaHT.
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
Import QN QT QU Qaa QdV QaM QJ QQ Qbf QaZ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxR Qs5 QdV Qaj Qbf QQ.
Definition Yc28 key size p:=forall F(s t:state 64 F)r(base a:word 64),mapped s ->Ya s key base ->w2n base+size<=dimword 64 ->w2n a<w2n base ->evaluate(p,s)=(r,t) ->memory t a=memory s a/\globals t=globals s.
Lemma Yc29 key size p:arithmetic_read_only(arithmetic_reader 8)p=true ->Yc28 key size p.
Proof.
intros Q F s t r base a M H Fit Low E.
pose proof(YdJ _(Yb3 8)p Q s t r(proj1 M)E)as D.
unfold Yx in D;injection D as Mem G;rewrite Mem;auto.
Qed.
Lemma record_store key size addr e off:YAp key addr=Some off ->off<size ->Yc28 key size(panLang.Store addr e).
Proof.
intros A O F s t r base a M K Fit Low E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YaeY _ _ _ _ _ A K)in E.
destruct(eval s e);[|injection E as<- <-;auto];cbn[ValWord]in E;rewrite(proj2 M)in E.
destruct(mem_stores _ _ _ _)eqn:W;[|injection E as<- <-;auto].
injection E as<- <-;split;[|reflexivity];eapply stores_above;[|exact W|exact Low];rewrite Yq by lia;lia.
Qed.
End QaHT.
Module QaHU.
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
Import QN QT QaM QJ Qbf QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxR Qbf QtU.
Ltac header_field_program callee:=first[apply YaEx;apply(YdJ _(Yb3 5));vm_compute;reflexivity|apply YaF3;[first[exact callee|apply YaEy;apply(Yb3 5);vm_compute;reflexivity]|header_field_program callee] |apply YaF0;header_field_program callee|apply YaF1;header_field_program callee|apply YaF2;header_field_program callee|apply YaF4;header_field_program callee].
Lemma Yc2A {F}:@frame_call F(strlit "hdr_uint_field").
Proof.
apply(YaF6 _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_hdr_uint_field) (Comb[One;One]));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_hdr_uint_field body];header_field_program(@Y0d F).
Qed.
Lemma Yc2B {F}:@frame_call F(strlit "hdr_bytes_field").
Proof.
apply(YaF6 _[(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (Yh guestFn_hdr_bytes_field) (One));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_hdr_bytes_field body];header_field_program(@Y0d F).
Qed.
Lemma Yc2C {F}:@frame_call F(strlit "hdr_raw_field").
Proof.
apply(YaF6 _[(strlit "arr",One);(strlit "i",One)] (Yh guestFn_hdr_raw_field) (Comb[One;One]));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_hdr_raw_field body];header_field_program(@Y0d F).
Qed.
Lemma Yc2D {F}:@frame_call F(strlit "hdr_word_field").
Proof.
apply(YaF6 _[(strlit "arr",One);(strlit "i",One)] (Yh guestFn_hdr_word_field) (One));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_hdr_word_field body];header_field_program(@Yc2A F).
Qed.
Lemma Yc2E {F}:@frame_call F(strlit "hdr_u256_field").
Proof.
apply(YaF6 _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_hdr_u256_field) (Comb[One;One;One;One]));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_hdr_u256_field body];header_field_program(@Yc2A F).
Qed.
End QaHU.
Module QaHV.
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
Import QN QT QU QaM Qbg QaN QJ QQ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxR QaN QQ QaHT QtU Qar QaHU Qg2.
Definition Yc2F key size p:=forall F(s t:state 64 F)r(base hp fp sp a:word 64),mapped s ->Ya s key base ->YaH s hp fp sp ->YbD hp fp sp ->w2n base+size<=w2n hp ->w2n a<w2n base ->evaluate(p,s)=(r,t) ->successful r ->YaH t hp fp sp/\memory t a=memory s a.
Lemma Yc2G key size p:Yc28 key size p ->Yc2F key size p.
Proof.
intros Keep F s t r base hp fp sp a M K Ptr O Room Low E Ok.
destruct(Keep F s t r base a M K ltac:(pose proof(w2n_lt hp);lia)Low E)as(Mem&Gl).
split;[unfold YaH;rewrite Gl;exact Ptr|exact Mem].
Qed.
Lemma Yc2H {F} f(vs:list(panSem.v 64))pc ls rt(s t:state 64 F)ret hp fp sp: @frame_call F f ->lookup_code Yi f vs=Some(pc,(ls,rt)) ->mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(pc,s)=(Some(panSem.Return ret),t) ->YaH t hp fp sp/\forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Cal L M P O E;assert(Pre:QtU.framed s s hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Cal vs pc ls rt L s s t hp fp sp ret Pre E)as(_&_&Pt& (_&_&Below) &_).
split;[exact Pt|];intros a Low;apply Below;destruct O as(_&B&B' &_);lia.
Qed.
Lemma Yc2I key size dst f args:(forall F,@frame_call F f) ->Yc2F key size(panLang.Call(Some(Some(Local,dst),None))f args).
Proof.
intros Cal F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;contradiction];rewrite(proj1 M)in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:C;[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(negb _)eqn:Sh;[injection E as<- <-;contradiction|];destruct(is_valid_value _ _ _ _);injection E as<- <-;try contradiction.
lazymatch type of C with evaluate(_,?en)=_=>destruct(Yc2H _ _ _ _ _ en z _ hp fp sp(Cal F)L M P O C)as(Pt&Below)end.
split;[exact Pt|apply Below;lia].
Qed.
Lemma Yc2J key size dst sh f args q:dst<>key ->(forall F,@frame_call F f) ->Yc2F key size q ->Yc2F key size(DecCall dst sh f args q).
Proof.
intros Ne Cal Rest F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;contradiction];rewrite(proj1 M)in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:C;[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(q,_))as[o last]eqn:Body;injection E as<- <-.
lazymatch type of C with evaluate(_,?en)=_=>destruct(Yc2H _ _ _ _ _ en z _ hp fp sp(Cal F)L M P O C)as(Pz&Below);pose proof(YI _ en _ _ C M)as Mz end.
lazymatch type of Body with evaluate(_,?b)=_=>destruct(Rest F b last o base hp fp sp a Mz(Yat _ _ _ _ _ Ne K)Pz O Room Low Body Ok)as(Pl&Mem)end.
split;[exact Pl|exact(eq_trans Mem(Below a ltac:(lia)))].
Qed.
Lemma Yc2K key size x y:QaN.framed key x=true ->Yc2F key size x ->Yc2F key size y ->Yc2F key size(Seq x y).
Proof.
intros Frame X Y F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(x,s))as[o z]eqn:A;destruct o;[injection E as<- <-;exact(X _ _ _ _ _ _ _ _ _ M K P O Room Low A Ok)|].
destruct(X _ _ _ _ _ _ _ _ _ M K P O Room Low A Logic.I)as(Pz&Mem).
assert(Kz:Ya z key base)by(unfold Ya;rewrite(QaN.Ybg _ _ Frame _ _ _ A Logic.I);exact K).
destruct(Y _ _ _ _ _ _ _ _ _(YI _ _ _ _ A M)Kz Pz O Room Low E Ok)as(Pt&End);split;[exact Pt|exact(eq_trans End Mem)].
Qed.
Lemma Yc2L key size g x y:Yc2F key size x ->Yc2F key size y ->Yc2F key size(If g x y).
Proof.
intros X Y F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[eapply X|eapply Y];eassumption.
Qed.
End QaHV.
Module QaHW.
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
Import QN QT QaM QaN QJ Qbf QaZ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxR Qs5 Qbf QaN QaHT Qdh QlY QtU QaHU Qg2 QaHV.
Fixpoint arena_record_check key size(allow:mlstring->bool)(p:prog 64):=match p with|panLang.Store a _=>match YAp key a with Some off=>off<?size|None=>false end|Seq x y=>QaN.framed key x&&arena_record_check key size allow x&&arena_record_check key size allow y|If _ x y=>arena_record_check key size allow x&&arena_record_check key size allow y|DecCall k _ f _ q=>bool_decide(k<>key) &&allow f&&arena_record_check key size allow q|panLang.Call(Some(Some(Local,_),None))f _=>allow f|_=>arithmetic_read_only(arithmetic_reader 8)p end.
Theorem Yc2M key size allow: (forall f,allow f=true ->forall F,@frame_call F f) ->forall p,arena_record_check key size allow p=true ->Yc2F key size p.
Proof.
intros Env p;induction p;cbn[arena_record_check];intro Q;try solve[apply Yc2G,Yc29;exact Q].
- destruct(YAp key e)as[off|]eqn:A;[|discriminate Q];apply Yc2G;apply(record_store _ _ _ _ off A),N.ltb_lt,Q.
- apply andb_true_iff in Q as(Both&R);apply andb_true_iff in Both as(Frame&L);apply Yc2K;auto.
- apply andb_true_iff in Q as(L&R);apply Yc2L;auto.
- destruct o as[[[[kind dst]|][h|]]|];try destruct kind;try solve[apply Yc2G,Yc29;exact Q].
apply Yc2I,Env,Q.
- apply andb_true_iff in Q as(Both&Body);apply andb_true_iff in Both as(Ne&Read);apply bool_decide_spec in Ne;apply Yc2J;auto.
Qed.
Definition Yc2N(f:mlstring):=bool_decide(f=strlit "hdr_uint_field" \/f=strlit "hdr_bytes_field" \/f=strlit "hdr_raw_field" \/f=strlit "hdr_word_field" \/f=strlit "hdr_u256_field").
Lemma Yc2O f:Yc2N f=true ->forall F,@frame_call F f.
Proof.
unfold Yc2N;intro Q;apply bool_decide_spec in Q;destruct Q as[->|[->|[->|[->| ->]]]];intro F;first[apply Yc2A|apply Yc2B|apply Yc2C|apply Yc2D|apply Yc2E].
Qed.
Definition Yc2P:=match find_binding(strlit "h")(Yh guestFn_decode_header)with Some q=>q|_=>panLang.Skip end.
Definition Yc2Q:=YbDY Yc2P.
Example actual_header_fields:Yc2P=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]Yc2Q/\ arena_record_check(strlit "h")248 Yc2N Yc2Q=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yc2R:Yc2F(strlit "h")248 Yc2Q.
Proof. apply(Yc2M _ _ _ Yc2O), (proj2 actual_header_fields). Qed.
End QaHW.
Module QaHX.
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
Import QN QT QaM Qbg QJ QQ Qad Qbf QjB QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxR Qaj Qbf QQ QtU QaA QaHU Qg2 QaHW Qiw Qa1 Qar Qax.
Import Parameters.
Definition Yc2S p:=forall F(s t:state 64 F)hp fp sp ret,mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists hp',w2n hp<=w2n hp' /\YaH t hp' fp sp/\YbD hp' fp sp/\ forall a,w2n a<w2n hp ->memory t a=memory s a.
Lemma Yc2T:Yc2S Yc2P.
Proof.
intros F s t hp fp sp ret M P O E;rewrite(proj1 actual_header_fields)in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&A&L&Call&Body& ->).
injection A as<-;rewrite(proj1 M)in L.
destruct(YAE(n2w 248)pc ls rt(dec_clock s)z hp fp sp val(proj1 M)P O L Call)as(-> &Room&Ptr&Ord&Mem).
set(hp':=Yac hp(n2w 248))in*;change(w2n hp+248<=w2n hp')in Room.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YI _ en _ _ Call M)as Mz end.
lazymatch type of Body with evaluate(_,?b)=_=>pose proof(fun a Low=>Yc2R F b last _ hp hp' fp sp a Mz(YaS _ _ _)Ptr Ord Room Low Body Logic.I)as Keep end.
assert(Pos:0<w2n hp)by(destruct O as(H&_);change(2701131776<=w2n hp)in H;lia).
exists hp';split;[lia|];split;[exact(proj1(Keep(n2w 0)ltac:(change(0<w2n hp);lia)))|];split;[exact Ord|].
intros a Low;exact(eq_trans(proj2(Keep a Low))(f_equal(fun m=>m a)Mem)).
Qed.
Lemma Yc2U k sh e q:Yc2S q ->Yc2S(Dec k sh e q).
Proof.
intros Q F s t hp fp sp r M P O E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u&_&Body& ->).
exact(Q F(set_var k v s)u hp fp sp r M P O Body).
Qed.
Lemma Yc2V g q:ordinary_or_raise g=true ->arithmetic_read_only(arithmetic_reader 5)g=true ->Yc2S q ->Yc2S(Seq g q).
Proof.
intros Fall Read Q F s t hp fp sp r M P O E;destruct(YdO _ _ _ _ _(fun a b v R=>Ys8 g Fall a b _ R)E)as(u&Guard&Body).
pose proof(YdJ _(Yb3 5)_ Read _ _ _(proj1 M)Guard)as Eq.
unfold Yx in Eq;injection Eq as Mu Gu.
assert(Pu:YaH u hp fp sp)by(unfold YaH;rewrite Gu;exact P).
destruct(Q F u t hp fp sp r(YI _ _ _ _ Guard M)Pu O Body)as(h&L&Pt&Ot&Frame).
exists h;split;[exact L|];split;[exact Pt|];split;[exact Ot|];intros a B;rewrite Frame,Mu by assumption;reflexivity.
Qed.
End QaHX.
Module QaHY.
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
Import QN QT QaM QJ QQ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxR QQ QtU QaHU Qg2 QaHV Q5z Qa1B Qax.
Import Parameters.
Import QaHX Qak.
Definition Yc2W f:=forall(vs:list(panSem.v 64))pc ls rt,lookup_code Yi f vs=Some(pc,(ls,rt)) ->Yc2S pc.
Lemma Yc2X f:(forall F,@frame_call F f) ->Yc2W f.
Proof.
intros Fr vs pc ls rt L F s t hp fp sp ret M P O E.
destruct(Yc2H _ _ _ _ _ s t ret hp fp sp(Fr F)L M P O E)as(Pt&Mem).
exists hp;split;[lia|auto].
Qed.
Lemma Yc2Y:Yc2W(strlit "rlp_list_to_slices").
Proof.
intros vs pc ls rt L F s t hp fp sp ret M P O E.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
rewrite<-(proj1 M)in L;pose proof(Yal s _ _ _ _ _ pc ls rt(proj1 M)Fn L)as BP;rewrite BP in E.
destruct(YbBo _ _ _ _ _ _ M P O E)as(n&_&_&Room&Pt&Ot& (_&_&Low) &_).
eexists;split;[|split;[exact Pt|auto]];eapply N.le_trans;[|exact Room];lia.
Qed.
Lemma Yc2Z k sh f args q:Yc2W f ->Yc2S q ->Yc2S(DecCall k sh f args q).
Proof.
intros Fn Q F s t hp fp sp ret M P O E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&A&L&Run&Body& ->).
rewrite(proj1 M)in L.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Fn vs pc ls rt L F en mid hp fp sp val M P O Run)as(h&Room&Ph&Oh&Below);pose proof(YI _ en _ _ Run M)as Mm end.
lazymatch type of Body with evaluate(_,?b)=_=>destruct(Q F b last h fp sp ret Mm Ph Oh Body)as(fin&Space&Pt&Ot&Saved)end.
exists fin;split;[lia|];split;[exact Pt|];split;[exact Ot|].
intros a Low;exact(eq_trans(Saved a ltac:(lia))(Below a Low)).
Qed.
Theorem Yc2a:Yc2S(Yh guestFn_decode_header).
Proof.
apply Yc2Z;[apply Yc2X;intro;apply YaHR|].
apply Yc2V;[reflexivity|vm_compute;reflexivity|].
apply Yc2Z;[exact Yc2Y|].
do 3 apply Yc2U.
apply Yc2V;[reflexivity|vm_compute;reflexivity|exact Yc2T].
Qed.
End QaHY.
Module QaHZ.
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
Import QN QT QU QaM Qda Qbg Qam QJ Qad QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxR QaHS Qax Qae Qaj.
Definition Yc2b(stride:N):exp 64:=Op Add[Panop Mul[loc "n";panLang.Const(n2w stride)];panLang.Const(n2w stride)].
Lemma Yc2c {F}(s:state 64 F)n stride:Ya s(strlit "n")(n2w n) ->eval s(Yc2b stride)=Some(ValWord(n2w(n*stride+stride))).
Proof.
intro N;cbn[Yc2b loc eval extra.OPT_MMAP];rewrite N.
change(Some(ValWord(((n2w n*n2w stride)+(n2w stride+n2w 0))%w:word 64))=Some(ValWord(n2w(n*stride+stride)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma Yc2d {F}(s t:state 64 F)key q n stride hp ret:code s=Yi ->Ya s(strlit "n")(n2w n) ->Yn s hp ->w2n hp<=w2n Yy ->n*stride+stride<dimword 64 ->evaluate(DecCall key One(strlit "alloc")[Yc2b stride]q,s)=(Some(panSem.Return ret),t) ->let next:=Yac hp(n2w(n*stride+stride))in exists(b last:state 64 F),evaluate(q,b)=(Some(panSem.Return ret),last) /\ code b=Yi/\memaddrs b=memaddrs s/\memory b=memory s/\globals b=globals s|+ (strlit "heap_ptr",ValWord next) /\ Ya b key hp/\(forall k w,k<>key ->Ya s k w ->Ya b k w) /\ w2n hp+(n*stride+stride)<=w2n next/\w2n next<=w2n Yy/\Yx t=Yx last.
Proof.
intros C N H Fit Size E next.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&Args&L&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Yc2c _ _ _ N)in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yd8 en mid _ val C eq_refl Call)as(h&Ptr&Room&Cap& -> &Mem&Gl)end.
change(Yn s h)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Size.
lazymatch type of Body with evaluate(_,?b)=_=>exists b,last end.
split;[exact Body|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Call))|];split;[exact Mem|];split;[exact Gl|];split;[apply YaS|].
split;[intros k w Ne Hw;apply Yat;[congruence|exact Hw]|].
auto.
Qed.
Definition Yc2e:=match headers_body with Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Theorem Yc2f {F}(s t:state 64 F) (n hp:word 64)ret:code s=Yi ->Ya s(strlit "n")n ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->let count:=w2n n in let hashes:=Yac hp(n2w(count*8+8))in let end_:=Yac hashes(n2w(count*32+32))in exists(b last:state 64 F),evaluate(Yc2e,b)=(Some(panSem.Return ret),last) /\memory b=memory s/\ Ya b(strlit "hs")hp/\Ya b(strlit "hashes")hashes/\Ya b(strlit "n")n/\ Yn b end_/\count<=256/\w2n hp+count*8+8<=w2n hashes/\w2n hashes+count*32+32<=w2n end_/\ w2n end_<=w2n Yy/\code b=Yi/\memaddrs b=memaddrs s/\ globals b=(globals s|+ (strlit "heap_ptr",ValWord hashes)) |+ (strlit "heap_ptr",ValWord end_) /\Yx t=Yx last.
Proof.
intros C N H Fit E count hashes end_.
destruct(returning_header_count _ _ _ E)as(v&V&Cap).
unfold Ya in V;rewrite N in V;injection V as<-.
destruct(YPm _ _ _ _ _ _ _ E)as(_&Body).
assert(Nc:Ya s(strlit "n")(n2w count))by(unfold count;rewrite n2w_w2n;exact N).
assert(Sz:count*8+8<dimword 64/\count*32+32<dimword 64)by(unfold count;change(dimword 64)with 18446744073709551616;lia).
destruct(Yc2d s t(strlit "hs")_ count 8 hp ret C Nc H Fit(proj1 Sz)Body)as(a&z&Tail&Ca&Da&Ma&Ga&Ha&Ka&Ra&Ba&Mz).
assert(Ptr:Yn a hashes)by(unfold Yn;rewrite Ga,FLOOKUP_UPDATE;reflexivity).
destruct(Yc2d a z(strlit "hashes")Yc2e count 32 hashes ret Ca(Ka(strlit "n") (n2w count)ltac:(discriminate)Nc)Ptr Ba(proj2 Sz)Tail)as(b&last&Run&Cb&Db&Mb&Gb&Hb&Kb&Rb&Bb&Ml).
exists b,last;split;[exact Run|];split;[exact(eq_trans Mb Ma)|];split;[apply Kb;[discriminate|exact Ha]|].
split;[exact Hb|];split;[apply Kb;[discriminate|apply Ka;[discriminate|exact N]]|].
split;[unfold Yn;rewrite Gb,FLOOKUP_UPDATE;reflexivity|].
fold hashes in Ra;fold end_ in Rb,Bb;fold hashes in Ga;fold end_ in Gb;repeat split;try lia;try assumption;congruence.
Qed.
End QaHZ.
Module QaHa.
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
Import QN QT QU Qaa QdV QaM Qda Qbg QJ QQ QbC QaZ QhC QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxR Qdd QdV QQ QaO QtU QaA QaHU Qg2.
Import Parameters.
Import Qaa.
Import QVE QaHZ Qda Qa4 ProtectedGlobal QaA QaY.
Import alignment.
Definition Yc2g:=match Yc2e with Dec _ _ _(Seq lp _)=>lp|_=>panLang.Skip end.
Definition Yc2h:=match Yc2g with While _ b=>b|_=>panLang.Skip end.
Definition Yc2i:=panLang.Load One(indexed_address(strlit "arr")(strlit "i")16).
Definition Yc2j:=Op Add[loc "arr";Panop Mul[loc "i";panLang.Const(n2w 16)];panLang.Const(n2w 8)]:exp 64.
Definition Yc2k:=panLang.Load One Yc2j.
Definition Yc2l:=indexed_address(strlit "hs")(strlit "i")8.
Definition Yc2m:=indexed_address(strlit "hashes")(strlit "i")32.
Definition Yc2n:=discard "keccak256"[Yc2i;Yc2k;Yc2m].
Definition Yc2o:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)):prog 64.
Definition header_writes:=Seq(panLang.Store Yc2l(loc "h"))(Seq Yc2n Yc2o).
Example header_iteration_shape:Yc2h=DecCall(strlit "h")One(strlit "decode_header")[Yc2i;Yc2k]header_writes.
Proof. reflexivity. Qed.
Definition Yc2p:=map strlit["keccak_st";"keccak_pad"].
Definition Yc2q:=map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"].
Example header_global_checks:forallb(fun k=>call_global_check k(preserves_key k 12)Yc2h)Yc2p=true/\ forallb(fun k=>call_global_check k(preserves_key k 8)header_writes)Yc2q=true/\ forallb(fun k=>call_global_check k(preserves_key k 12)(Yh guestFn_decode_header))Yc2p=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yc2r {F} ks depth p(s t:state 64 F)r:forallb(fun k=>call_global_check k(preserves_key k depth)p)ks=true ->code s=Yi ->evaluate(p,s)=(r,t) ->forall k,In k ks ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof. intros Q C E k InK;rewrite forallb_forall in Q;exact(YbU k _(@YbM F k depth)p(Q _ InK)s t r C E). Qed.
Lemma Yc2s ptr i stride:w2n ptr+i*stride<dimword 64 ->w2n(Yg1 ptr(n2w i)stride)=w2n ptr+i*stride.
Proof. intro Fit;unfold Yg1;rewrite word_mul_n2w,Yq by lia;reflexivity. Qed.
Lemma Yc2t {F}(s t:state 64 F)st pad out a:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s Yc2m=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n out ->w2n out+32<=dimword 64 ->evaluate(Yc2n,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D As Ap S P Sep Room E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&val&z&Args&_).
change(extra.OPT_MMAP(eval s)[Yc2i;Yc2k;Yc2m]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s Yc2i);[|discriminate Args];destruct(eval s Yc2k)as[w|]eqn:Len;[|discriminate Args].
destruct(YgT _ _ _ Len)as(n& ->).
exact(Ybnh s t Yc2i Yc2k Yc2m st pad out n a C St Pad D Len As Ap S P Sep Room E).
Qed.
Theorem Yc2u {F}(s t:state 64 F)hs hashes i st pad a:mapped s ->Ya s(strlit "hs")hs ->Ya s(strlit "hashes")hashes ->Ya s(strlit "i")(n2w i) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->w2n hs+i*8+8<=w2n hashes ->w2n hashes+i*32+32<=dimword 64 ->evaluate(header_writes,s)=(None,t) ->memory t a=memory s a/\Ya t(strlit "i")(n2w(i+1)).
Proof.
intros M Hs Hashes I St Pad As Ap S P Sep Hroom Droom E.
destruct(Ya5 _ _ _ _ E)as(v&Store&Rest);destruct(Ya5 _ _ _ _ Rest)as(z&Hash&Inc).
destruct(Ybr _ _ _ _ Store)as(Lv&Gv).
assert(Mem:memory v a=memory s a).
{ refine(YtE s v Yc2l(loc "h") (Yg1 hs(n2w i)8) (w2n hs)M(Yvy _ _ _ _ _ _ Hs I)_ Store a ltac:(lia)).
rewrite Yc2s by(pose proof(w2n_lt hashes);lia);lia. }
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Lv;exact I).
assert(Hv:Ya v(strlit "hashes")hashes)by(unfold Ya;rewrite Lv;exact Hashes).
assert(Dpos:w2n(Yg1 hashes(n2w i)32)=w2n hashes+i*32)by(apply Yc2s;lia).
pose proof(Yc2t v z st pad(Yg1 hashes(n2w i)32)a(eq_trans(evaluate_code_invariant _ _ _ _ Store)(proj1 M))ltac:(rewrite Gv;exact St)ltac:(rewrite Gv;exact Pad) (Yvy _ _ _ _ _ _ Hv Iv)As Ap S P ltac:(lia)ltac:(lia)Hash)as Kept.
assert(Iz:Ya z(strlit "i")(n2w i))by(unfold Ya;rewrite(Yil _ _ _ _ Hash);exact Iv).
destruct(Yc5 _ _ _ _ Inc)as(w&V& ->);rewrite(Ybj _ _ _ _ Iz),word_add_n2w in V;injection V as<-.
split;[exact(eq_trans Kept Mem)|apply YaS].
Qed.
End QaHa.
Module QaHb.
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
Import QN QT QU QaM Qbg QJ QQ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxR QQ QtU QaHU Qg2 Qar.
Import Parameters.
Import QaHY ProtectedGlobal Qak.
Import alignment.
Import QaHa QYC QaC.
Theorem Yc2v {F}(s t:state 64 F)hs hashes hp fp sp i st pad a:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "hs")hs ->Ya s(strlit "hashes")hashes ->Ya s(strlit "i")(n2w i) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->w2n hs+i*8+8<=w2n hashes ->w2n hashes+i*32+32<=w2n hp ->evaluate(Yc2h,s)=(None,t) ->exists end_,w2n hp<=w2n end_/\YaH t end_ fp sp/\YbD end_ fp sp/\ memory t a=memory s a/\Ya t(strlit "i")(n2w(i+1)).
Proof.
intros M P O Hs Hashes I St Pad As Ap S B Low Room Fit E;rewrite header_iteration_shape in E.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_header")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_header,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yc2a F en z hp fp sp val M P O Call)as(end_&Grow&Pz&Oz&Kept);pose proof(YI _ en _ _ Call M)as Mz;pose proof(Yc2r Yc2p 12 _ en z _(proj2(proj2 header_global_checks)) (proj1 M)Call)as Gl end.
lazymatch type of Body with evaluate(_,?b)=_=>set(bound:=b)in*end.
assert(K:forall key w,key<>strlit "h" ->Ya s key w ->Ya bound key w)by(intros key w Ne H;unfold bound;apply Yat;[congruence|exact H]).
assert(Stb:FLOOKUP(globals bound)(strlit "keccak_st")=Some(ValWord st))by(change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st));rewrite(Gl(strlit "keccak_st")ltac:(cbn;auto));exact St).
assert(Padb:FLOOKUP(globals bound)(strlit "keccak_pad")=Some(ValWord pad))by(change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad));rewrite(Gl(strlit "keccak_pad")ltac:(cbn;auto));exact Pad).
destruct(Yc2u bound last hs hashes i st pad a Mz(K(strlit "hs")_ ltac:(discriminate)Hs) (K(strlit "hashes")_ ltac:(discriminate)Hashes) (K(strlit "i")_ ltac:(discriminate)I)Stb Padb As Ap S B Low Room ltac:(pose proof(w2n_lt hp);lia)Body)as(Saved&It).
pose proof(Yc2r Yc2q 8 header_writes bound last None(proj1(proj2 header_global_checks)) (proj1 Mz)Body)as Keys.
exists end_;split;[exact Grow|];split.
- change(YaH last end_ fp sp);unfold YaH in*;destruct Pz as(H&Fp&Sp);repeat split;rewrite Keys by(cbn;auto);assumption.
- split;[exact Oz|];split;[exact(eq_trans Saved(Kept a ltac:(lia)))|].
unfold Ya;rewrite Yb18 by discriminate;exact It.
Qed.
End QaHb.
Module QaHc.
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
Import QN QT QU QaM Qda QaN QJ QQ QjB QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxR QaN QQ QtU QaHU Qg2 Qar.
Import Parameters.
Import Qda ProtectedGlobal QaN.
Import alignment.
Import QaHa QaHb.
Definition Yc2w:exp 64:=Cmp Less(loc "i")(loc "n").
Lemma Yc2x:Yc2g=While Yc2w Yc2h.
Proof. reflexivity. Qed.
Lemma Yc2y {F}(s:state 64 F)i n:i<=n ->n<=256 ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->eval s Yc2w=Some(ValWord(if i<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I N;cbn[Yc2w loc eval];rewrite I,N;cbn[word_cmp ValWord];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N i)(Z.of_N n)),(N.ltb_spec i n);lia||reflexivity.
Qed.
Theorem Yc2z {F}(s t:state 64 F)hs hashes hp fp sp i n st pad a:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "hs")hs ->Ya s(strlit "hashes")hashes ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->i<=n ->n<=256 ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->w2n hs+n*8+8<=w2n hashes ->w2n hashes+n*32+32<=w2n hp ->evaluate(Yc2g,s)=(None,t) ->exists end_,w2n hp<=w2n end_/\YaH t end_ fp sp/\YbD end_ fp sp/\ memory t a=memory s a/\Ya t(strlit "i")(n2w n).
Proof.
remember(n-i)as left eqn:Rank;revert s hp i Rank;induction left as[left IH]using(well_founded_induction N.lt_wf_0).
intros s hp i ->M P O H D I N Le Cap St Pad As Ap S B Sep Room Fit E;rewrite Yc2x,evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Yc2y _ _ _ Le Cap I N)in E;destruct(N.ltb_spec i n)as[More|Done].
2:{ injection E as<-;replace n with i by lia;exists hp;split;[lia|auto]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yc2h,dec_clock s))as[[res|]z]eqn:Step.
{ pose proof(Ys8 Yc2h eq_refl _ _ _ Step)as Flow;destruct res;contradiction||discriminate E. }
destruct(Yc2v(dec_clock s)z hs hashes hp fp sp i st pad a M P O H D I St Pad As Ap S B Sep ltac:(lia)ltac:(lia)Step)as(end_&Grow&Pz&Oz&Mem&Iz).
assert(K:forall key w,QaN.framed key Yc2h=true ->Ya s key w ->Ya z key w)by(intros key w Check Init;unfold Ya;rewrite(QaN.Ybg key Yc2h Check _ _ _ Step Logic.I);exact Init).
pose proof(Yc2r Yc2p 12 _(dec_clock s)z _(proj1 header_global_checks) (proj1 M)Step)as G.
destruct(IH(n-(i+1))ltac:(lia)z end_(i+1)eq_refl(YI _(dec_clock s)_ _ Step M)Pz Oz(K(strlit "hs")hs eq_refl H) (K(strlit "hashes")hashes eq_refl D)Iz(K(strlit "n")_ eq_refl N)ltac:(lia)Cap ltac:(rewrite G by(cbn;auto);exact St)ltac:(rewrite G by(cbn;auto);exact Pad)As Ap S B Sep Room ltac:(lia)E)as(fin&Bigger&Pf&Of&Saved&Ifin).
exists fin;split;[lia|];split;[exact Pf|];split;[exact Of|];split;[exact(eq_trans Saved Mem)|exact Ifin].
Qed.
End QaHc.
Module QaHd.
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
Import QN QT QU QaM Qbg QJ QQ Qbf QjB QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxR Qaj Qbf QQ QtU QaA QaHU Qg2 Qa1 Qar.
Import Parameters.
Import QaHZ ProtectedGlobal QaA.
Import alignment.
Import QaHa QaHc Qaj.
Definition Yc30:=match Yc2e with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Example header_passes:Yc2e=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yc2g Yc30) /\ ordinary_or_raise Yc2g=true/\arithmetic_read_only(arithmetic_reader 5)Yc30=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yc31 {F}(s t:state 64 F)hs hashes hp fp sp n st pad a ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "hs")hs ->Ya s(strlit "hashes")hashes ->Ya s(strlit "n")(n2w n) ->n<=256 ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->w2n hs+n*8+8<=w2n hashes ->w2n hashes+n*32+32<=w2n hp ->evaluate(Yc2e,s)=(Some(panSem.Return ret),t) ->exists end_,w2n hp<=w2n end_/\YaH t end_ fp sp/\YbD end_ fp sp/\memory t a=memory s a.
Proof.
intros M P O H D N Cap St Pad As Ap S B Sep Span Fit E.
destruct header_passes as(Shape&Ordinary&Read);rewrite Shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(val&last& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YdO Yc2g Yc30 entry last ret(fun s t v R=>Ys8 _ Ordinary s t _ R)Body)as(z&Scan&Link).
assert(K:forall key w,key<>strlit "i" ->Ya s key w ->Ya entry key w)by(intros key w Ne V;apply Yat;[congruence|exact V]).
destruct(Yc2z entry z hs hashes hp fp sp 0 n st pad a M P O(K(strlit "hs")hs ltac:(discriminate)H) (K(strlit "hashes")hashes ltac:(discriminate)D) (YaS _ _ _) (K(strlit "n")_ ltac:(discriminate)N)ltac:(lia)Cap St Pad As Ap S B Sep Span Fit Scan)as(end_&Room&Pz&Oz&Mem&_).
pose proof(YdJ _(Yb3 5)_ Read _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Scan)(proj1 M))Link)as Eq.
unfold Yx in Eq;injection Eq as Ml Gl.
exists end_;split;[exact Room|];split;[change(YaH last end_ fp sp);unfold YaH;rewrite Gl;exact Pz|].
split;[exact Oz|exact(eq_trans(f_equal(fun m=>m a)Ml)Mem)].
Qed.
End QaHd.
Module QaHe.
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
Import QN QT QU QaM Qda QJ QQ Qdo QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxR QQ QtU QaHU Qg2.
Import Parameters.
Import Qda ProtectedGlobal.
Import alignment.
Import QaHa QaHc QaHd Qa0U Qa0T Qa0J QtK QeL Ql6 Qk5 Qa8 Qbn Qao Qay Qdo QU.
Definition Yc32:=match FLOOKUP(Ya9G Ya9N)(strlit "rlp_item_total")with|Some ticks=>Ya9A((2+ticks)*18446744073709551616)|None=>FEMPTY end.
Lemma Yc33 {F}:@YPg F Yc32.
Proof.
destruct(Ya9I Ya9N)as(i&Q);unfold Yc32;rewrite Q.
apply(Ya9B _(Ya7o i(Ya9H _(@Ya9R F)_ _ Q)Ya8R)).
Qed.
Definition Yc34:=match Yc30 with Seq _(Seq(While _ b)_)=>b|_=>panLang.Skip end.
Definition Yc35 p:=Yda(Yamp Yc32)p.
Definition Yc36:=Eval vm_compute in match Yc35 Yc2h with Some n=>n|_=>0 end.
Definition Yc37:=Eval vm_compute in match Yc35 Yc34 with Some n=>n|_=>0 end.
Example header_body_quotes:Yc35 Yc2h=Some Yc36/\Yc35 Yc34=Some Yc37.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yc38 {F} p price:Yc35 p=Some price ->@Yb1 F YA p price.
Proof. apply(YdY _(Yamq _(@Yc33 F))). Qed.
Definition Yc39 p price n:=YA(While Yc2w p)+(YA(While Yc2w p)+price)*n.
Lemma Yc3A {F} p price:nested_stride(strlit "i")p=Some 1 ->nested_stride(strlit "n")p=Some 0 -> @Yb1 F YA p price ->forall(s t:state 64 F)i n r k,mapped s ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->i<=257 ->n<=256 ->evaluate(While Yc2w p,s)=(r,t) ->r<>Some TimeOut ->source_work YA(While Yc2w p)s=Some k ->k<=Yc39 p price(n-i).
Proof.
intros Inc Const Price s t i n r k M I N Small Cap E Nt W.
refine(Yos YA Yc2w p(fun st j=>mapped st/\Ya st(strlit "n")(n2w n) /\ exists x,x<=257/\Ya st(strlit "i")(n2w x) /\j=n-x)price _(n-i)s r t _ E Nt k W).
2:{ split;[exact M|];split;[exact N|exists i;auto]. }
intros st j w res u(Map&Count&x&Bnd&Ix& ->)G NZ Clock Body Ok;split;[intros h H;exact(Price(dec_clock st)res u h Map Body Ok H)|].
assert(Lt:x<n).
{ cbn[Yc2w loc eval]in G;rewrite Ix,Count in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G;unfold Zs in G.
rewrite !w2n_n2w,!N.mod_small in G by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808 in G;destruct(N.leb_spec 9223372036854775808 x);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N x)(Z.of_N n));[lia|injection G as<-;contradiction]. }
pose proof(YhI _ _ _ Inc(dec_clock st)_ Ix)as D.
pose proof(YhI _ _ _ Const(dec_clock st)_ Count)as Stay.
rewrite Body in D,Stay;destruct res as[rr|];[destruct rr|];try solve[lia|contradiction].
all:rewrite(proj1 WORD_ADD_0)in Stay;rewrite word_add_n2w in D;exists(n-(x+1));split;[lia|];split;[exact(YI _(dec_clock st)_ _ Body Map)|];split;[exact Stay|exists(x+1);split;[lia|auto]].
Qed.
Example header_step_counters:nested_stride(strlit "i")Yc2h=Some 1/\nested_stride(strlit "n")Yc2h=Some 0/\ nested_stride(strlit "i")Yc34=Some 1/\nested_stride(strlit "n")Yc34=Some 0.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaHe.
Module Qu6.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qay QbM Qao QT QN.
Open Scope N_scope.
Import QbT.
Import Ast.
Import Qsy.
Local Opaque Yi.
Import QJ.
Lemma Yxw {F} p q(s:state 64 F)a b:Ybq s p a -> (forall u,evaluate(p,s)=(None,u) ->Ybq u q b) ->Ybq s(Seq p q) (1+(a+b)).
Proof.
intros left right r t k E good W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(left _ _ _ L good J);injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(Yaz YA q u)as[h H];rewrite H in W.
pose proof(left _ _ _ L ltac:(discriminate)J);pose proof(right _ eq_refl _ _ _ E good H).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Lemma Yc3B {F} key e q(s:state 64 F)b: (forall v,eval s e=Some v ->evaluate(Assign Local key e,s)=(None,set_var key v s) ->Ybq(set_var key v s)q b) ->Ybq s(Seq(Assign Local key e)q) (1+(YA(Assign Local key e)+b)).
Proof.
intros After;apply Yxw.
- intros r t j _ _ W;rewrite YaO in W;cbn[work_layer]in W;injection W as<-;rewrite N.add_0_r;reflexivity.
- intros u Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate];injection E as<-;exact(After _ eq_refl Run).
Qed.
Lemma Y10 {F} root(start:state 64 F)key sh e p(s t:state 64 F)r k n:reached root start(Dec key sh e p)s -> (forall v,eval s e=Some v ->reached root start p(set_var key v s) ->forall u o h,evaluate(p,set_var key v s)=(o,u) ->o<>Some TimeOut ->source_work YA p(set_var key v s)=Some h ->h<=n) ->evaluate(Dec key sh e p,s)=(r,t) ->r<>Some TimeOut ->source_work YA(Dec key sh e p)s=Some k ->k<=(1+operand_steps e)+n.
Proof.
intros R step E ok W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[destruct(bool_decide _)eqn:Sh|];try solve[injection W as<-;cbn[YA];lia].
destruct(Yaz YA p(set_var key v s))as[h H].
rewrite<-YaO in W;change(Yix(YA(Dec key sh e p)) (source_work YA p(set_var key v s))=Some k)in W;rewrite H in W;destruct(evaluate(p,set_locals(locals s|+ (key,v))s))as[res u]eqn:B.
injection E as<- _;pose proof(step v eq_refl(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V(proj1(bool_decide_spec _)Sh)))_ _ _ B ok H);injection W as<-;apply N.add_le_mono_l;assumption.
all:injection W as<-;change((1+operand_steps e)+0<=(1+operand_steps e)+n);apply N.add_le_mono_l;lia.
Qed.
End Qu6.
Module QaHf.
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
Import QN QT QU QaM Qda Qbg QaN QJ QQ QbC QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxR QaN QQ QtU QaHU Qg2.
Import Parameters.
Import QaHZ Qda ProtectedGlobal QaN.
Import alignment.
Import QaHa QaHc QaHd QtK Qa8 Qbn Qao Qay QU QaHe QbT QnS Qu6 Qlw.
Definition Yc3C:=Assign Local(strlit "i")(panLang.Const(n2w 1)):prog 64.
Definition Yc3D:=panLang.Return(panLang.RStruct[loc "hs";loc "hashes"]):prog 64.
Definition Yc3E:=While Yc2w Yc34.
Example header_links_exact:Yc30=Seq Yc3C(Seq Yc3E Yc3D).
Proof. reflexivity. Qed.
Definition small_quote:=Yda(fun _=>None).
Lemma Yc3F {F} p price:small_quote p=Some price ->@Yb1 F YA p price.
Proof. apply(YdY(fun _=>None));intros f ps b sh n D H;discriminate H. Qed.
Definition Yc3G p:=match small_quote p with Some price=>price|_=>0 end.
Definition Yc3H:=1+(Yc3G Yc3C+(1+(Yc39 Yc34 Yc37 255+Yc3G Yc3D))).
Definition Yc3I:=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(Yc39 Yc2h Yc36 256+Yc3H)).
Lemma Yc3J {F}(s:state 64 F)n:mapped s ->Ya s(strlit "n")(n2w n) ->n<=256 ->QbT.Ybq s Yc30 Yc3H.
Proof.
intros M N Cap;rewrite header_links_exact;unfold Yc3H;apply Yxw.
- exact(fun r t k=>@Yc3F F Yc3C(Yc3G Yc3C)eq_refl s r t k M).
- intros u Assigned;destruct(Yc5 _ _ _ _ Assigned)as(w&V& ->);injection V as<-.
eapply YGO;[exact M| |exact(@Yc3F F Yc3D(Yc3G Yc3D)eq_refl)].
intros r t k E Good W;destruct header_step_counters as(_&_&Inc&Stay).
eapply N.le_trans;[exact(Yc3A _ _ Inc Stay(@Yc38 F _ _(proj2 header_body_quotes)) (set_var(strlit "i")(ValWord(n2w 1))s)t 1 n r k M(YaS _ _ _) (Yat s(strlit "i")_(strlit "n")_ ltac:(discriminate)N)ltac:(lia)Cap E Good W)|].
unfold Yc39;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
Lemma Yc3K {F}(s:state 64 F)n:mapped s ->Ya s(strlit "n")(n2w n) ->n<=256 ->QbT.Ybq s Yc2e Yc3I.
Proof.
intros M N Cap;rewrite(proj1 header_passes);intros r t k E Nt W.
eapply Ypt;[|exact E|exact Nt|exact W];intros v V;injection V as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
assert(Nen:Ya en(strlit "n")(n2w n))by(apply Yat;[discriminate|exact N]).
intros z0 out0 j0 Run0 Good0 Work0;refine(Yxw Yc2g Yc30 en _ _ _ _ out0 z0 j0 Run0 Good0 Work0).
- intros out z j Run Good Work;rewrite Yc2x in Run,Work;destruct header_step_counters as(Inc&Stay&_).
eapply N.le_trans;[exact(Yc3A _ _ Inc Stay(@Yc38 F _ _(proj1 header_body_quotes))en z 0 n out j M(YaS _ _ _)Nen ltac:(lia)Cap Run Good Work)|].
unfold Yc39;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
- intros z Pass;apply(Yc3J z n(YI _ en _ _ Pass M));[|exact Cap].
unfold Ya;rewrite(QaN.Ybg(strlit "n")Yc2g eq_refl _ _ _ Pass Logic.I);exact Nen.
Qed.
End QaHf.
Module QaHg.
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
Import QN QT QU QaM Qda Qbg QJ QQ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxR QaHS QQ QtU QaHU Qg2.
Import Parameters.
Import QaHZ Qda ProtectedGlobal.
Import alignment.
Import QtK Qk5 Qbn Qao Qay QU QaHe QbT Qu6 QxK QaHS QaHf.
Definition Yc3L:=match headers_body with Seq g _=>g|_=>panLang.Skip end.
Definition header_allocation k stride q:=DecCall k One(strlit "alloc")[Yc2b stride]q.
Definition Yc3M:=header_allocation(strlit "hashes")32 Yc2e.
Definition Yc3N:=header_allocation(strlit "hs")8 Yc3M.
Definition Yc3O:=Eval vm_compute in match Yamp Yc32(strlit "alloc")with Some x=>x|_=>0 end.
Example header_alloc_price:Yamp Yc32(strlit "alloc")=Some Yc3O.
Proof. vm_compute;reflexivity. Qed.
Definition Yc3P k stride tail n:=YA(header_allocation k stride tail)+(Yc3O+n).
Lemma Yc3Q {F}(s:state 64 F)key stride q grade n:key<>strlit "n" ->mapped s ->Ya s(strlit "n")(n2w n) -> (forall u:state 64 F,mapped u ->Ya u(strlit "n")(n2w n) ->QbT.Ybq u q grade) ->QbT.Ybq s(header_allocation key stride q)(Yc3P key stride q grade).
Proof.
intros Ne M N Q;apply(YaiT _ _ _ _ _ _ _ s(fun _ _=>True));[exact M| |].
- intros ps b rt ls Decl;split;[|auto].
intros r t k;exact(Yamq _(@Yc33 F)_ _ _ _ _ Decl header_alloc_price(set_locals ls(dec_clock s))r t k M).
- intros u v Mu _;apply Q;[exact Mu|apply Yat;[exact Ne|exact N]].
Qed.
Lemma Yc3R {F}(s u:state 64 F):evaluate(Yc3L,s)=(None,u) ->exists n,u=s/\Ya s(strlit "n")(n2w n) /\n<=256.
Proof.
change(Yc3L)with(If(Cmp Lower(panLang.Const(n2w 256))(loc "n"))(Raise(strlit "BlockErr")(panLang.Const(n2w 1)))panLang.Skip).
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(Cmp Lower(panLang.Const(n2w 256))(loc "n")))as[[[w]| |]|]eqn:G;try discriminate.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP _ _);try discriminate;destruct(_&&_)%bool;discriminate.
- rewrite evaluate_eqn;cbn[evaluate_body];intros[= <-];apply Bool.negb_false_iff in Z;apply bool_decide_spec in Z;subst w.
destruct(YQu _ _ _ G)as(x&y&X&Y&Size);injection X as<-.
exists(w2n y);rewrite n2w_w2n;auto.
Qed.
Definition Yc3S:=1+(Yc3G Yc3L+Yc3P(strlit "hs")8 Yc3M(Yc3P(strlit "hashes")32 Yc2e Yc3I)).
Theorem Yc3T {F}:@Yb1 F YA headers_body Yc3S.
Proof.
intros s r t k M E Nt W;change headers_body with(Seq Yc3L Yc3N)in E,W.
refine(Yxw Yc3L Yc3N s _ _ _ _ r t k E Nt W).
- exact(fun r t k=>@Yc3F F Yc3L(Yc3G Yc3L)eq_refl s r t k M).
- intros u G;destruct(Yc3R _ _ G)as(n& -> &N&Cap).
apply(Yc3Q _ _ _ _ _ n);[discriminate|exact M|exact N|].
intros a Ma Na;apply(Yc3Q _ _ _ _ _ n);[discriminate|exact Ma|exact Na|].
intros b Mb Nb;exact(Yc3K b n Mb Nb Cap).
Qed.
End QaHg.
Module QaHh.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qew QcV Qbn Qao.
Lemma Yc3U {F}:@YuA F YOI 64.
Proof.
intros s r t M E Nt;destruct(FLOOKUP(locals s)(strlit "cap"))as[[[cap]| | ]|]eqn:C.
1:exact(Ya4Y Ya4c(strlit "cap")64 s cap r t C ltac:(apply LSL_LIMIT;reflexivity)E Nt).
all:change(evaluate(While Ya4c(Ya4V(strlit "cap")),s)=(r,t))in E;rewrite(evaluate_eqn(While _ _))in E;cbn[evaluate_body]in E;cbn[Ya4c YOI Yh guestFn_nodedb_build body eval]in E;rewrite C in E;injection E as<- <-;lia.
Qed.
Definition Yc3V:=YnH YOI 64.
Lemma Yc3W {F}:@Yb1 F YA YOI Yc3V.
Proof. exact(YajX YOI 64 eq_refl Yc3U). Qed.
End QaHh.
Module QaHi.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qk5 Qao Qa8 Qfj QaEd QaEe QaHh Qbn.
Definition Yc3X(g:exp 64)(b:prog 64):=match g with Cmp _(Var Local k)_=>Some(if bool_decide(k=strlit "cap")then Yc3V else(YA(While g b)+row_work)*Yko 16)|_=>None end.
Definition Yc3Y f:=if bool_decide(f=strlit "htab_new")then Some 163065 else None.
Definition Yc3Z:=normal_quote_using Yc3X Yc3Y(Yh guestFn_nodedb_build).
Definition Yc3a:=Eval vm_compute in match Yc3Z with Some n=>n|None=>0 end.
Lemma Yc3b {F}:@Ydq F Yc3Y.
Proof.
intros f ps p sh n D;unfold Yc3Y;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;subst f|discriminate].
intros[= <-];apply(Yamv _ _ _ _ _ D);vm_compute;reflexivity.
Qed.
Theorem Yc3c {F}:@Yb1 F YA(Yh guestFn_nodedb_build)Yc3a.
Proof.
apply(@YCj F Yc3X Yc3Y Yc3b); [|vm_compute;reflexivity].
unfold Yh;cbn[guestFn_nodedb_build body loop_obligations];split.
- intros extra[= <-]s r t k M E Nt W;pose proof(@Yc3W F s r t k M E Nt W)as Cost.
eapply N.le_trans;[exact Cost|apply N.le_add_l].
- split;[|exact Logic.I];intros extra[= <-];exact Ybno.
Qed.
End QaHi.
Module Qxk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qa8 QN QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qk5 QrR Qa4x QaHg QaHS Qa0B QaHi.
Definition Yc3d f:=if bool_decide(f=strlit "validate_headers")then Some Yc3S else if bool_decide(f=strlit "nodedb_build")then Some Yc3a else Yamu f.
Lemma Yc3e {F}:@Ydq F Yc3d.
Proof.
intros f args p sh n D;unfold Yc3d;destruct(bool_decide(f=strlit "validate_headers"))eqn:B.
2:{ destruct(bool_decide(f=strlit "nodedb_build"))eqn:Db;[|exact(Yamv _ _ _ _ _ D)].
apply bool_decide_spec in Db;subst f;intros[= <-].
rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;apply Yc3c. }
apply bool_decide_spec in B;subst f;intros[= <-].
assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;apply Yc3T.
Qed.
Definition Yc3f si ph eb f:=if bool_decide(f=strlit "execute_block")then Some eb else if bool_decide(f=strlit "payload_header")then Some ph else if bool_decide(f=strlit "state_init")then Some si else if bool_decide(f=strlit "is_valid_versioned_hashes")then Some Yamb else Yc3d f.
Definition Yc3g si ph eb:=Yda(Yc3f si ph eb) (Yh guestFn_run_attempt).
Definition Yc3h f:=if bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init")then Some(0,[f])else option_map Y4y(if bool_decide(f=strlit "is_valid_versioned_hashes")then Some Yamb else Yc3d f).
Definition Yc3i:=Eval vm_compute in match fine_open_quote Yc3h(Yh guestFn_run_attempt)with|Some(n,_)=>n|None=>0 end.
Example capped_structure:fine_open_quote Yc3h(Yh guestFn_run_attempt)=Some(Yc3i,map strlit["state_init";"payload_header";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Lemma Yc3j si ph eb f:YWb(Yamw si ph eb) (Yc3h f) (Yc3f si ph eb f).
Proof.
unfold Yc3h,Yc3f;destruct(bool_decide(f=strlit "execute_block"))eqn:E, (bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply Yamh;intros t[= <-];unfold open_value,Yamw;rewrite ?E,?P;cbn[fst snd map fold_right];rewrite ?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem Yc3k si ph eb:Yc3g si ph eb=Some(Yc3i+si+ph+eb).
Proof.
pose proof(Yamm _ _ _(Yc3j si ph eb)_ _ capped_structure)as Eq;unfold Yc3g.
rewrite Eq;change(Some(Yc3i+(si+(ph+(eb+0))))=Some(Yc3i+si+ph+eb));f_equal;lia.
Qed.
Local Opaque guestAst Yi Yc3i Yc3d.
Theorem Yc3l {F} root(start:state 64 F)si ph eb:YbZ root start(Yh guestFn_state_init)si ->YbZ root start(Yh guestFn_payload_header)ph ->YbZ root start(Yh guestFn_execute_block)eb ->YbZ root start(Yh guestFn_run_attempt) (Yc3i+si+ph+eb).
Proof.
intros Si Ph Eb;refine(YMu root start _(Yc3f si ph eb)_ _ _(YSG _) (Yc3k si ph eb)).
intros f ps p sh n D;unfold Yc3f;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B3.
{ apply bool_decide_spec in B3;subst f;intros[= <-];rewrite V in D;injection D as _<- _;apply Ydr;exact(Yama _ versioned_scan_checked). }
intros Price;apply Ydr;exact(Yc3e _ _ _ _ _ D Price).
Qed.
End Qxk.
Module QaHj.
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
Import QN QT QU QaM Qbg QaN Qam QJ QQ Qad Qbf QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGm Qaj QaM QgI Qax QaHM QaGn QaGo Qac QaB QLW Qad QaO Qae.
Theorem Yc3m {F}(start s t:state 64 F)p wit si ret:reached QG.entry_call start Ybzo s ->code s=Yi ->Ya s(strlit "p")p ->Ya s(strlit "si")si ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->evaluate(Ybzo,s)=(Some(panSem.Return ret),t) ->exists u last,reached QG.entry_call start YZl u/\ evaluate(YZl,u)=(Some(panSem.Return ret),last) /\Yx t=Yx last/\globals u=globals s/\ Ya u(strlit "si")si/\Ya u(strlit "np")(p+n2w 16)%w/\Ya u(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(Yc1r _ _ _ _ _ _ _ _ _ Site E)as(v&last&A&R&Run&M1).
cbn[eval extra.OPT_MMAP]in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0)in A;injection A as<-.
destruct(Yc1r _ _ _ _ _ _ _ _ _ R Run)as(n&last2&B&R2&Run2&M2).
lazymatch type of B with eval ?st _=_=>set(en:=st)in*end.
assert(Oe:Ya en(strlit "o_npr")(n2w 16))by(apply Yat;[discriminate|exact O]).
assert(We:Ya en(strlit "o_wit")wit)by(apply Yat;[discriminate|exact W]).
cbn[eval extra.OPT_MMAP]in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n)in B;injection B as<-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YaG Ybzp YZl bound last2 ret eq_refl Run2)as(u&Gate&Tail).
pose proof(YdJ _(Yb3 3)Ybzp eq_refl bound u None C Gate)as D.
assert(K:forall key w,Ya bound key w ->Ya u key w)by(intros key w;unfold Ya;rewrite(QaN.Ybg key Ybzp eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
repeat split;apply K;unfold bound,en;repeat first[apply YaS|apply Yat;[discriminate|]|assumption].
Qed.
Theorem Yc3n {F}(start s t:state 64 F)scratch p wit si ret:mapped start ->reached QG.entry_call start Ybzq s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s si ->Ya s(strlit "p")p ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->evaluate(Ybzq,s)=(Some(panSem.Return ret),t) ->exists b last,reached QG.entry_call start YZl b/\evaluate(YZl,b)=(Some(panSem.Return ret),last) /\ Yx t=Yx last/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yac si(n2w 96))) /\ w2n si+96<=w2n(Yac si(n2w 96)) /\w2n(Yac si(n2w 96))<=w2n Yy/\Ya b(strlit "si")si/\ Ya b(strlit "np")(p+n2w 16)%w/\Ya b(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros M R Sc H P O W Low Fit E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Alloc&_&Cont&Body& ->).
injection Args as<-;unfold lookup_code in Look;rewrite C,Yey in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 96)val C eq_refl Alloc)as(h&Ptr&Room&Limit& -> &Mem&G)end.
change(Yn s h)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-;specialize(Room Fit).
change(w2n si+96<=w2n(Yac si(n2w 96)))in Room.
destruct(Yc4 _ _ _ _ _ _ Body)as(a&Put&Tail);destruct(Ybr _ _ _ _ Put)as(La&Ga).
assert(Ra:reached QG.entry_call start Ybzo a)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->Ya s key w ->Ya a key w)by(intros key w Ne V;unfold Ya;rewrite La;apply Yat;[congruence|exact V]).
assert(Si:Ya a(strlit "si")si)by(unfold Ya;rewrite La;apply YaS).
destruct(Yc3m start a last p wit si ret Ra(proj1(path_mapped _ _ _ _ M Ra)) (Keep(strlit "p")_ ltac:(discriminate)P)Si(Keep(strlit "o_npr")_ ltac:(discriminate)O) (Keep(strlit "o_wit")_ ltac:(discriminate)W)Tail)as(b&done_&Rb&Run&MemLast&Gb&Sb&Np&Len).
assert(Globals:globals b=globals s|+ (strlit "heap_ptr",ValWord(Yac si(n2w 96))))by(rewrite Gb,Ga;exact G).
exists b,done_;split;[exact Rb|];split;[exact Run|];split;[exact MemLast|];split;[exact Globals|];auto.
Qed.
End QaHj.
Module QaHk.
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
Import QN QT QU Qaa QaM Qda Qbg QaN Qam QJ QQ Qad Qbf QaX Q13 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGm Qaj QaM QgI Qax QaHM QaGn QaGo Qac QaB QLW Qad QaO Qae Qdd QZ QaGp QaGi Qaa QaGa QaK.
Theorem Yc3o {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:mapped start ->reached QG.entry_call start Ybzr s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->w2n p+w2n n<=w2n limit ->evaluate(Ybzr,s)=(Some(panSem.Return ret),t) ->exists u last wit,reached QG.entry_call start Ybzq u/\evaluate(Ybzq,u)=(Some(panSem.Return ret),last) /\ Yx t=Yx last/\globals u=globals s/\Ya u(strlit "p")p/\Ya u(strlit "o_npr")(n2w 16) /\ Ya u(strlit "o_wit")wit/\w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit/\memory u=memory s.
Proof.
intros M R Sc Hp P Len Low Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(YaG Ybzs Ybzt s t ret eq_refl E)as(a&Check&Run).
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord n])by(cbn[extra.OPT_MMAP eval loc];rewrite Sc,Len;reflexivity).
destruct(Ybzc s a _ scratch(n2w 16)n 2 p limit C Args ltac:(lia)Check Room)as(wit&F0&F1&Bound).
pose proof(YdJ _(Yb3 5)Ybzs eq_refl s a _ C Check)as Data.
assert(G:globals a=globals s)by exact(f_equal snd Data).
assert(Sca:FLOOKUP(globals a)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite(QaN.Ybg(strlit "p")Ybzs eq_refl _ _ _ Check Logic.I);exact P).
assert(Ra:reached QG.entry_call start Ybzt a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Check)]).
destruct(Yc1r _ _ _ _ _ _ _ _ _ Ra Run)as(v&last&Read&R1&Run1&M1).
destruct(YgT _ _ _ Read)as(w& ->);pose proof(YlY a(Var Global(strlit "ssz_offs"))scratch w Sca Read)as First;rewrite F0 in First;injection First as<-.
destruct(Yc1r _ _ _ _ _ _ _ _ _ R1 Run1)as(val&last2&Read2&R2&Run2&M2).
lazymatch type of Read2 with eval ?st _=_=>set(b:=st)in*end.
destruct(YgT _ _ _ Read2)as(w& ->).
assert(Addr:eval b(YbzE 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval b(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn[eval extra.OPT_MMAP];rewrite(Sca:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(YlY b _ _ _ Addr Read2)as Second;change(memory a(scratch+n2w 8)%w=panSem.Word w)in Second;rewrite F1 in Second;injection Second as<-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Pe:Ya en(strlit "p")p)by(unfold en,b;apply Yat;[discriminate|apply Yat;[discriminate|exact Pa]]).
assert(O:Ya en(strlit "o_npr")(n2w 16))by(unfold en,b;apply Yat;[discriminate|apply YaS]).
exists en,last2,wit;split;[exact R2|];split;[exact Run2|];split;[exact(eq_trans M1 M2)|];split;[exact G|].
split;[exact Pe|];split;[exact O|];split;[apply YaS|split;[exact Bound|exact(f_equal fst Data)]].
Qed.
Import QtK Q13 Qam QaK.
Theorem Yc3p {F}(start s t:state 64 F)p wit si ret:reached QG.entry_call start Ybzo s ->code s=Yi ->Ya s(strlit "p")p ->Ya s(strlit "si")si ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->evaluate(Ybzo,s)=(Some(panSem.Return ret),t) ->exists u last,reached QG.entry_call start YZl u/\ evaluate(YZl,u)=(Some(panSem.Return ret),last) /\Yx t=Yx last/\globals u=globals s/\ Ya u(strlit "si")si/\Ya u(strlit "np")(p+n2w 16)%w/\Ya u(strlit "nlen")(wit-n2w 16)%w/\memory u=memory s/\44<=w2n(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(Yc1r _ _ _ _ _ _ _ _ _ Site E)as(v&last&A&R&Run&M1).
cbn[eval extra.OPT_MMAP]in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0)in A;injection A as<-.
destruct(Yc1r _ _ _ _ _ _ _ _ _ R Run)as(n&last2&B&R2&Run2&M2).
lazymatch type of B with eval ?st _=_=>set(en:=st)in*end.
assert(Oe:Ya en(strlit "o_npr")(n2w 16))by(apply Yat;[discriminate|exact O]).
assert(We:Ya en(strlit "o_wit")wit)by(apply Yat;[discriminate|exact W]).
cbn[eval extra.OPT_MMAP]in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n)in B;injection B as<-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YaG Ybzp YZl bound last2 ret eq_refl Run2)as(u&Gate&Tail).
pose proof(YdJ _(Yb3 3)Ybzp eq_refl bound u None C Gate)as D.
assert(K:forall key w,Ya bound key w ->Ya u key w)by(intros key w;unfold Ya;rewrite(QaN.Ybg key Ybzp eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
assert(EnLen:Ya bound(strlit "nlen")(wit-n2w 16)%w)by apply YaS.
destruct(YPV bound u _ _ C Gate)as(Test&Same).
destruct(YQu _ _ _ Test)as(x&y&X&Y&Enough).
change(Ya bound(strlit "nlen")x)in X;unfold Ya in X,EnLen;rewrite EnLen in X;injection X as<-;injection Y as<-.
split;[|split;[|split;[|split;[exact(f_equal fst D)|exact Enough]]]];apply K;unfold bound,en;repeat first[apply YaS|apply Yat;[discriminate|]|assumption].
Qed.
Theorem Yc3q {F}(start s t:state 64 F)scratch p wit si ret:mapped start ->reached QG.entry_call start Ybzq s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s si ->Ya s(strlit "p")p ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->evaluate(Ybzq,s)=(Some(panSem.Return ret),t) ->exists b last,reached QG.entry_call start YZl b/\evaluate(YZl,b)=(Some(panSem.Return ret),last) /\ Yx t=Yx last/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yac si(n2w 96))) /\ w2n si+96<=w2n(Yac si(n2w 96)) /\w2n(Yac si(n2w 96))<=w2n Yy/\Ya b(strlit "si")si/\ Ya b(strlit "np")(p+n2w 16)%w/\Ya b(strlit "nlen")(wit-n2w 16)%w/\44<=w2n(wit-n2w 16)%w/\ (forall addr,w2n addr<w2n si ->memory b addr=memory s addr).
Proof.
intros M R Sc H P O W Low Fit E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Alloc&_&Cont&Body& ->).
injection Args as<-;unfold lookup_code in Look;rewrite C,Yey in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 96)val C eq_refl Alloc)as(h&Ptr&Room&Limit& -> &Mem&G)end.
change(Yn s h)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-;specialize(Room Fit).
change(w2n si+96<=w2n(Yac si(n2w 96)))in Room.
destruct(Yc4 _ _ _ _ _ _ Body)as(a&Put&Tail);destruct(Ybr _ _ _ _ Put)as(La&Ga).
assert(Ra:reached QG.entry_call start Ybzo a)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->Ya s key w ->Ya a key w)by(intros key w Ne V;unfold Ya;rewrite La;apply Yat;[congruence|exact V]).
assert(Si:Ya a(strlit "si")si)by(unfold Ya;rewrite La;apply YaS).
destruct(Yc3p start a last p wit si ret Ra(proj1(path_mapped _ _ _ _ M Ra)) (Keep(strlit "p")_ ltac:(discriminate)P)Si(Keep(strlit "o_npr")_ ltac:(discriminate)O) (Keep(strlit "o_wit")_ ltac:(discriminate)W)Tail)as(b&done_&Rb&Run&MemLast&Gb&Sb&Np&Len&Same&Min).
assert(Globals:globals b=globals s|+ (strlit "heap_ptr",ValWord(Yac si(n2w 96))))by(rewrite Gb,Ga;exact G).
exists b,done_;split;[exact Rb|];split;[exact Run|];split;[exact MemLast|];split;[exact Globals|];split;[exact Room|];split;[exact Limit|];split;[exact Sb|];split;[exact Np|];split;[exact Len|];split;[exact Min|].
lazymatch type of Put with evaluate(_,?bound)=_=>pose proof(Ybj bound(strlit "si")si(n2w 88)ltac:(apply YaS))as Dest;destruct(Yvb _ _ _ _ Put)as(v&Read);destruct(Yyk _ _ _ _ Read)as(word& ->);destruct(YbT bound a _ _ _ _ Dest Read Put)as(_&_&Other)end.
intros addr Small;rewrite Same,Other by(intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia);lia);exact(f_equal(fun m=>m addr)Mem).
Qed.
End QaHk.
Module QaHl.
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
Import QN QT QU QaM Qbg QJ QQ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGm QaM QgI QaHM Qac QaGk Qgt Qgr QtK.
Import GasLimit.
Import QcA QaGl.
Theorem Yc3r {F} input(start s t:state 64 F)scratch np len(limit:word 64)ret:mapped start ->reached QG.entry_call start YZl s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "np")np ->Ya s(strlit "nlen")len ->w2n scratch+16<dimword 64 ->w2n np+w2n len<=w2n limit ->YaBx s np input(Y6s input)4 ->evaluate(YZl,s)=(Some(panSem.Return ret),t) ->YUG input=Y6s input+44.
Proof.
intros M Site Sc Np Len Gap Room Bytes E.
destruct(Yc1r _ _ _ _ _ _ _ _ _ Site E)as(v0&t0&V0&R0&E0&_).
pose proof(YaBy s(strlit "np")np input(Y6s input)Np Bytes)as First.
change(eval s(YaBw(strlit "np"))=Some v0)in V0;rewrite First in V0;injection V0 as<-.
destruct(Yc1r _ _ _ _ _ _ _ _ _ R0 E0)as(v1&t1&V1&R1&E1&_);destruct(Yyk _ _ _ _ V1)as(hi& ->).
destruct(Yc1r _ _ _ _ _ _ _ _ _ R1 E1)as(v2&t2&V2&R2&E2&_);destruct(Yyk _ _ _ _ V2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?en)=_=>set(b:=en)in*end.
destruct(Yhh _ _ _ _ Ybzn _ _ _ _ _ R2 E2)as(after&last&Path&At&Slots&Run).
destruct(YfS _ _ _ _ _ Path)as(pre&Cut&Data).
pose proof(proj1(path_mapped _ _ _ _ M R2))as C.
destruct(Ybzm b pre scratch(n2w(le32 input(Y6s input)))hi rq len np limit C Sc ltac:(unfold b;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]])ltac:(unfold b;apply Yat;[discriminate|apply YaS])ltac:(apply YaS)ltac:(unfold b;repeat(apply Yat;[discriminate|]);exact Len)Gap Room Cut)as(Eq&_).
apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq by(pose proof(YaBq input(Y6s input));change(le32 input(Y6s input)<18446744073709551616);lia).
change(w2n(n2w 44:word 64))with 44 in Eq;rewrite YaC0,Eq;reflexivity.
Qed.
End QaHl.
Module QaHm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaa QaM QgI QaO Qda Qly Qam QaGb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yc3s low(p:prog 64):=forall F(s t:state 64 F)pl wd ret,Ya s(strlit "pl")pl ->Ya s(strlit "nwd")wd ->w2n pl+136<dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\globals t=globals s/\ forall a,w2n a<w2n pl+low \/w2n pl+136<=w2n a ->memory t a=memory s a.
Lemma Yc3t low:Yc3s low(panLang.Return(loc "pl")).
Proof. intros F s t pl wd ret P W Fit E;rewrite evaluate_eqn in E;cbn[loc evaluate_body eval]in E;rewrite P in E;destruct(_<=?_)in E;[injection E as<- <-;auto|discriminate]. Qed.
Definition Yc3u(e:exp 64):=forall F(s:state 64 F)wd v,Ya s(strlit "nwd")wd ->eval s e=Some v ->exists w,v=Val w.
Lemma Yc3v op args:Yc3u(Op op args).
Proof. intros F s wd v W V;destruct(Yyk _ _ _ _ V)as(w& ->);eexists;reflexivity. Qed.
Lemma Yc3w:Yc3u(loc "nwd").
Proof. intros F s wd v W V;change(FLOOKUP(locals s)(strlit "nwd")=Some v)in V;rewrite W in V;injection V as<-;eexists;reflexivity. Qed.
Lemma Yc3x low off e q:low<=off<136 ->Yc3u e ->Yc3s low q ->Yc3s low(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)q).
Proof.
intros Range Scalar Tail F s t pl wd ret P W Fit E;destruct(Yc4 _ _ _ _ _ _ E)as(u&Put&Run).
destruct(Ybr _ _ _ _ Put)as(Loc&Gl);destruct(Yvb _ _ _ _ Put)as(v&V);destruct(Scalar F s wd v W V)as(x& ->).
destruct(Tail F u t pl wd ret ltac:(unfold Ya;rewrite Loc;exact P)ltac:(unfold Ya;rewrite Loc;exact W)Fit Run)as(Out&G&Keep).
split;[exact Out|];split;[congruence|];intros a Apart;rewrite Keep by exact Apart.
apply(Yac0 s u _ _ _ x(Ybj _ _ _ _ P)V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
Definition Yc3y:=match YbzJ with Seq _(Seq _(Seq _(Seq _ q)))=>q|_=>panLang.Skip end.
Theorem Yc3z:Yc3s 80 Yc3y.
Proof. repeat first[apply Yc3x;[lia|apply Yc3v|]|apply Yc3t]. Qed.
Theorem Yc40:Yc3s 48 YbzJ.
Proof. repeat first[apply Yc3x;[lia|first[apply Yc3v|apply Yc3w]|]|apply Yc3t]. Qed.
End QaHm.
Module QaHn.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHL QaHJ QaHH QaHI Qah Qaw QtQ Qog Qty Qbs.
Theorem Yc41 input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yf4 s ->evaluate(Yf4,s)=(None,t) ->exists base,Yn s base/\ let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Ya t(strlit "si")si/\memory t si=panSem.Word(Yac si(n2w 96)) /\ memory t(Yac si(n2w 96))=panSem.Word(base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros D At Run;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
destruct(Yc1g start s Yf4 M Base(Yc1Z _ _ D)eq_refl At)as(scratch&Sc&base&Hp&Low&Fit).
destruct(Yc1q start s Yf4 M Base eq_refl At)as(hp&Ptr&_&_&Align).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc1p HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(Ybs6 _ _ _ D))).
exists base;split;[exact Hp|].
exact(Yc1R input start s t base scratch M At Hp Sc Low Fit Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity) (eq_trans(Yajf _ _ _ _ At)(YamC guestAst _ s0 D))Run).
Qed.
End QaHn.
Module QaHo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qax Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QfX Qc6 QaS Qa4 Qg2 QtU Qbl QcA Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS Qac QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGj QaH3 QLW QaGx QaGo QaGu QaH4.
Definition Yc42(floor:word 64->N)(p:prog 64):=forall F(s t:state 64 F)hp ret,mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaJ(floor hp)(globals t).
Lemma Yc43 mark p target floor:prefix_target mark[]p=Some target ->call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")5)(before_mark mark p)=true ->Yc42 floor target ->Yc42 floor p.
Proof.
intros Found Clean Quot F s t hp ret M H Fit E;destruct(Yhh _ _ _ _ Found _ _ _ _ _(reached_root p s)E)as(b&last&Path&At&_&Run).
destruct(YfS _ _ _ _ _ Path)as(u&Cut&Data).
assert(Hb:Yn b hp)by(unfold Yn;rewrite<-(f_equal snd Data:globals u=globals b),(YbU _ _(YbM _ 5)_ Clean s u _(proj1 M)Cut);exact H).
pose proof(Quot F b last hp ret(path_mapped _ _ _ _ M At)Hb Fit Run)as Floor.
destruct(YsJ _ _ _ _ _ Path _ _ Run)as(v&Run2&Out);rewrite E in Run2;injection Run2 as<-;rewrite(f_equal snd Out:globals t=globals last);exact Floor.
Qed.
Definition Yc44:=match Ybzq with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Yc45:Yc42(fun hp=>w2n hp+136)YRK.
Proof.
intros F s t hp ret M H Fit E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&last&Args&Look&Call&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_payload,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yc0u en z hp val M H Fit Call)as Floor;pose proof(YI _ _ _ _ Call(M:mapped en))as Mz end.
lazymatch type of Tail with evaluate(_,?en)=_=>exact(Yqo _(Yts _)_(decoder_heap_sound _) (Seq Ybze Ybzf)eq_refl en last _ Mz Floor Tail Logic.I)end.
Qed.
Lemma Yc46:Yc42(fun hp=>w2n hp+136)Yc44.
Proof. eapply(Yc43(YfK "pl")Yc44 YRK);[reflexivity|vm_compute;reflexivity|exact Yc45]. Qed.
Definition Yc47(hp:word 64):=w2n(Yac hp(n2w 96))+136.
Lemma Yc48:Yc42 Yc47 Ybzq.
Proof.
intros F s t hp ret M H Fit E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&last&Args&Look&Call&Tail& ->).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls sh|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 96)val(proj1 M)eq_refl Call)as(p&Ptr&_&Cap& -> &_&G);pose proof(YI _ _ _ _ Call(M:mapped en))as Mz end.
change(Yn s p)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Hz:Yn z(Yac hp(n2w 96)))by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(_,?en)=_=>exact(Yc46 F en last(Yac hp(n2w 96))ret Mz Hz Cap Tail)end.
Qed.
Theorem Yc49:Yc42 Yc47(Yh guestFn_decode_stateless_input).
Proof. apply(Yc43(YfK "si")_ Ybzq);[reflexivity|vm_compute;reflexivity|exact Yc48]. Qed.
End QaHo.
Module QaHp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB Qda QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS Qac QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaGq Qa01 QaHA QaH6 QaHB QLW QaHo QaGu.
Lemma Yc4A {F}(s t:state 64 F)f args ret:evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\globals t=globals u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption||reflexivity.
Qed.
Import Qa1A.
Definition Yc4B(si:word 64):=N.max(w2n si+96) (Yc47 si).
Theorem Yc4C input(start s t:state 64 HostMemory)base ret:mapped start ->reached QG.entry_call start YRI s ->Yn s base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YRI,s)=(Some(panSem.Return ret),t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in YaJ(Yc4B si)(globals t).
Proof.
intros M R Hp Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ybzx input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(Yc4A _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
change(YaJ(Yc4B(Yac base(n2w(LENGTH input)+n2w 8)%w)) (globals last));rewrite Mem.
lazymatch type of Run with evaluate(_,?entry)=_=>pose proof(Yc49 HostMemory entry end_ _ ret(path_mapped _ _ _ _ M EndR)Hnew Limit Run)as Floor end.
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*.
destruct Floor as(hp&Ptr&Lo&Hi);exists hp;split;[exact Ptr|];split;[|exact Hi].
unfold Yc4B;apply N.max_lub;[|exact Lo].
pose proof(YaHP si 96 ltac:(change(w2n si<=2952790016)in Limit;change(dimword 64)with 18446744073709551616;lia))as Room.
unfold Yc47 in Lo;lia.
Qed.
End QaHp.
Module QaHq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaB QaS Qg2 QtU Qsg Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS Qac QaQ.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE Qa38 QaHF QaF7 QjN QkL Qsg QaHG QaHK QaHL QaHJ QaHH QaHI Qah Qaw QtQ Qog Qty Qbs QaHp QaHo QaGu.
Theorem Yc4D input(start s t:state 64 HostMemory)base ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yn s base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->YaJ(Yc4B(Yac base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros M R Hp Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaG Y8r YRI s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start YRI a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc1P(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
exact(Yc4C input start a t base ret M Ra ltac:(unfold Yn;rewrite(Yc1O s a _(proj1 Ms)Pre);exact Hp)Fit Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem Yc4E input(start s t:state 64 HostMemory)base:mapped start ->reached QG.entry_call start Yf4 s ->Yn s base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Yf4,s)=(None,t) ->YaJ(Yc4B(Yac base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros M Site Hp Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Yf4 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Ybrl L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(Yc4D input start en u base rv M At Hp Fit Al O H Dom Run)as Floor end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exact Floor.
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y7w Ya1b);[reflexivity|exact E].
Qed.
Theorem Yc4F input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yf4 s ->evaluate(Yf4,s)=(None,t) ->exists base,Yn s base/\ YaJ(Yc4B(Yac base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros D At Run;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
destruct(Yc1g start s Yf4 M Base(Yc1Z _ _ D)eq_refl At)as(scratch&Sc&base&Hp&Low&Fit).
destruct(Yc1q start s Yf4 M Base eq_refl At)as(hp&Ptr&_&_&Align).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc1p HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(Ybs6 _ _ _ D))).
exists base;split;[exact Hp|].
exact(Yc4E input start s t base M At Hp Fit Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity) (eq_trans(Yajf _ _ _ _ At)(YamC guestAst _ s0 D))Run).
Qed.
End QaHq.
Module QaHr.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaB Qc6 QaS Qfs Qg2 QtU Qpy QiP.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS QaQ QcB.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGu QaHH QaHI.
Definition Yc4G {F}(s:state 64 F):=exists scratch,FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\YaJ(w2n scratch+32)(globals s).
Lemma Yc4H:forallb(entry_ok(strlit "ssz_len_chunk")Yc1V)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yc4I {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)).
Proof. intro E;refine(Yc1Y _ guestAst s t None _ E _ _);[intros w Bad;discriminate Bad|vm_compute;reflexivity]. Qed.
Theorem Yc4J {F}(s t:state 64 F)ret:mapped s ->Yc4G s ->evaluate(Yh guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->Yc4G t.
Proof.
intros M(old&S&hp&H&Gap&Fit)E.
change(evaluate(Seq Yc1T(Seq(Ymm(strlit "ssz_len_chunk")32)(Seq(Ymm(strlit "ssz_offs")64)Yc1U)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yc1T,s))as[r a]eqn:Guard in E.
pose proof(YdJ _(Yb3 2)Yc1T eq_refl s a r(proj1 M)Guard)as Data.
destruct r as[r|]in E,Guard,Data.
{ injection E as _<-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(YI _ _ _ _ Guard M)as Ma;destruct(YaG(Ymm(strlit "ssz_len_chunk")32)_ a t ret eq_refl E)as(b&First&E1).
destruct(Ytu a b _ 32 hp(proj1 Ma)ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H)Fit eq_refl First)as(Room1&Hi1&_&G1).
pose proof(YI _ _ _ _ First Ma)as Mb.
set(tail:=Seq(Ymm(strlit "ssz_offs")64)Yc1U)in E1.
assert(Floor:YaJ(w2n hp+32)(globals b))by(exists(Yac hp(n2w 32));split;[rewrite G1,!FLOOKUP_UPDATE;reflexivity|lia]).
exists hp;split.
- rewrite(Yao _ _ Yc4H(tail,b) (proj1 Mb)eq_refl _ _ E1);change(FLOOKUP(globals b)(strlit "ssz_len_chunk")=Some(ValWord hp));rewrite G1,FLOOKUP_UPDATE;reflexivity.
- exact(Yqo _(Yts _)YPq(YbJn _)tail eq_refl b t _ Mb Floor E1 Logic.I).
Qed.
End QaHr.
Module QaHs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs QmQ Qmo QG Qlc Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qaq Qav Qad.
Import alignment.
Import QmQ Qak Qqp Qfd QaHJ QaHr.
Example length_path_checks:forallb(entry_ok(strlit "ssz_len_chunk")Yc1c)(functions guestAst)=true/\ forallb(entry_ok(strlit "ssz_len_chunk")Yc1e)(functions guestAst)=true/\ keeps_key(strlit "ssz_len_chunk")Yc1e Yc1b=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yc4K {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->decode_mark p=true ->reached QG.entry_call s p u ->Yc4G u.
Proof.
intros M Base Initial Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Yc1f YgO _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem)C)as Ca.
destruct(Yc1f YnI _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha)Ca)as Cb.
destruct(Yc1f Yn3 _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)as Cc.
destruct(Yc1f Yc1a Yc1b c u p Cc eq_refl Mark T3)as(d&SSZ&T4).
destruct workspace_path_checks as(_&_&_&_&Ex&NoInit&Marks&Pure);destruct length_path_checks as(Pre&Post&PostSafe).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0))).
{ pose proof(Yao _ _ Pre(Yn3,b)Cb eq_refl _ _ Sponge)as Z3.
pose proof(Yao _ _ Pre(YnI,a)Ca eq_refl _ _ Sha)as Z2.
pose proof(Yao _ _ Pre(YgO,entry)C eq_refl _ _ Mem)as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(Ybxj entry a b c M Base Mem Sha Sponge)as(hp&Hp&Lo&Hi).
assert(Old:Yc4G c)by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n Yy);change(2701132496<=w2n hp)in Lo;lia]]).
destruct(YbP _ _ _ _ _ SSZ Logic.I)as(vs2&pc&ls2&sh2&rv&z&Args2&Look&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_init")=Some([],(Yh guestFn_ssz_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cc Fn Look)as ->.
assert(Mc:mapped c)by(exact(YI _ _ _ _ Sponge(YI _ _ _ _ Sha(YI _ _ _ _ Mem M)))).
destruct(Yc4J(set_locals ls2(dec_clock c))z rv Mc Old Run)as(scratch&Sc&Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc)as Cz.
set(d:=set_locals(locals c)z)in T4.
exists scratch;split;[rewrite(proj2(Yaf _ _ Post Yc1b d p u Cz PostSafe T4));exact Sc|].
refine(Yom Yc1b d(w2n scratch+32)Cz _ decode_mark Ex Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)Yc1b d q y Cz NoInit Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
End QaHs.
Module QaHt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qre Qbe QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qpy QaA QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Qfe QaY Qix QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp Qfe.
Import alignment.
Definition Yc4L(len:exp 64):prog 64:=Seq(discard "memzero"[loc "out";panLang.Const(n2w 32)]) (Seq(discard "memcpy"[loc "out";loc "p";len])(panLang.Return(panLang.Const(n2w 0)))).
Lemma Yc4M {F}(s t:state 64 F)len n dst ret:code s=Yi ->Ya s(strlit "out")dst ->n<=32 ->w2n dst+32<=dimword 64 -> (forall u:state 64 F,locals u=locals s ->eval u len=Some(ValWord(n2w n))) ->evaluate(Yc4L len,s)=(Some(panSem.Return ret),t) ->Yeh s t(w2n dst)32.
Proof.
intros C Out Small Fit Len E;unfold Yc4L in E.
destruct(YaG(discard "memzero"[loc "out";panLang.Const(n2w 32)])_ _ _ _ eq_refl E)as(u&Clear&Tail).
destruct(YaG(discard "memcpy"[loc "out";loc "p";len])_ _ _ _ eq_refl Tail)as(z&Copy&Ret).
rewrite(Yqg _ _ _ Ret).
destruct(YRw s u(loc "out") (panLang.Const(n2w 32))dst 32 C Out eq_refl ltac:(vm_compute;reflexivity)Fit Clear)as(L&_&W).
assert(O:Ya u(strlit "out")dst)by(unfold Ya;rewrite L;exact Out).
pose proof(Qfe.copy_call_range u z(loc "out") (loc "p")len dst n(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)O(Len u L)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as W2.
intros a Sep;change(memory z a=memory s a);rewrite(W2 a)by lia;exact(W a Sep).
Qed.
Theorem Yc4N {F}(s t:state 64 F)dst ret:code s=Yi ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_htr_u64_at,s)=(Some(panSem.Return ret),t) ->Yeh s t(w2n dst)32.
Proof. intros C O Fit E;exact(Yc4M s t(panLang.Const(n2w 8))8 dst ret C O ltac:(lia)Fit(fun _ _=>eq_refl)E). Qed.
End QaHt.
Module QaHu.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qaa Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaZ Qaa QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp Qs5.
Import alignment.
Fixpoint byte_output_check key width(p:prog 64):bool:=match p with|Dec k _ _ b=>bool_decide(k<>key) &&byte_output_check key width b|Assign Local k _=>bool_decide(k<>key) |Seq a b=>byte_output_check key width a&&byte_output_check key width b|StoreByte a _=>match YAp key a with Some off=>off<? width|None=>false end|panLang.Return _=>true|_=>false end.
Lemma Yc4O {F} key width p:byte_output_check key width p=true ->forall(s t:state 64 F)out r a,Ya s key out ->w2n out+width<=dimword 64 -> (w2n a+8<=w2n out \/w2n out+width<=w2n a) ->evaluate(p,s)=(r,t) ->memory t a=memory s a/\(r=None ->Ya t key out).
Proof.
induction p;cbn[byte_output_check];intro Ch;try discriminate Ch;intros st t out r a K Room Sep E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- apply andb_true_iff in Ch as(D&Ch);apply bool_decide_spec in D.
destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;auto];destruct(bool_decide _)eqn:Sh;[|injection E as<- <-;auto].
destruct(evaluate(p,_))as[o u]eqn:Run;injection E as<- <-.
assert(B:Ya(set_var m val st)key out)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact K).
destruct(IHp Ch _ _ out o a B Room Sep Run)as(M&W).
split;[exact M|intro Normal;specialize(W Normal);change(FLOOKUP(res_var(locals u)(m,FLOOKUP(locals st)m))key=Some(ValWord out));rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence||exact W].
- destruct v;try discriminate Ch;apply bool_decide_spec in Ch.
destruct(eval st e)as[val|];[destruct(is_valid_value _ _ _ _)|];injection E as<- <-;split;try reflexivity;try solve[auto];intro Done.
unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact K.
- destruct(YAp key e)as[off|]eqn:A;[|discriminate Ch];apply N.ltb_lt in Ch.
rewrite(YaeY _ _ _ _ _ A K)in E;destruct(eval st e0)as[[[w]| | ]|];try solve[injection E as<- <-;auto].
cbn[ValWord]in E;unfold mem_store_byte in E;destruct(memory st(byte_align _));destruct(classical_dec _);injection E as<- <-;split;try solve[auto];try reflexivity.
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|];[|reflexivity].
exfalso;subst a;unfold byte_align in Sep;rewrite w2n_align,Yq in Sep by lia;change((w2n out+off)/8*8+8<=w2n out \/w2n out+width<=(w2n out+off)/8*8)in Sep;lia.
- apply andb_true_iff in Ch as(A&B);destruct(evaluate(p1,st))as[o u]eqn:P.
destruct(IHp1 A _ _ _ o a K Room Sep P)as(M&W);destruct o;[injection E as<- <-;auto|].
destruct(IHp2 B _ _ _ r a(W eq_refl)Room Sep E)as(N&H);split;[congruence|exact H].
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;split;try reflexivity;congruence.
Qed.
Example sha_pair_output_check:byte_output_check(strlit "out")32(Yh guestFn_sha256_pair)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc4P {F}(s t:state 64 F)out r:Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_sha256_pair,s)=(r,t) ->Yeh s t(w2n out)32.
Proof. intros O Room E a Sep;exact(proj1(Yc4O _ _ _ sha_pair_output_check s t out r a O Room Sep E)). Qed.
End QaHu.
Module QaHv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qsg Qpy QaA QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaY QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF Qsg QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp.
Import alignment.
Import QaHt QaHu.
Definition chunk_guard:=Cmp NotLower(panLang.Const(n2w 32))(loc "n").
Definition Yc4Q:=match Yh guestFn_htr_bytes_vector with Seq _ q=>q|_=>panLang.Skip end.
Lemma Yc4R {F}(s t:state 64 F)n out ret:code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=32 ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_htr_bytes_vector,s)=(Some(panSem.Return ret),t) ->Yeh s t(w2n out)32.
Proof.
intros C O Nw Small Room E.
change(evaluate(Seq(If chunk_guard(Yc4L(loc "n"))panLang.Skip)Yc4Q,s)=(Some(panSem.Return ret),t))in E.
assert(Test:eval s chunk_guard=Some(ValWord(n2w 1))).
{ cbn[chunk_guard eval loc];rewrite Nw;cbn[ValWord word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 32:word 64))with 32;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
assert(B:(32<? n)=false)by(apply N.ltb_ge;lia);rewrite B;reflexivity. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite Test in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(evaluate(Yc4L(loc "n"),s))as[[r|]u]eqn:P;[injection E as -> <-|exfalso;exact(Y7w(Yc4L(loc "n"))eq_refl s u P)].
refine(Yc4M s u(loc "n")n out ret C O Small Room _ P).
intros x L;change(Ya x(strlit "n")(n2w n));unfold Ya;rewrite L;exact Nw.
Qed.
Lemma Yc4S {F}(s t:state 64 F)lhs rhs dst out:code s=Yi ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->evaluate(discard "sha256_pair"[lhs;rhs;dst],s)=(None,t) ->Yeh s t(w2n out)32.
Proof.
intros C O Room E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O in Args;destruct(eval s lhs), (eval s rhs);try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "sha256_pair")=Some([(strlit "input_a",One);(strlit "input_b",One);(strlit "out",One)],(Yh guestFn_sha256_pair,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>refine(Yc4P st z out _ _ Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QaHv.
Module QaHw.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qaa Qbe QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qpy QaA QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Qaa QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp.
Import alignment.
Import asm.
Import QaHt QaHu.
Definition Yc4T f dst value:prog 64:=panLang.Call(Some(None,None))f[dst;value].
Definition Yc4U(key:mlstring)(width:N)(p:prog 64):=forall F(s t:state 64 F)dst ret,code s=Yi ->Ya s key dst ->w2n dst+width<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Yeh s t(w2n dst)width.
Lemma Yc4V f key param width body:FLOOKUP Yi f=Some([(key,One);(param,One)],(body,One)) ->key<>param ->Yc4U key width body ->forall F(s t:state 64 F)dst value base,code s=Yi ->eval s dst=Some(ValWord base) ->w2n base+width<=dimword 64 ->evaluate(Yc4T f dst value,s)=(None,t) ->locals t=locals s/\Yeh s t(w2n base)width.
Proof.
intros Fn Dist Writer F s t dst value base C D Room E.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&ret&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value);[injection Args as<-|discriminate Args].
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split;[reflexivity|];lazymatch type of Run with evaluate(_,?en)=_=>refine(Writer F en z base ret C _ Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn[List.rev List.app ALOOKUP];destruct(decide _);[congruence|];destruct(decide _);congruence.
Qed.
Lemma Yc4W:Yc4U(strlit "p")4(Yh guestFn_st_le32).
Proof.
intros F s t base ret C D Room E a Sep;apply(proj1(Yc4O(strlit "p")4(Yh guestFn_st_le32)ltac:(vm_compute;reflexivity)s t base _ a D Room Sep E)).
Qed.
Definition Yc4X dst value:=Yc4T(strlit "st_le32")dst value.
Example little_word_decl:FLOOKUP Yi(strlit "st_le32")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_le32,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yc4Y:Yc4U(strlit "p")8(Yh guestFn_st_le64).
Proof.
intros F s t base ret C D Room E.
lazymatch type of E with evaluate(_,s)=_=>change(evaluate(Seq(Yc4X(loc "p")(loc "v")) (Seq(Yc4X(increment(strlit "p")(n2w 4))(panLang.Shift ast.Lsr(loc "v")(panLang.Const(n2w 32)))) (panLang.Return(panLang.Const(n2w 0)))),s)=(Some(panSem.Return ret),t))in E end.
destruct(YaG(Yc4X _ _)_ _ _ _ eq_refl E)as(u&Lo&Tail).
destruct(YaG(Yc4X _ _)_ _ _ _ eq_refl Tail)as(z&Hi&Ret).
pose proof(Yc4V _ _ _ _ _ little_word_decl ltac:(discriminate)Yc4W)as W.
destruct(W F s u(loc "p")_ base C D ltac:(lia)Lo)as(L&Low).
assert(P:Ya u(strlit "p")base)by(unfold Ya;rewrite L;exact D).
assert(Plus:w2n(base+n2w 4)%w=w2n base+4)by(apply Yq;lia).
destruct(W F u z(increment(strlit "p")(n2w 4))_(base+n2w 4)%w(eq_trans(evaluate_code_invariant _ _ _ _ Lo)C) (Ybj _ _ _ _ P)ltac:(rewrite Plus;lia)Hi)as(_&High).
rewrite(Yqg _ _ _ Ret);intros a Sep;change(memory z a=memory s a);rewrite(High a)by(rewrite Plus;lia);apply Low;lia.
Qed.
End QaHw.
Module QaHx.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qre Qbe QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qpy QaA QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaY QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp.
Import alignment.
Import QaHt QaHu QaHv QaHw.
Definition Yc4Z:exp 64:=Var Global(strlit "ssz_len_chunk").
Definition clear_length:=YHF Yc4Z(panLang.Const(n2w 32)).
Definition store_length:=Yc4T(strlit "st_le64")Yc4Z(loc "len").
Definition Yc4a:=discard "sha256_pair"[loc "root";Yc4Z;loc "out"].
Theorem Yc4b {F}(s t:state 64 F)scratch out ret:code s=Yi ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->Ya s(strlit "out")out ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_mix_in_length,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) -> (w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C Sc O Fit Room E;change(evaluate(Seq clear_length(Seq store_length(Seq Yc4a(panLang.Return(panLang.Const(n2w 0))))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaG clear_length _ _ _ _ eq_refl E)as(u&Clear&Tail).
destruct(YaG store_length _ _ _ _ eq_refl Tail)as(v&Store&Last).
destruct(YaG Yc4a _ _ _ _ eq_refl Last)as(z&Hash&Ret).
destruct(YRw s u Yc4Z(panLang.Const(n2w 32))scratch 32 C Sc eq_refl ltac:(vm_compute;reflexivity)Fit Clear)as(Lu&Gu&Wu).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)as Cu.
assert(Fn:FLOOKUP Yi(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_le64,One)))by(vm_compute;reflexivity).
assert(Su:eval u Yc4Z=Some(ValWord scratch))by(change(FLOOKUP(globals u)(strlit "ssz_len_chunk")=Some(ValWord scratch));rewrite Gu;exact Sc).
destruct(Yc4V _ _ _ _ _ Fn ltac:(discriminate)Yc4Y F u v Yc4Z(loc "len")scratch Cu Su ltac:(lia)Store)as(Lv&Wv).
assert(Ov:Ya v(strlit "out")out)by(unfold Ya;rewrite Lv,Lu;exact O).
pose proof(Yc4S v z(loc "root")Yc4Z(loc "out")out(eq_trans(evaluate_code_invariant _ _ _ _ Store)Cu)Ov Room Hash)as Wz.
rewrite(Yqg _ _ _ Ret);intros a S D;change(memory z a=memory s a);rewrite(Wz a D),(Wv a)by lia;exact(Wu a S).
Qed.
End QaHx.
Module QaHy.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qaa Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QaA QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qd0 Qf0 QhC QaQ QaY QaZ Qaa QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import QhC Qaa Q3a Q2t Qd0 Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp.
Import alignment.
Import QaHt QaHu QaHv QaFF.
Lemma Yc4c {F}(P:state 64 F->Prop)g body:ordinary_with_bytes body=true -> (forall s t w,P s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->evaluate(body,dec_clock s)=(None,t) ->P t) ->forall s t,P s ->evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Safe Step s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t Inv E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Inv].
assert(Nz:w<>n2w 0)by(intro Eq;subst;discriminate On).
destruct(clock s=?0)eqn:T;[discriminate E|apply N.eqb_neq in T].
destruct(evaluate(body,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfU body Safe _ _ _ B)as Bad;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as Time;change(clock u<=clock s-1)in Time.
exact(IH(clock u)ltac:(lia)u eq_refl t(Step s u w Inv G Nz B)E).
Qed.
Definition Yc4d k:=indexed_address(strlit "buf")(strlit "j")k.
Definition Yc4e:=Op Add[loc "buf";Panop Mul[loc "j";panLang.Const(n2w 64)];panLang.Const(n2w 32)].
Definition Yc4f:=discard "sha256_pair"[Yc4d 64;Yc4e;Yc4d 32].
Definition Yc4g:prog 64:=Assign Local(strlit "j")(increment(strlit "j")(n2w 1)).
Definition Yc4h:=While(Cmp Less(loc "j")(loc "half"))(Seq Yc4f Yc4g).
Theorem Yc4i {F}(s t:state 64 F)buf half size:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "j")(n2w 0) ->Ya s(strlit "half")(n2w half) ->half<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(Yc4h,s)=(None,t) ->Yeh s t(w2n buf)(size*32).
Proof.
intros C Buf J Half Small Cap Room E a Sep.
set(P:=fun u:state 64 F=>code u=Yi/\Ya u(strlit "buf")buf/\Ya u(strlit "half")(n2w half) /\ memory u a=memory s a/\exists i,i<=half/\Ya u(strlit "j")(n2w i)).
assert(Init:P s)by(unfold P;split;[exact C|];split;[exact Buf|];split;[exact Half|];split;[reflexivity|exists 0;split;[lia|exact J]]).
assert(R:P t).
{ refine(Yc4c P(Cmp Less(loc "j")(loc "half")) (Seq Yc4f Yc4g)eq_refl _ s t Init E).
intros st u w(Code&B&H&Cell&i&I&Ji)G Nz Step.
assert(Bi:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia]).
assert(Bh:w2n(n2w half:word 64)=half)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia]).
pose proof(Ybsa st _ _ _ _ _ Ji H ltac:(rewrite Bi;change(INT_MIN 64)with 9223372036854775808;change(2^58)with 288230376151711744 in Cap;lia)ltac:(rewrite Bh;change(INT_MIN 64)with 9223372036854775808;change(2^58)with 288230376151711744 in Cap;lia)G Nz)as Less;rewrite Bi,Bh in Less.
destruct(Ya5 _ _ _ _ Step)as(z&Hash&Inc).
assert(D:eval(dec_clock st)(Yc4d 32)=Some(ValWord(buf+n2w(i*32))%w)).
{ unfold Yc4d;rewrite(Yvy(dec_clock st)_ _ _ _ 32 B Ji);unfold Yg1;rewrite word_mul_n2w;reflexivity. }
assert(Offset:w2n(buf+n2w(i*32))%w=w2n buf+i*32)by(apply Yq;lia).
pose proof(Yc4S(dec_clock st)z _ _ _ _ Code D ltac:(rewrite Offset;lia)Hash)as W.
destruct(YbP _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&sh&ret&mid&Args&Look&Run&_&Eq).
assert(L:locals z=locals st)by(rewrite Eq;reflexivity).
assert(Jz:Ya z(strlit "j")(n2w i))by(unfold Ya;rewrite L;exact Ji).
rewrite evaluate_eqn in Inc;cbn[Yc4g evaluate_body]in Inc;rewrite(Ybj z _ _(n2w 1)Jz),word_add_n2w in Inc.
destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-|discriminate Inc].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code)|];split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact B|].
split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact H|].
split;[exact(eq_trans(W a ltac:(rewrite Offset;lia))Cell)|exists(i+1);split;[lia|unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]. }
exact(proj1(proj2(proj2(proj2 R)))).
Qed.
End QaHy.
Module QaHz.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QaN Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy Qbg QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaZ QU.
Import asm.
Import QaC QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp.
Import alignment.
Import QaHt QaHu QaHv QaHy.
Definition Yc4j:exp 64:=panLang.Shift ast.Lsr(loc "cur")(panLang.Const(n2w 1)).
Definition Yc4k:prog 64:=Assign Local(strlit "cur")(loc "half").
Definition Yc4l:=Dec(strlit "half")One Yc4j(Dec(strlit "j")One(panLang.Const(n2w 0))(Seq Yc4h Yc4k)).
Definition Yc4m:=While(Cmp Less(panLang.Const(n2w 1))(loc "cur"))Yc4l.
Lemma Yc4n {F}(s:state 64 F)n:Ya s(strlit "cur")(n2w n) ->n<dimword 64 ->eval s Yc4j=Some(ValWord(n2w(n/2))).
Proof.
intros Nw Small;cbn[Yc4j eval loc];rewrite Nw.
change(Some(ValWord(word_lsr(n2w n:word 64)1))=Some(ValWord(n2w(n/2)))).
rewrite word_lsr_n2w_div,w2n_n2w,N.mod_small by exact Small;reflexivity.
Qed.
Lemma Yc4o {F}(s t:state 64 F)buf n size:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "cur")(n2w n) ->n<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(Yc4l,s)=(None,t) ->Ya t(strlit "cur")(n2w(n/2)) /\Yeh s t(w2n buf)(size*32).
Proof.
intros C Buf Nw Small Cap Room E;destruct(Yd3 _ _ _ _ _ _ E)as(val&fin&V&Body& ->).
rewrite(Yc4n s n Nw ltac:(change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia))in V;injection V as<-.
destruct(Yd3 _ _ _ _ _ _ Body)as(val&z& [= <-] &SeqRun& ->).
destruct(Ya5 _ _ _ _ SeqRun)as(mid&Inner&Inc).
lazymatch type of Inner with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Half:Ya b(strlit "half")(n2w(n/2)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(B:Ya b(strlit "buf")buf)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf).
assert(J:Ya b(strlit "j")(n2w 0))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yc4i b mid buf(n/2)size C B J Half ltac:(lia)Cap Room Inner)as Mem.
assert(Hm:Ya mid(strlit "half")(n2w(n/2)))by(unfold Ya;rewrite(Ybg(strlit "half")Yc4h eq_refl _ _ _ Inner Logic.I);exact Half).
rewrite evaluate_eqn in Inc;cbn[Yc4k evaluate_body eval loc]in Inc;rewrite Hm in Inc;destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-|discriminate Inc].
split;[apply YcJ;[discriminate|];apply YcJ;[discriminate|];apply YaS|exact Mem].
Qed.
Theorem Yc4p {F}(s t:state 64 F)buf n size:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "cur")(n2w n) ->n<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(Yc4m,s)=(None,t) ->Yeh s t(w2n buf)(size*32).
Proof.
intros C Buf Nw Small Cap Room E a Sep.
set(P:=fun x:state 64 F=>code x=Yi/\Ya x(strlit "buf")buf/\ memory x a=memory s a/\ exists i,i<=size/\Ya x(strlit "cur")(n2w i)).
assert(Init:P s)by(unfold P;repeat split;try assumption;exists n;auto).
assert(End:P t).
{ refine(Yc4c P _ Yc4l eq_refl _ s t Init E).
intros x z w(Code&B&Mem&i&I&Curr)_ _ Run.
destruct(Yc4o(dec_clock x)z buf i size Code B Curr I Cap Room Run)as(K&W).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)|].
split;[unfold Ya;rewrite(Ybg(strlit "buf")Yc4l eq_refl _ _ _ Run Logic.I);exact B|].
split;[exact(eq_trans(W a Sep)Mem)|exists(i/2);split;[lia|exact K]]. }
exact(proj1(proj2(proj2 End))).
Qed.
End QaHz.
Module QaI0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QaN Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qpy QaA QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qd0 Qf0 QaQ Qfe QaY QaZ Qix QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Qd0 Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp Qfe.
Import alignment.
Import QaHt QaHu QaHv QaHy.
Definition Yc4q:exp 64:=Op Add[Var Global(strlit "zero_hashes");Panop Mul[loc "d";panLang.Const(n2w 32)]].
Definition Yc4r:=discard "sha256_pair"[loc "buf";Yc4q;loc "buf"].
Definition Yc4s:prog 64:=Assign Local(strlit "d")(increment(strlit "d")(n2w 1)).
Definition extend_loop:=While(Cmp Less(loc "d")(loc "target"))(Seq Yc4r Yc4s).
Lemma Yc4t {F}(s t:state 64 F)buf:code s=Yi ->Ya s(strlit "buf")buf ->w2n buf+32<=dimword 64 ->evaluate(extend_loop,s)=(None,t) ->Yeh s t(w2n buf)32.
Proof.
intros C Buf Fit E a Sep;set(P:=fun x:state 64 F=>code x=Yi/\Ya x(strlit "buf")buf/\memory x a=memory s a).
assert(R:P t).
{ refine(Yc4c P _(Seq Yc4r Yc4s)eq_refl _ s t(conj C(conj Buf eq_refl))E).
intros x u w(Code&B&M)_ _ Run;destruct(Ya5 _ _ _ _ Run)as(z&Hash&D).
pose proof(Yc4S(dec_clock x)z(loc "buf")Yc4q(loc "buf")buf Code B Fit Hash)as W.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)|].
split;[unfold Ya;rewrite(Ybg(strlit "buf") (Seq Yc4r Yc4s)eq_refl _ _ _ Run Logic.I);exact B|].
rewrite evaluate_eqn in D;cbn[Yc4s evaluate_body]in D;destruct(eval z _);[destruct(is_valid_value _ _ _ _)|];try discriminate D;injection D as<-.
exact(eq_trans(W a Sep)M). }
exact(proj2(proj2 R)).
Qed.
Definition Yc4u:=discard "memcpy"[loc "out";loc "buf";panLang.Const(n2w 32)].
Definition Yc4v:=discard "heap_release"[loc "mark"].
Definition Yc4w:=Seq extend_loop(Seq Yc4u(Seq Yc4v(panLang.Return(panLang.Const(n2w 0))))).
Theorem Yc4x {F}(s t:state 64 F)buf out ret:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "out")out ->w2n buf+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yc4w,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n buf \/w2n buf+32<=w2n a) -> (w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B O Fit Room E;destruct(YdO extend_loop _ _ _ _(fun x z v X=>YfU extend_loop eq_refl x z _ X)E)as(u&Loop&Body).
destruct(YaG Yc4u _ _ _ _ eq_refl Body)as(v&Copy&Rest).
destruct(YaG Yc4v _ _ _ _ eq_refl Rest)as(z&Rel&R).
pose proof(Yc4t s u buf C B Fit Loop)as W.
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite(Ybg(strlit "out")extend_loop eq_refl _ _ _ Loop Logic.I);exact O).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)as Cu.
pose proof(Qfe.copy_call_range u v(loc "out")(loc "buf")(panLang.Const(n2w 32))out 32 Cu Ou eq_refl ltac:(vm_compute;reflexivity)Room Copy)as V.
destruct(YbP _ _ _ _ _ Rel Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu)in L;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn L)as ->.
destruct(YaG(Assign Global(strlit "heap_ptr")(loc "m"))_ _ _ _ eq_refl Run)as(last&StorePtr&End).
rewrite(Yqg _ _ _ End)in R;rewrite(Yqg _ _ _ R).
rewrite evaluate_eqn in StorePtr;cbn[evaluate_body]in StorePtr;destruct(eval _ _)in StorePtr;[destruct(is_valid_value _ _ _ _)in StorePtr|];try discriminate StorePtr;injection StorePtr as<-.
intros a S D;change(memory v a=memory s a);rewrite(V a D);exact(W a S).
Qed.
End QaI0.
Module QaI1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qax Qa7 Qad Qre Qaa Qbe QbX.
Import Parameters.
Import lemmas.
Import QaB Qa1 Qg2 QtU Qpy QaA QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Qfe QaY Qix Qaa QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Qaa Q3a Q2t Q5i Qa1 QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp Qfe.
Import alignment.
Import QaHt QaHu QmU.
Definition Yc4y:exp 64:=panLang.Shift ast.Lsr(increment(strlit "n")(n2w 31))(panLang.Const(n2w 5)).
Definition Yc4z:exp 64:=Panop Mul[loc "count";panLang.Const(n2w 32)].
Definition Yc50:=discard "memcpy"[loc "buf";loc "p";loc "n"].
Definition Yc51:=YHF(Op Add[loc "buf";loc "n"])(Op Sub[Yc4z;loc "n"]).
Definition Yc52:prog 64:=panLang.Return(panLang.RStruct[loc "buf";loc "count"]).
Lemma Yc53 {F}(s:state 64 F)n:Ya s(strlit "n")(n2w n) ->n+31<dimword 64 ->eval s Yc4y=Some(ValWord(n2w((n+31)/32))).
Proof.
intros Nw Fit;cbn[Yc4y eval increment extra.OPT_MMAP];rewrite Nw.
change(Some(ValWord(word_lsr((n2w n:word 64)+n2w 31)%w 5))=Some(ValWord(n2w((n+31)/32)))).
rewrite word_add_n2w,word_lsr_n2w_div,w2n_n2w,N.mod_small by lia;reflexivity.
Qed.
Lemma Yc54 {F}(s:state 64 F)count:Ya s(strlit "count")(n2w count) ->eval s Yc4z=Some(ValWord(n2w(count*32))).
Proof. intro Count;cbn[Yc4z eval loc extra.OPT_MMAP];rewrite Count;change(Some(ValWord((n2w count:word 64)*n2w 32)%w)=Some(ValWord(n2w(count*32))));rewrite word_mul_n2w;reflexivity. Qed.
Definition Yc55:=Seq Yc50(Seq Yc51 Yc52).
Lemma Yc56 {F}(s t:state 64 F)buf n count ret:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "count")(n2w count) ->n<=count*32 ->count*32+32<dimword 64 ->w2n buf+count*32<dimword 64 ->evaluate(Yc55,s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord buf;ValWord(n2w count)] /\Yeh s t(w2n buf)(count*32).
Proof.
intros C Buf Nw Count Low Fit Room E;destruct(YaG Yc50 _ _ _ _ eq_refl E)as(u&Copy&Rest).
destruct(YaG Yc51 _ _ _ _ eq_refl Rest)as(z&Pad&R).
pose proof(Qfe.copy_call_range s u(loc "buf")(loc "p")(loc "n")buf n C Buf Nw ltac:(lia)ltac:(lia)Copy)as W.
destruct(YbP _ _ _ _ _ Copy Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Run&_&Eq).
assert(L:locals u=locals s)by(rewrite Eq;reflexivity).
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite L;exact Buf).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold Ya;rewrite L;exact Nw).
assert(Ku:Ya u(strlit "count")(n2w count))by(unfold Ya;rewrite L;exact Count).
assert(Addr:eval u(Op Add[loc "buf";loc "n"])=Some(ValWord(buf+n2w n)%w))by(exact(Y4R u "buf" "n" buf(n2w n)Bu Nu)).
assert(Size:eval u(Op Sub[Yc4z;loc "n"])=Some(ValWord(n2w(count*32-n)))).
{ cbn[eval extra.OPT_MMAP loc];rewrite(Yc54 u count Ku),Nu;rewrite n2w_sub by exact Low;reflexivity. }
assert(End:w2n(buf+n2w n)%w=w2n buf+n)by(apply Yq;lia).
destruct(YRw u z _ _(buf+n2w n)%w(count*32-n) (eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)Addr Size ltac:(lia)ltac:(rewrite End;lia)Pad)as(Lz&_&P).
assert(Bz:Ya z(strlit "buf")buf)by(unfold Ya;rewrite Lz;exact Bu).
assert(Kz:Ya z(strlit "count")(n2w count))by(unfold Ya;rewrite Lz;exact Ku).
rewrite evaluate_eqn in R;cbn[Yc52 evaluate_body eval loc extra.OPT_MMAP]in R;rewrite Bz,Kz in R.
injection R as<- <-.
split;[reflexivity|];intros a Sep;change(memory z a=memory s a);rewrite(P a)by(rewrite End;lia);apply W;lia.
Qed.
Theorem Yc57 {F}(s t:state 64 F)hp n ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")(n2w n) ->n+63<dimword 64 ->evaluate(Yh guestFn_pack_bytes,s)=(Some(panSem.Return ret),t) ->let count:=(n+31)/32 in ret=panSem.RStruct[ValWord hp;ValWord(n2w count)] /\ w2n hp+count*32<=w2n(Yac hp(n2w(count*32))) /\w2n(Yac hp(n2w(count*32)))<=w2n Yy/\ Yeh s t(w2n hp)(count*32).
Proof.
intros C H Fit Nw Small E;set(count:=(n+31)/32);cbv zeta;fold count.
change(evaluate(Dec(strlit "count")One Yc4y(DecCall(strlit "buf")One(strlit "alloc")[Yc4z]Yc55),s)=(Some(panSem.Return ret),t))in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&V&Body& ->).
rewrite(Yc53 s n Nw ltac:(lia))in V;injection V as<-;fold count in Body|-*.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Count:Ya b(strlit "count")(n2w count))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&z&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Yc54 b count Count)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(C:code b=Yi),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w(count*32))val C eq_refl Call)as(p&Hp&Room&Ceiling& -> &Mem&_)end.
change(Yn s p)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Round:n<=count*32<=n+31)by(unfold count;lia).
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x)in*end.
assert(Bu:Ya u(strlit "buf")hp)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nw).
assert(Ku:Ya u(strlit "count")(n2w count))by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt(Yac hp(n2w(count*32))))as Limit.
destruct(Yc56 u last hp n count ret(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Bu Nu Ku ltac:(lia)ltac:(lia)ltac:(lia)Tail)as(R&W).
split;[exact R|];split;[exact Room|];split;[exact Ceiling|];intros a Sep;change(memory last a=memory s a);rewrite(W a Sep);exact(f_equal(fun m=>m a)Mem).
Qed.
End QaI1.
Module QaI2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QaN Qa2 Qa7 Qre Qaa Qbe QbX.
Import Parameters.
Import lemmas.
Import QaB Qa1 Qg2 QtU Qpy QaA QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qd0 Qf0 QhC QaQ Qfe QaY Qix Qaa QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import QhC Qaa Q3a Q2t Qd0 Q5i Qa1 QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp Qfe.
Import alignment.
Import QaHt QaHu QaHv QaHy QaHz QaI0 QaI1.
Definition Yc58:=Dec(strlit "d")One(loc "dn")Yc4w.
Definition Yc59:=Dec(strlit "cur")One(loc "size")(Seq Yc4m Yc58).
Lemma Yc5A {F}(s t:state 64 F)buf out size ret:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "size")(n2w size) ->Ya s(strlit "out")out ->1<=size<=2^58 ->w2n buf+size*32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yc59,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n buf \/w2n buf+size*32<=w2n a) -> (w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B Sz O Cap Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&fin&Val&Both& ->).
change(FLOOKUP(locals s)(strlit "size")=Some val)in Val;unfold Ya in Sz;rewrite Sz in Val;injection Val as<-.
destruct(YdO Yc4m _ _ _ _(fun x z v X=>YfU Yc4m eq_refl x z _ X)Both)as(u&Loop&Finish).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Bb:Ya b(strlit "buf")buf)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B).
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(Cur:Ya b(strlit "cur")(n2w size))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yc4p b u buf size size C Bb Cur ltac:(lia)ltac:(lia)Fit Loop)as W.
destruct(returned_decl _ _ _ _ _ _ _ Finish)as(depth&z&_&Tail& ->).
lazymatch type of Tail with evaluate(_,?x)=_=>set(e:=x)in*end.
assert(Be:Ya e(strlit "buf")buf)by(unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Ybg(strlit "buf")Yc4m eq_refl _ _ _ Loop Logic.I);exact Bb).
assert(Oe:Ya e(strlit "out")out)by(unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Ybg(strlit "out")Yc4m eq_refl _ _ _ Loop Logic.I);exact Ob).
pose proof(Yc4x e z buf out ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)Be Oe ltac:(lia)Room Tail)as Done.
intros a S D;change(memory z a=memory s a);exact(eq_trans(Done a ltac:(lia)D)(W a S)).
Qed.
Definition Yc5B(x:exp 64):=Panop Mul[x;panLang.Const(n2w 32)].
Lemma Yc5C {F}(s:state 64 F)x n:eval s x=Some(ValWord(n2w n)) ->eval s(Yc5B x)=Some(ValWord(n2w(n*32))).
Proof. intro X;cbn[Yc5B eval extra.OPT_MMAP];rewrite X;change(Some(ValWord((n2w n:word 64)*n2w 32)%w)=Some(ValWord(n2w(n*32))));rewrite word_mul_n2w;reflexivity. Qed.
Definition Yc5D:=discard "memcpy"[loc "buf";loc "p";Yc5B(loc "n")].
Definition zero_tail:=YHF(Op Add[loc "buf";Yc5B(loc "n")])(Yc5B(Op Sub[loc "size";loc "n"])).
Definition Yc5E:=Seq Yc5D(Seq zero_tail Yc59).
Lemma Yc5F {F}(s t:state 64 F)buf out n size ret:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "size")(n2w size) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->1<=size<=2^58 ->n<=size ->w2n buf+size*32<dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yc5E,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n buf \/w2n buf+size*32<=w2n a) -> (w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B Sz Nw O Cap Small Fit Room E;destruct(YaG Yc5D _ _ _ _ eq_refl E)as(u&Copy&Rest).
destruct(YaG zero_tail _ _ _ _ eq_refl Rest)as(z&Clear&Tail).
assert(Width:size*32+32<dimword 64)by(change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia).
pose proof(Qfe.copy_call_range s u(loc "buf")(loc "p")(Yc5B(loc "n"))buf(n*32)C B(Yc5C s(loc "n")n Nw)ltac:(lia)ltac:(lia)Copy)as W.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)as Cu.
destruct(YbP _ _ _ _ _ Copy Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&Run&_&Eq).
assert(Lu:locals u=locals s)by(rewrite Eq;reflexivity).
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite Lu;exact B).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold Ya;rewrite Lu;exact Nw).
assert(Su:Ya u(strlit "size")(n2w size))by(unfold Ya;rewrite Lu;exact Sz).
assert(A:eval u(Op Add[loc "buf";Yc5B(loc "n")])=Some(ValWord(buf+n2w(n*32))%w)).
{ change(eval u(indexed_address(strlit "buf")(strlit "n")32)=Some(ValWord(buf+n2w(n*32))%w));rewrite(Yvy u _ _ _ _ 32 Bu Nu);unfold Yg1;rewrite word_mul_n2w;reflexivity. }
assert(Z:eval u(Yc5B(Op Sub[loc "size";loc "n"]))=Some(ValWord(n2w((size-n)*32)))).
{ apply Yc5C;cbn[eval loc extra.OPT_MMAP];rewrite Su,Nu,n2w_sub by lia;reflexivity. }
assert(Off:w2n(buf+n2w(n*32))%w=w2n buf+n*32)by(apply Yq;lia).
destruct(YRw u z _ _(buf+n2w(n*32))%w((size-n)*32)Cu A Z ltac:(lia)ltac:(rewrite Off;lia)Clear)as(Lz&_&V).
assert(Bz:Ya z(strlit "buf")buf)by(unfold Ya;rewrite Lz,Lu;exact B).
assert(Oz:Ya z(strlit "out")out)by(unfold Ya;rewrite Lz,Lu;exact O).
assert(SzZ:Ya z(strlit "size")(n2w size))by(unfold Ya;rewrite Lz,Lu;exact Sz).
pose proof(Yc5A z t buf out size ret(eq_trans(evaluate_code_invariant _ _ _ _ Clear)Cu)Bz SzZ Oz Cap ltac:(lia)Room Tail)as Done.
intros a S D;rewrite(Done a S D),(V a)by(rewrite Off;lia);apply W;lia.
Qed.
End QaI2.
Module QaI3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qa1 Qg2 QtU Qpy QaA QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qd0 Qf0 QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Qd0 Q5i Qa1 QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp.
Import alignment.
Definition Yc5G:exp 64:=panLang.Shift ast.Lsl(panLang.Const(n2w 1))(loc "d").
Definition Yc5H:=Cmp Lower Yc5G(loc "n").
Definition tree_step:prog 64:=Assign Local(strlit "d")(increment(strlit "d")(n2w 1)).
Definition Yc5I:=While Yc5H tree_step.
Lemma Yc5J {F}(s:state 64 F)i:Ya s(strlit "d")(n2w i) ->i<64 ->eval s Yc5G=Some(ValWord(n2w(2^i))).
Proof.
intros D Fit;cbn[Yc5G loc eval];rewrite D.
change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl(n2w 1:word 64)(w2n(n2w i:word 64)))=Some(ValWord(n2w(2^i)))).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
unfold wordLang.word_sh;assert(B:(dimindex 64<=?i)=false)by(apply N.leb_gt;exact Fit).
rewrite B,Bool.andb_false_r;unfold word_lsl;assert(S:(dimindex 64-1<? i)=false)by(apply N.ltb_ge;change(i<=63);lia);rewrite S;change(Some(ValWord(n2w(1*2^i):word 64))=Some(ValWord(n2w(2^i))));rewrite N.mul_1_l;reflexivity.
Qed.
Lemma Yc5K {F}(s:state 64 F)n i:n<=2^58 ->i<=58 ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "d")(n2w i) ->eval s Yc5H=Some(ValWord(if 2^i<? n then n2w 1 else n2w 0)).
Proof.
intros Bound I Nw D;cbn[Yc5H eval loc];rewrite(Yc5J s i D ltac:(lia)),Nw.
cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w.
assert(P:2^i<=2^58)by(apply N.pow_le_mono_r;lia).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in*;lia);reflexivity.
Qed.
Lemma Yc5L {F}(s t:state 64 F)n i:n<=2^58 ->i<=58 ->(i=0 \/2^(i-1)<n) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "d")(n2w i) ->evaluate(Yc5I,s)=(None,t) ->exists d,Ya t(strlit "d")(n2w d) /\d<=58/\n<=2^d/\(d=0 \/2^(d-1)<n).
Proof.
intros Bound;remember(clock s)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i ->I Min Nw D E;rewrite evaluate_eqn in E;cbn[Yc5I evaluate_body]in E;rewrite(Yc5K s n i Bound I Nw D)in E.
destruct(N.ltb_spec(2^i)n)as[Less|Done].
2:{ change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;injection E as<-;exists i;auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E;destruct(clock s=?0)eqn:T;[discriminate E|apply N.eqb_neq in T];rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn tree_step)in E;cbn[tree_step evaluate_body]in E;rewrite(Ybj(dec_clock s)_ _(n2w 1)D),word_add_n2w in E.
destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
change(evaluate(Yc5I,set_kvar Local(strlit "d")(ValWord(n2w(i+1)))(dec_clock s))=(None,t))in E.
lazymatch type of E with evaluate(_,?x)=_=>set(u:=x)in*end.
apply(IH(clock u)ltac:(change(clock s-1<clock s);lia)u t(i+1)eq_refl);[destruct(N.eq_dec i 58);subst;lia|right;replace(i+1-1)with i by lia;exact Less| | |exact E].
- unfold u,Ya;cbn[set_kvar set_var set_locals set_clock dec_clock locals];rewrite FLOOKUP_UPDATE;exact Nw.
- unfold u,Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yc5M {F}(s t:state 64 F)n ret:n<=2^58 ->Ya s(strlit "n")(n2w n) ->evaluate(Yh guestFn_ceil_log2,s)=(Some(panSem.Return ret),t) ->exists d,ret=ValWord(n2w d) /\d<=58/\n<=2^d/\(d=0 \/2^(d-1)<n).
Proof.
intros Fit Nw E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&fin& [= <-] &Body& ->).
destruct(YdO Yc5I _ _ _ _(fun a b v X=>YfU Yc5I eq_refl a b _ X)Body)as(u&Loop&R).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Db:Ya b(strlit "d")(n2w 0))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yc5L b u n 0 Fit ltac:(lia) (or_introl eq_refl)Nb Db Loop)as(d&Du&Top&Size&Min).
rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;rewrite Du in R;destruct(_<=?_)in R;[injection R as<- _|discriminate R].
exists d;auto.
Qed.
End QaI3.
Module QaI4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qax Qa7 Qad Qbe QbX.
Import Parameters.
Import lemmas.
Import Qa1 Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i Qa1 QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp.
Import alignment.
Import QaHt QaHu QaHv QaHy QaI2 QaI3 QaI1.
Definition Yc5N:exp 64:=panLang.Shift ast.Lsl(panLang.Const(n2w 1))(loc "dn").
Definition Yc5O:=DecCall(strlit "buf")One(strlit "alloc")[Yc5B(loc "size")]Yc5E.
Definition Yc5P:=Dec(strlit "size")One Yc5N Yc5O.
Definition Yc5Q {F}(s t:state 64 F)(hp out:word 64):=forall a,w2n a+8<=w2n hp -> (w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Lemma Yc5R {F}(s t:state 64 F)hp out n d ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->w2n out+32<=dimword 64 ->evaluate(Yc5P,s)=(Some(panSem.Return ret),t) ->Yc5Q s t hp out.
Proof.
intros C H Fit O Nw D Nfit Top Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&Size&Body& ->).
assert(Pow:eval s Yc5N=Some(ValWord(n2w(2^d)))).
{ cbn[Yc5N eval loc];rewrite D.
change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl(n2w 1:word 64)(w2n(n2w d:word 64)))=Some(ValWord(n2w(2^d)))).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
unfold wordLang.word_sh;assert(B:(dimindex 64<=?d)=false)by(apply N.leb_gt;change(d<64);lia).
rewrite B,Bool.andb_false_r,WORD_MUL_LSL,word_mul_n2w,N.mul_1_r;reflexivity. }
rewrite Pow in Size;injection Size as<-;set(size:=2^d)in*.
assert(Cap:1<=size<=2^58)by(unfold size;split;[pose proof(N.pow_nonzero 2 d ltac:(discriminate));lia|apply N.pow_le_mono_r;lia]).
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Sz:Ya b(strlit "size")(n2w size))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&z&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Yc5C b(loc "size")size Sz)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(C:code b=Yi),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w(size*32))val C eq_refl Call)as(base&Ptr&Space&Limit& -> &Mem&_)end.
change(Yn s base)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by(change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia).
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x)in*end.
assert(Bu:Ya u(strlit "buf")hp)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Su:Ya u(strlit "size")(n2w size))by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ou:Ya u(strlit "out")out)by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nw).
pose proof(w2n_lt(Yac hp(n2w(size*32))))as Dim.
pose proof(Yc5F u last hp out n size ret(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Bu Su Nu Ou Cap Nfit ltac:(lia)Room Tail)as Kept.
intros a P Q;change(memory last a=memory s a);rewrite(Kept a(or_introl P)Q);exact(f_equal(fun m=>m a)Mem).
Qed.
End QaI4.
Module QaI5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qax Qa7 Qad Qaj Qbe QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qsg Qpy QaA QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Qfe QaY Qix QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF Qsg QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp Qfe.
Import alignment.
Import QaHt QaHu QaHv QaHy QaI2 QaI3 QaI1 QaI4.
Lemma Yc5S {F}(s t:state 64 F)k f args tail ret(post:panSem.v 64->Prop):code s=Yi ->arithmetic_reader 2 f=true -> (forall vs pc ls sh result z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->post result) ->evaluate(DecCall k One f args tail,s)=(Some(panSem.Return ret),t) ->exists val(b fin:state 64 F),post val/\code b=Yi/\locals b=locals s|+(k,val) /\ Yx b=Yx s/\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros C Read CallSpec E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&L&Call&Tail& ->).
rewrite C in L;pose proof(CallSpec vs pc ls sh val z Args L Call)as P.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 2 f Read vs pc ls sh L en z _ C Call)as Data end.
lazymatch type of Tail with evaluate(_,?b)=_=>exists val,b,fin end.
split;[exact P|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)|];split;[reflexivity|];split;[exact Data|];split;[exact Tail|reflexivity].
Qed.
Definition Yc5T:=Cmp Equal(loc "n")(panLang.Const(n2w 0)).
Definition Yc5U:=discard "memcpy"[loc "out";Op Add[Var Global(strlit "zero_hashes");Yc5B(loc "target")];panLang.Const(n2w 32)].
Definition Yc5V:=Seq Yc5U(panLang.Return(panLang.Const(n2w 0))).
Definition Yc5W:=DecCall(strlit "mark")One(strlit "heap_mark")[]Yc5P.
Definition Yc5X:=Seq(If Yc5T Yc5V panLang.Skip)Yc5W.
Lemma Yc5Y {F}(s t:state 64 F)hp out n d ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->w2n out+32<=dimword 64 ->evaluate(Yc5X,s)=(Some(panSem.Return ret),t) ->Yc5Q s t hp out.
Proof.
intros C H Fit O Nw D Nfit Top Room E;destruct(Y8F _ Yc5V _ s t ret eq_refl E)as[Copy|Mark].
- destruct(YaG Yc5U _ _ _ _ eq_refl Copy)as(u&W&R).
rewrite(Yqg _ _ _ R);intros a _ Outside;refine(Qfe.copy_call_range s u(loc "out")_(panLang.Const(n2w 32))out 32 C O eq_refl ltac:(vm_compute;reflexivity)Room W a Outside).
- destruct(Yc5S s t(strlit "mark")(strlit "heap_mark")[]Yc5P ret(fun _=>True)C ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I)Mark)as(v&b&fin&_&Cb&L&Data&Tail&End).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:Ya b(strlit "dn")(n2w d))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact D).
pose proof(Yc5R b fin hp out n d ret Cb Hb Fit Ob Nb Db Nfit Top Room Tail)as W.
intros a Gap Outside;rewrite End,(W a Gap Outside),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End QaI5.
Module QaI6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp.
Import alignment.
Import QaHt QaHu QaHv QaHy QaI2 QaI3 QaI1 QaI4 QaI5.
Definition Yc5Z:=DecCall(strlit "target")One(strlit "max")[loc "dl";loc "dn"]Yc5X.
Definition Yc5a:=DecCall(strlit "dn")One(strlit "ceil_log2")[loc "n"]Yc5Z.
Definition Yc5b n(v:panSem.v 64):=exists d,v=ValWord(n2w d) /\d<=58/\n<=2^d.
Lemma depth_call {F}(s:state 64 F)n vs pc ls sh ret z:code s=Yi ->Ya s(strlit "n")(n2w n) ->n<=2^58 ->extra.OPT_MMAP(eval s)[loc "n"]=Some vs ->lookup_code Yi(strlit "ceil_log2")vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) ->Yc5b n ret.
Proof.
intros C Nw Cap Args L Run;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Nw in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ceil_log2")=Some([(strlit "n",One)],(Yh guestFn_ceil_log2,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Yc5M en z n ret Cap eq_refl Run)as(d&Val&Size&Low&_)end.
exists d;auto.
Qed.
Lemma Yc5c {F}(s t:state 64 F)hp out n d ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->w2n out+32<=dimword 64 ->evaluate(Yc5Z,s)=(Some(panSem.Return ret),t) ->Yc5Q s t hp out.
Proof.
intros C H Fit O Nw D Low Top Room E.
destruct(Yc5S s t(strlit "target")(strlit "max")[loc "dl";loc "dn"]Yc5X ret(fun _=>True)C ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I)E)as(v&b&fin&_&Cb&L&Data&Tail&End).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:Ya b(strlit "dn")(n2w d))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact D).
pose proof(Yc5Y b fin hp out n d ret Cb Hb Fit Ob Nb Db Low Top Room Tail)as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
Lemma Yc5d {F}(s t:state 64 F)hp out n ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^58 ->w2n out+32<=dimword 64 ->evaluate(Yc5a,s)=(Some(panSem.Return ret),t) ->Yc5Q s t hp out.
Proof.
intros C H Fit O Nw Bound Room E.
destruct(Yc5S s t(strlit "dn")(strlit "ceil_log2")[loc "n"]Yc5Z ret(Yc5b n)C ltac:(vm_compute;reflexivity) (fun vs pc ls sh v z=>depth_call s n vs pc ls sh v z C Nw Bound)E)as(v&b&fin& (d& -> &Top&Low) &Cb&L&Data&Tail&End).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:Ya b(strlit "dn")(n2w d))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(Yc5c b fin hp out n d ret Cb Hb Fit Ob Nb Db Low Top Room Tail)as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
Theorem Yc5e {F}(s t:state 64 F)hp out n ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^58 ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_merkleize,s)=(Some(panSem.Return ret),t) ->Yc5Q s t hp out.
Proof.
intros C H Fit O Nw Bound Room E.
destruct(Yc5S s t(strlit "dl")(strlit "ceil_log2")[loc "limit"]Yc5a ret(fun _=>True)C ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I)E)as(v&b&fin&_&Cb&L&Data&Tail&End).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
pose proof(Yc5d b fin hp out n ret Cb Hb Fit Ob Nb Bound Room Tail)as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End QaI6.
Module QaI7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS Qac QaQ QJ5 QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qah Qbs QaHn QaHq QgN QaHo QaHp Qqp Qfd Qe3 Qce QbH.
Example post_decoder_floor_checks:excludes_site Ynb Yno Ynw=true/\ check_marks[]Ynw=true/\Yg8 Ynw=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma post_decoder_reservation {F}(c u:state 64 F)p low:code c=Yi ->YaJ low(globals c) ->reached Ynw c p u ->transaction_array_mark p=true ->YaJ low(globals u).
Proof.
intros C Floor Path Mark;destruct post_decoder_floor_checks as(NoInit&Marks&Pure).
refine(Yom Ynw c low C _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u Path Mark).
intros q y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)Ynw c q y C NoInit Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
Theorem array_decoded_storage input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yn u array ->exists d c base,reached QG.entry_call(set_clock k s0)Yf4 d/\evaluate(Yf4,d)=(None,c) /\ reached Ynw c p u/\ Yn d base/\ let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Ya c(strlit "si")si/\memory c si=panSem.Word(Yac si(n2w 96)) /\ memory c(Yac si(n2w 96))=panSem.Word(base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n array/\ w2n si+96<=w2n array/\w2n(Yac si(n2w 96))+136<=w2n array.
Proof.
intros D Path Mark Arr;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(main_crosses_decoder HostMemory _ start _ u p M Site Tail Mark)as(d&c&At&Run&Suffix).
destruct(Yc41 input ctxt s0 k d c D At Run)as(base&Ptr&Local&Obj&Raw&Gap).
destruct(Yc4F input ctxt s0 k d c D At Run)as(other&Ptr2&Floor).
unfold Yn in Ptr2,Ptr;rewrite Ptr in Ptr2;injection Ptr2 as<-.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1(path_mapped _ _ _ _ M At)))as C.
destruct(post_decoder_reservation c u p _ C Floor Suffix Mark)as(hp&H&Bound&_).
unfold Yn in Arr;rewrite Arr in H;injection H as<-.
unfold Yc4B in Bound;apply N.max_lub_iff in Bound as(B1&B2);unfold Yc47 in B2.
exists d,c,base;repeat split;assumption||lia.
Qed.
End QaI7.
Module QaI8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM Qd7 QaX Qa2 Qa7 Qad Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QaA QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaY QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaHx QaI6 QaI4 Qdc Qd7 QaI7.
Definition Yc5f:=invokes_name(strlit "merkleize").
Example merkle_outside_heap_writers:forallb(YaD Yc5f Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yc5g {F}(s t:state 64 F)data count limit dest hp out n:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->n<=2^58 ->w2n out+32<=dimword 64 ->evaluate(discard "merkleize"[data;count;limit;dest],s)=(None,t) ->Yc5Q s t hp out.
Proof.
intros C H Fit O Nw Bound Room E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s data),(eval s limit);try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "merkleize")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit",One);(strlit "out",One)],(Yh guestFn_merkleize,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc5e en z hp out n rv C H Fit _ _ Bound Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QaI8.
Module QaI9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB QaM QaX Qa2 Qax Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS QaQ QaY QJ5 QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qbs QaHn QaHq QgN QaHo QaHp.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1m.
Lemma transaction_runs_payload_hash {F}(c u:state 64 F)p si low:mapped c ->Ya c(strlit "si")si ->YaJ low(globals c) ->reached Ynw c p u ->transaction_array_mark p=true ->exists h t root,Ya h(strlit "si")si/\Ya h(strlit "root")root/\memory h=memory c/\ low<=w2n root/\Yn h(Yac root(n2w 32)) /\w2n root+32<=w2n(Yac root(n2w 32)) /\ w2n(Yac root(n2w 32))<=w2n Yy/\reached Ynw c payload_hash_call h/\ evaluate(payload_hash_call,h)=(None,t) /\reached Ya1m t p u.
Proof.
intros M Si(root&Ptr&Low&Fit)Path Mark;pose proof(proj1 M)as C.
destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
unfold Ynw in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(YaR _ _ array_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&Tick)end.
injection Args as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as B S T;rewrite<- B,<- S in*|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(Yd8 st z(n2w 32)v C eq_refl Run)as(r&Hp&Room&Ceiling& -> &Mem&G)end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r))in Hp;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Fit);change(w2n root+32<=w2n(Yac root(n2w 32)))in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st)in*end.
assert(Here:reached Ynw c hash_then_verify h)by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u)in Tail.
assert(Ch:code h=Yi)by exact(YN _ _ C _ _ Here).
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(q&v&Step&More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+lazymatch type of More with reached ?body ?st _ _=>pose proof(YaR _ _ array_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+exists h,v,root;split;[unfold h,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply YaS|];split;[exact Mem|];split;[exact Low|];split.
*unfold h,Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
*split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
End QaI9.
Module QaIA.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX QaN Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaZ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp.
Import alignment.
Import QaHt QaHu QaHv QaZ QaHy QmU.
Definition Yc5h {F}(s:state 64 F)base n k x:=fields s base(n2w k)(n2w(4^k)) /\Ya s off(n2w x) /\Ya s(strlit "n")(n2w n) /\ 4^k=3*x+1/\ k<=17/\ x<=4*n+1.
Lemma Yc5i n k x:n<=2^32 ->4^k=3*x+1 ->x<n ->k<17.
Proof.
intros Cap Eq X;destruct(N.lt_ge_cases k 17)as[L|H];[exact L|].
assert(P:4^17<=4^k)by(apply N.pow_le_mono_r;lia).
change(4^17)with 17179869184 in P;change(2^32)with 4294967296 in Cap;lia.
Qed.
Lemma Yc5j {F}(s t:state 64 F)base n k x:n<=2^32 ->x<n ->Yc5h s base n k x ->evaluate(bump,s)=(None,t) ->Yc5h t base n(k+1)(x+4^k).
Proof.
intros Cap Inside(Fields&Off&Nw&Rel&Top&Bound)E;pose proof(Ya3v s t _ _ _ Fields E)as New.
assert(K:k<17)by(exact(Yc5i n k x Cap Rel Inside)).
destruct Fields as(B&Key&Size).
assert(Sh:word_lsl(n2w(4^k):word 64)2=n2w(4^(k+1))).
{ rewrite WORD_MUL_LSL,word_mul_n2w,N.pow_add_r;change(2^2)with 4;change(4^1)with 4;rewrite N.mul_comm;reflexivity. }
rewrite word_add_n2w,Sh in New.
change(evaluate(Seq(Assign Local off(Op Add[Var Local off;Var Local szname]))(Seq(Assign Local szname(panLang.Shift ast.Lsl(Var Local szname)(panLang.Const(n2w 2))))(Assign Local kname(increment kname(n2w 1)))),s)=(None,t))in E.
destruct(Ya5 _ _ _ _ E)as(a&First&Tail);destruct(Ya3u _ _ _ _ First)as(val&V&L).
change(eval s(Y9n "off" "size")=Some val)in V;rewrite(Y4R s "off" "size" (n2w x)(n2w(4^k))Off Size),word_add_n2w in V;injection V as<-.
split;[exact New|];split.
- unfold Ya;lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(Ybg off p eq_refl _ _ _ Tail Logic.I)end;rewrite L,FLOOKUP_UPDATE;reflexivity.
- split;[unfold Ya;lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(Ybg(strlit "n")p eq_refl _ _ _ Tail Logic.I)end;rewrite L,FLOOKUP_UPDATE;exact Nw|].
rewrite N.pow_add_r;change(4^1)with 4;repeat split;lia.
Qed.
Lemma Yc5k {F}(s t:state 64 F)base n k x: (forall key,key<>cnt ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) ->Yc5h s base n k x ->Yc5h t base n k x.
Proof.
intros L(Fs&X&Nw&Rest);split;[exact(Ya3x _ _ _ _ _ L Fs)|];unfold Ya;rewrite !L by discriminate;auto.
Qed.
Lemma Yc5l {F}(s t:state 64 F)width rem:Ya s szname(n2w width) ->Ya s cnt(n2w rem) ->width<dimword 64 ->rem<dimword 64 ->evaluate(count_guard,s)=(None,t) ->exists take,Ya t cnt(n2w take) /\take<=rem.
Proof.
intros S C Fit Small E;change(evaluate(If(Cmp Lower(Var Local szname)(Var Local cnt))(Assign Local cnt(Var Local szname))panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite S,C in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n,!w2n_n2w,!N.mod_small in E by lia.
destruct(N.ltb_spec width rem)as[L|H].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(Ya3u _ _ _ _ E)as(v&V&Bind);change(Ya s szname(n2w width))in S.
change(FLOOKUP(locals s)szname=Some v)in V;unfold Ya in S;rewrite S in V;injection V as<-.
exists width;split;[unfold Ya;rewrite Bind,FLOOKUP_UPDATE;reflexivity|lia].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;rewrite evaluate_eqn in E;injection E as<-;exists rem;split;[exact C|lia].
Qed.
End QaIA.
Module QaIB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav Qaq QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB Qda QaM QaX Qa2 Qa7 Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS QhC Qac QaQ QaZ Qaa QU.
Import asm.
Import QaC QYC QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import QhC Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp Qqp Qfd QaHr QaHx QaI6 QaI4 Qdc QaI7 QaI8 QaI9 QaIA.
Lemma Yc5m {F}(s u:state 64 F)low:code s=Yi ->YaJ low(globals s) ->reached YOz s subtree u ->YaJ low(globals u).
Proof.
intros C Floor Path;refine(Yom YOz s low C _ Yc5f merkle_outside_heap_writers eq_refl eq_refl Floor subtree u Path eq_refl).
intros q z args Site Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)YOz s q z C eq_refl Site)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No.
Qed.
Lemma Yc5n {F}(origin s t:state 64 F)rootsbuf n k x a:mapped origin ->YaJ(w2n a+8)(globals origin) ->reached YOz origin YVl s ->n<=2^32 ->x<n ->Yc5h s rootsbuf n k x ->w2n a+8<=w2n rootsbuf ->w2n rootsbuf+768<=dimword 64 ->evaluate(YVl,s)=(None,t) ->Yc5h t rootsbuf n(k+1)(x+4^k) /\memory t a=memory s a.
Proof.
intros M Floor Site Cap Inside Pos Old Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct Pos as(Fs&X&Nw&Rel&Top&Bound);pose proof(Yc5i n k x Cap Rel Inside)as Active.
assert(NatFit:n<dimword 64/\x<dimword 64/\4^k<dimword 64)by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia).
rewrite Ya3t in E,Site;destruct(Yd3 _ _ _ _ _ _ E)as(count&fin&Val&Run& ->).
assert(cntval:count=ValWord(n2w(n-x))).
{ change(eval s(Op Sub[loc "n";loc "off"])=Some count)in Val;cbn[eval loc extra.OPT_MMAP]in Val;unfold off in X;rewrite Nw,X in Val.
change(Some(ValWord((n2w n:word 64)-n2w x)%w)=Some count)in Val;rewrite<-n2w_sub in Val by lia;congruence. }
subst count;set(b:=set_var cnt(ValWord(n2w(n-x)))s)in*.
assert(At:reached YOz origin(Seq count_guard(Seq subtree bump))b)by(eapply reached_child;[exact Site|apply dec_run;[exact Val|reflexivity]]).
destruct(Ya5 _ _ _ _ Run)as(u&Guard&Pair);destruct(Ya5 _ _ _ _ Pair)as(v&Merkle&Bump).
assert(Bpos:Yc5h b rootsbuf n k x).
{ apply(Yc5k s);[intros key Ne;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Fs(conj X(conj Nw(conj Rel(conj Top Bound)))))]. }
assert(Kc:Ya b cnt(n2w(n-x)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya3w b u Guard)as(sz&_&Keep&_);pose proof(Yc5k b u _ _ _ _ Keep Bpos)as Upos.
destruct(Yc5l b u(4^k)(n-x) (proj2(proj2(proj1 Bpos)))Kc ltac:(lia)ltac:(lia)Guard)as(take&Take&Fits).
assert(Here:reached YOz origin subtree u)by(eapply reached_child;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Guard)]|apply seq_left_run]).
destruct(Yc5m origin u _(proj1 M)Floor Here)as(hp&Heap&Low&High).
assert(Addr:eval u slot_expr=Some(ValWord(rootsbuf+n2w(k*32))%w)).
{ change(eval u(indexed_address roots kname 32)=Some(ValWord(rootsbuf+n2w(k*32))%w));rewrite(Yvy u _ _ _ _ 32(proj1(proj1 Upos))(proj1(proj2(proj1 Upos))));unfold Yg1;rewrite word_mul_n2w;reflexivity. }
assert(Slot:w2n(rootsbuf+n2w(k*32))%w=w2n rootsbuf+k*32)by(apply Yq;lia).
pose proof(Yc5g u v Ya3s(Var Local cnt)(Var Local szname)slot_expr hp(rootsbuf+n2w(k*32))%w take(YN _ _(proj1 M)_ _ Here)Heap High Addr Take ltac:(change(2^58)with 288230376151711744;change(2^32)with 4294967296 in Cap;lia)ltac:(rewrite Slot;lia)Merkle)as MerkleFrame.
pose proof(proj1(Yy4 _ _ _ _ Merkle))as Lu.
assert(Vpos:Yc5h v rootsbuf n k x)by(apply(Yc5k u);[intros;rewrite Lu;reflexivity|exact Upos]).
pose proof(Yc5j v fin rootsbuf n k x Cap Inside Vpos Bump)as Final.
split.
- eapply(Yc5k fin);[intros key Ne;apply Yb18;congruence|exact Final].
- change(memory fin a=memory s a).
pose proof(YdJ _(Yb3 2)bump eq_refl v fin _(eq_trans(evaluate_code_invariant _ _ _ _ Merkle)(YN _ _(proj1 M)_ _ Here))Bump)as Db.
pose proof(YdJ _(Yb3 2)count_guard eq_refl b u _(proj1 Ms)Guard)as Dg.
assert(Below:w2n a+8<=w2n(rootsbuf+n2w(k*32))%w)by(rewrite Slot;lia).
rewrite(f_equal fst Db:memory fin=memory v),(MerkleFrame a Low(or_introl Below)),(f_equal fst Dg:memory u=memory b);reflexivity.
Qed.
End QaIB.
Module QaIC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QiP.
Import alignment.
Import QcQ.
Local Opaque Yi guestAst evaluate.
Import Qd0 Qf0 QaS QaQ QaZ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Qd0 Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaHx QaI6 QaI4 Qdc QaI7 QaI8 QaI9 QaIA QaIB.
Theorem Yc5o {F}(s t:state 64 F)rootsbuf n a:mapped s ->YaJ(w2n a+8)(globals s) ->n<=2^32 ->Yc5h s rootsbuf n 0 0 ->w2n a+8<=w2n rootsbuf ->w2n rootsbuf+768<=dimword 64 ->evaluate(YOz,s)=(None,t) ->memory t a=memory s a/\exists k x,Yc5h t rootsbuf n k x.
Proof.
intros M Floor Bound Init Old Room Run.
assert(A:forall fuel st k x,clock st=fuel ->reached YOz s YOz st ->Yc5h st rootsbuf n k x ->evaluate(YOz,st)=(None,t) ->memory t a=memory st a/\exists k2 x2,Yc5h t rootsbuf n k2 x2).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st k x<- Site Inv E.
change(evaluate(While outer_guard YVl,st)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st outer_guard)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:On.
2:{ injection E as<-;split;[reflexivity|exists k,x;exact Inv]. }
assert(Nz:w<>n2w 0)by(intro Eq;subst;discriminate On).
destruct(clock st=?0)eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
destruct(evaluate(YVl,dec_clock st))as[[r|]z]eqn:Step in E.
- pose proof(YfU YVl eq_refl _ _ _ Step)as Dec;destruct r;try discriminate;contradiction.
- destruct(lower_true st off(loc "n")w G Nz)as(i&hi&X&Nw&Less).
destruct Inv as(Fs&Ix&Nn&Equation&K&B).
unfold Ya in X,Ix;rewrite Ix in X;injection X as<-.
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord hi))in Nw;unfold Ya in Nn;rewrite Nn in Nw;injection Nw as<-.
rewrite !w2n_n2w,!N.mod_small in Less by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia).
assert(BodyAt:reached YOz s YVl(dec_clock st))by(eapply reached_child;[exact Site|apply(while_body_run outer_guard YVl st w G Nz Time)]).
assert(Pos:Yc5h(dec_clock st)rootsbuf n k x)by(exact(conj Fs(conj Ix(conj Nn(conj Equation(conj K B)))))).
destruct(Yc5n s(dec_clock st)z rootsbuf n k x a M Floor BodyAt Bound Less Pos Old Room Step)as(Next&Cell).
assert(Back:reached YOz s YOz z)by(eapply reached_child;[exact Site|apply(while_next_run outer_guard YVl st w None z G Nz Time Step(or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock st-1)in Spent.
destruct(IH(clock z)ltac:(lia)z(k+1)(x+4^k)eq_refl Back Next E)as(End&Final);split;[exact(eq_trans End Cell)|exact Final]. }
exact(A(clock s)s 0 0 eq_refl(reached_root _ _)Init Run).
Qed.
End QaIC.
Module QaID.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB Qda QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qpy QaA QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaY.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaHx QaI6 QaI4 Qdc QaI7 QaI8 QaI9.
Definition Yc5p:=discard "merkleize"[loc "ch";panLang.Const(n2w 4);panLang.Const(n2w 4);loc "out"].
Definition Yc5q:=discard "heap_release"[loc "mark"].
Definition Yc5r:=Seq Yc5p(Seq Yc5q(panLang.Return(panLang.Const(n2w 0)))).
Lemma Yc5s {F}(s t:state 64 F):code s=Yi ->evaluate(Yc5q,s)=(None,t) ->memory t=memory s.
Proof.
intros C E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
rewrite C in L;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn L)as ->.
destruct(YaG(Assign Global(strlit "heap_ptr")(loc "m"))_ _ _ _ eq_refl Run)as(u&Store&Ret).
rewrite(Yqg _ _ _ Ret);rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;destruct(eval _ _)in Store;[destruct(is_valid_value _ _ _ _)in Store|];try discriminate Store;injection Store as<-;reflexivity.
Qed.
End QaID.
Module QaIE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QaN Qa2 Qa7 Qre Qbe QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qpy QaA QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qd0 Qf0 QaQ Qfe QaY QaZ Qix QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qbf Qa6l.
Import Q3a Q2t Qd0 Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp Qfe.
Import alignment.
Import QaHt QaHu.
Import QaI2 QaI3 QaI1 QaI4 QCq Qa06 QaHv QaHy QaID.
Definition Yc5t:=discard "sha256_pair"[slot_expr;loc "acc";loc "acc"].
Definition Yc5u:=YHF(loc "acc")(panLang.Const(n2w 32)).
Definition Yc5v:=discard "memcpy"[loc "out";loc "acc";panLang.Const(n2w 32)].
Lemma Yc5w {F}(s t:state 64 F)acc:code s=Yi ->Ya s(strlit "acc")acc ->w2n acc+32<=dimword 64 ->evaluate(Ya4F,s)=(None,t) ->Yeh s t(w2n acc)32.
Proof.
intros Code Ac Room E a Sep;set(P:=fun x:state 64 F=>code x=Yi/\Ya x(strlit "acc")acc/\memory x a=memory s a).
assert(R:P t).
{ refine(Yc4c P Ya4H(Seq(YyE kname)Yc5t)eq_refl _ s t(conj Code(conj Ac eq_refl))E).
intros x u w(C&A&M)_ _ Run;destruct(Ya5 _ _ _ _ Run)as(z&Dec&Hash).
assert(Az:Ya z(strlit "acc")acc)by(unfold Ya;rewrite(Ybg(strlit "acc")(YyE kname)eq_refl _ _ _ Dec Logic.I);exact A).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Dec)C)as Cz.
pose proof(Yc4S z u slot_expr(loc "acc")(loc "acc")acc Cz Az Room Hash)as W.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cz)|].
split;[unfold Ya;rewrite(proj1(Yy4 _ _ _ _ Hash));exact Az|].
rewrite(W a Sep);pose proof(YdJ _(Yb3 2)(YyE kname)eq_refl(dec_clock x)z None C Dec)as Data;exact(eq_trans(f_equal(fun m=>m a)(f_equal fst Data))M). }
exact(proj2(proj2 R)).
Qed.
Theorem Yc5x {F}(s t:state 64 F)acc out ret:code s=Yi ->Ya s(strlit "acc")acc ->Ya s(strlit "out")out ->w2n acc+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Ya4D,s)=(Some(panSem.Return ret),t) ->forall a, (w2n a+8<=w2n acc \/w2n acc+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C A O Fit Room E.
destruct(YaG Yc5u _ _ _ _ eq_refl E)as(u&Clear&R1).
destruct(YdO Ya4F _ _ _ _(fun x z v X=>YfU Ya4F eq_refl x z _ X)R1)as(v&Fold&R2).
destruct(YaG Yc5v _ _ _ _ eq_refl R2)as(z&Copy&R3).
destruct(YaG Yc5q _ _ _ _ eq_refl R3)as(end_&Rel&R).
destruct(YRw s u(loc "acc")(panLang.Const(n2w 32))acc 32 C A eq_refl ltac:(vm_compute;reflexivity)Fit Clear)as(L&_&W1).
assert(Au:Ya u(strlit "acc")acc)by(unfold Ya;rewrite L;exact A).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Fold)Cu)as Cv.
pose proof(Yc5w u v acc Cu Au Fit Fold)as W2.
assert(Ov:Ya v(strlit "out")out)by(unfold Ya;rewrite(Ybg(strlit "out")Ya4F eq_refl _ _ _ Fold Logic.I),L;exact O).
pose proof(Qfe.copy_call_range v z(loc "out")(loc "acc")(panLang.Const(n2w 32))out 32 Cv Ov eq_refl ltac:(vm_compute;reflexivity)Room Copy)as W3.
intros a S D;rewrite(Yqg _ _ _ R);change(memory end_ a=memory s a);rewrite(Yc5s z end_(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cv)Rel),(W3 a D),(W2 a S);exact(W1 a S).
Qed.
End QaIE.
Module QaIF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qax Qa7 Qad Qaj Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp.
Import alignment.
Import QaHt QaHu QaHv QaHy QaI2 QaI3 QaI1 QaI4.
Lemma Yc5y {F}(s t:state 64 F)key e tail n hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\ Yn b(Yac hp(n2w n)) /\w2n hp+n<=w2n(Yac hp(n2w n)) /\w2n(Yac hp(n2w n))<=w2n Yy/\ evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small V E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(YI _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yn;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body eq_refl))).
Qed.
Lemma Yc5z {F}(s t:state 64 F)tail hp ret:mapped s ->Yn s hp ->evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(strlit "mark",ValWord hp) /\Yx b=Yx s/\ evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YI _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yn in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as<- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|reflexivity].
Qed.
End QaIF.
