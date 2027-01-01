From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0021 ProofBatch0004 ProofBatch0047 ProofBatch0054 ProofBatch0029 ProofBatch0059 ProofBatch0007 ProofBatch0002 ProofBatch0006 ProofBatch0018 ProofBatch0014 ProofBatch0055 ProofBatch0023 ProofBatch0011 ProofBatch0003 ProofBatch0013 ProofBatch0056 ProofBatch0057 ProofBatch0037 ProofBatch0035 ProofBatch0036 ProofBatch0025 ProofBatch0024 ProofBatch0008 ProofBatch0012 ProofBatch0010 ProofBatch0045 ProofBatch0058 ProofBatch0034 ProofBatch0005 ProofBatch0032 ProofBatch0064 ProofBatch0072 ProofBatch0001 ProofBatch0028 ProofBatch0085 ProofBatch0066 ProofBatch0052 ProofBatch0082 ProofBatch0073 ProofBatch0039 ProofBatch0046 ProofBatch0084 ProofBatch0083 ProofBatch0044 ProofBatch0038 ProofBatch0041 ProofBatch0071 ProofBatch0040 ProofBatch0043 ProofBatch0049 ProofBatch0063 ProofBatch0042 ProofBatch0050 ProofBatch0051 ProofBatch0053 ProofBatch0020 ProofBatch0062 ProofBatch0067 ProofBatch0081 ProofBatch0026 ProofBatch0060 ProofBatch0077 ProofBatch0078 ProofBatch0061 ProofBatch0009 ProofBatch0074 ProofBatch0079 ProofBatch0076 ProofBatch0080 ProofBatch0070 ProofBatch0065 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0069 ProofBatch0068 ProofBatch0027 ProofBatch0075 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Stdlib Require ZArith.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.combin Require combin.
Module QbH9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ QsR Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qmp HandlerFam3 Qvw CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI Qky QxC QaQ Qqf Qbe Qq3 CoreSites3 QeS Qc0 Qs9 QsK Qk2 QsR.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qk2 Qy9 QEO QIq QJJ LinDom LinRel QeS.
Local Opaque Yi guestAst evaluate.
Import QIS QbGa QbGb QbGp QbH8.
Section SeparatedR.
Variable cell:word 64.
Definition sepR {F} H(lr:lrE)(s:state 64 F):=sepRm cell H(fst lr)s/\Y4f(snd lr)s.
Lemma sepR_keep {F} H lr pr(s u:state 64 F):sepR H lr s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->sepR H(ckR pr lr)u.
Proof.
intros(Om&Rk)K;split.
- intros x L px I Lx;cbn[fst ckR]in I;apply filter_In in I as(I&P);apply andb_true_iff in P as(Px&PL).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v&Ev&B);exists v;split;[rewrite(YeQ3 s u pr L PL K);exact Ev|exact B].
- intros L I;cbn[snd ckR]in I;apply filter_In in I as(I&P);destruct(Rk L I)as(v&Ev&B);exists v;split;[rewrite(YeQ3 s u pr L P K);exact Ev|exact B].
Qed.
Lemma sepR_same {F} H lr(s u:state 64 F):locals u=locals s ->sepR H lr s ->sepR H lr u.
Proof.
intros Q(Om&Rk);split.
- intros x L px I Lx;rewrite Q in Lx;destruct(Om x L px I Lx)as(v&Ev&B);exists v;split;[rewrite(YeQ0 s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
- intros L I;destruct(Rk L I)as(v&Ev&B);exists v;split;[rewrite(YeQ0 s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
Qed.
Lemma sepR_nil {F} H(s:state 64 F):sepR H([],[])s.
Proof. split;[intros x L px[]|intros L[]]. Qed.
Lemma sep_gaddR_ok {F} H ie lr(s:state 64 F)pos g w:iok ie s ->sepR H lr s ->eval s g=Some(ValWord w) ->pos=negb(bool_decide(w=n2w 0)) ->sepR H(gaddR pos ie g lr)s.
Proof. intros Ii(Om&Rk)G P;split;[exact Om|exact(YeQH _ _ s(YePv ie(snd lr)s pos g w Ii Rk G P)Rk)]. Qed.
Lemma sepRm_app {F} H A B(s:state 64 F):sepRm cell H A s ->sepRm cell H B s ->sepRm cell H(A++B)s.
Proof. intros RA RB x L px I;apply in_app_or in I as[I|I];[exact(RA x L px I)|exact(RB x L px I)]. Qed.
Lemma sep_decR_ok {F} H env ie lr(s:state 64 F)y e val:H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR H lr s ->eval s e=Some val ->sepR H(decR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii(Om&Rk)E;pose proof(sepR_keep H lr(neqv y)s(set_var y val s)(conj Om Rk)(fun k K=>Yhx s y val k(YtA y k K)))as(Om' &Rk').
split;[exact(sepRm_app H _ _ _(Yfcw cell env(fst lr)ie(snd lr)H s y e val Hd O Om Ii Rk E)Om')|exact(YeQH _ _ _(YeQ9 ie(snd lr)s y e val Ii Rk E)Rk')].
Qed.
Lemma sep_postR_ok {F} H ie lr p(s t:state 64 F):iok ie s ->sepR H lr s ->evaluate(p,s)=(None,t) ->sepR H(postR ie p lr)t.
Proof.
intros Ii OR E;assert(Kp:forall k,keeps_local k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k)by(intros k K;exact(YeO k(p,s)K None t E(or_introl eq_refl))).
pose proof(sepR_keep H lr _ s t OR Kp)as Df.
destruct p;try exact Df;cbn[postR].
destruct(exitsS(refT[]e ie)p1)eqn:X;[|exact Df].
assert(G0:eval s e=Some(ValWord(n2w 0))).
{ pose proof E as E';rewrite evaluate_eqn in E';cbn[evaluate_body]in E';rewrite ?fix_clock_evaluate in E'.
destruct(eval s e)as[[[w]| | ]|]eqn:G;try discriminate E'.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
exfalso;exact(exitsS_sound p1 _ s t X(refT_ok[]e ie s w Ii(Yui s)G Nz)E').
- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;reflexivity. }
destruct OR as(Om&Rk);destruct Df as(Om' &Rk');split;[exact Om'|].
apply YeQH;[|exact Rk'].
pose proof(YePv ie(snd lr)s false e(n2w 0)Ii Rk G0 ltac:(rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity))as Gr.
intros L I;apply filter_In in I as(I&Pk);destruct(Gr L I)as(v&Ev&B);exists v;split;[rewrite(YeQ3 s t _ L Pk Kp);exact Ev|exact B].
Qed.
Section ProvR2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Lemma sep_prelokS_sound {F} H env ix ie R(s:state 64 F)args vs jp:H<dimword 64 ->sepH cell H env s ->okIx ix s ->iok ie s ->Y4f R s ->sepG cell H stat s ->extra.OPT_MMAP(eval s)args=Some vs ->prelokS stat env ix ie R args jp=true ->Yfcx cell H jp vs.
Proof.
intros Hd O Oi Ii Rk Og Av P p Np;unfold prelokS in P.
destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lmax ie U)as[c|]eqn:Mx;[|discriminate P].
destruct(mmap_nth _ _ _ _ e Av Ne)as(v&Nv&Ev);rewrite Np in Nv;injection Nv as<-.
pose proof(YfbH cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env(ixi ie++ix)s(csub ie e)(Z.to_N c)p Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og P(YePS ie s e _ Ii Ev))as B.
destruct(YeQB ie R args s vs true _ U Ii Rk Av Ps)as(pv&t&Pv&Et&Bt).
destruct(YePe ie s U c Ii Mx)as(t' &Et' &Bc);rewrite Et in Et';injection Et' as<-.
exists pv;split;[exact Pv|unfold Yfct,Yl1 in*;lia].
Qed.
Lemma sep_cokR_req {F} H env lr ix ie(s:state 64 F)f args vs:H<dimword 64 ->sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->cokR isW alts inS stat prel prr env lr ix ie f args=true ->extra.OPT_MMAP(eval s)args=Some vs -> (forall jp,In jp(prel f) ->Yfcx cell H jp vs) /\(forall P,In P(prr f) ->YeQC P vs).
Proof.
intros Hd O(Om&Rk)Oi Ii Og C Av;unfold cokR in C;apply andb_true_iff in C as(C&Cr);apply andb_true_iff in C as(_&Cp).
rewrite forallb_forall in Cp,Cr;split.
- intros jp I;pose proof(Cp jp I)as P0;apply orb_true_iff in P0 as[P|P].
+exact(Yfcy cell H env(fst lr)ie(snd lr)s args vs jp Hd O Om Ii Rk Av P).
+exact(sep_prelokS_sound H env ix ie(snd lr)s args vs jp Hd O Oi Ii Rk Og Av P).
- intros P I;exact(YeQE ie(snd lr)s args vs P Ii Rk Av(Cr P I)).
Qed.
Section ActR.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->forall pb,In pb(rrel f) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma sep_chkR_step se env lr ix ie p(s:state 64 F)q u:lreach b e p s ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\sepH cell H env' u/\sepR H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(Ydb b e p s C At)as Cs.
destruct L;cbn[chkR]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+exact(sep_decI_ok cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+exact(sep_decR_ok H env ie lr s x e0 val Hd O Ii OR H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Yhx;exact(YtA x k K).
+exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+exact(YGS se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_&A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postR ie p lr),(ck(fun k=>keeps_local k p)ix),(postS ie p);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(YfbB cell H env _ s u O);intros k K;exact(YeO k(p,s)K None u H0(or_introl eq_refl)).
+exact(sep_postR_ok H ie lr p s u Ii OR H0).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeO k(p,s)K None u H0(or_introl eq_refl)).
+exact(postS_sound ie p s u Ii H0).
+exact(sok_SP se s u So(YHo(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+pose proof(YePR ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok[]g ie s w Ii(Yui s)H0 Gs).
*exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+pose proof(YePR ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Yui s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdiE(F:=F)_ _ _ _ Fx)as(Cl&Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0)))by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(ckR(fun k=>keeps_local k p)lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(YfbB cell H env _ s _ O);intros k K;reflexivity.
+exact(sepR_same H _ s(dec_clock s)eq_refl(sep_gaddR_ok H J _ s true g w(Mono s Ii)(sepR_keep H lr _ s s OR(fun k _=>eq_refl))H0 Pw)).
+exact(Ydhj g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(Yui s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdiE(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:YcML r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(ckR(fun k=>keeps_local k p)lr),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkR];rewrite(YdiF _ 7 J Cl),!YdO3,ckR_idem;exact A|split;[|split;[|split;[|split]]]]; [apply(YfbB cell H env _ s u O);intros k K;exact(YeO k(p,dec_clock s)K r u Ev NE) |apply(sepR_keep H lr _ s u OR);intros k K;exact(YeO k(p,dec_clock s)K r u Ev NE) |apply(okIx_keep ix _ s u Oi);intros k K;exact(YeO k(p,dec_clock s)K r u Ev NE) |refine(YdiC _ _ u Cl(YdiJ[](p,dec_clock s)(refT[]g J)r u eq_refl _(Yui _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Yui s)G Nz:iok _(dec_clock s)) |exact(sok_SP se(dec_clock s)u So(YHo(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(YfbB cell H env _ s _ O);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(sepR_keep H lr _ s _ OR);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(Y7W key ie s _ Ii);intros k Nk;rewrite Yhx by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(Ydhl se s _ key So);intros x N;rewrite Yhx by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd|None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(YfbB cell H env _ s _ O);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _|- _=>destruct En as(vs0&Av0&_)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YePQ ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(YfbG cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite Ypo;intro Q;injection Q as<-;unfold Yl1 in*;lia.
+assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)by(intros k Nk;rewrite Yhx by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(sepR_keep H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>YtA key k K(eq_sym Q))))as(Om' &Rk').
destruct OR as(Om&Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>pose proof En as En0;destruct En0 as(vs&Av&_);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
*apply sepRm_app;[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as<-.
destruct(YePu ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv& -> &l0&h0&El&_&Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>destruct(YfbG cell s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x L px[Eq|[]];injection Eq as<- <-;rewrite Ypo;intro Q;injection Q as<-.
exists l0;split;[rewrite(YeQ0 s _ La(fun k I=>Kk k(fun Q=>YeQ1 key La k M I(eq_sym Q))));exact El|unfold Yfct,Yl1 in*;lia].
*apply YeQH;[|exact Rk'].
refine(YeQG ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w&pv& -> &Pv&B);exists w,pv;split;[apply Ypo|split;assumption].
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
*lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w& -> &Bw)end.
assert(Ii':iok ie(set_locals(locals s)u))by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(Ydi9 key(lo,hi)ie _ w Ii' Bw).
*apply(Y7W key ie s _ Ii);intros k Nk;rewrite Yhx by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YGS se _ key sh val So' Hs)end.
Qed.
Theorem sep_chkR_sound se env lr ix ie q(u:state 64 F):chkR isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->sepH cell H env e ->sepR H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\sepH cell H env' u/\sepR H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' &env' &lr' &ix' &ie' &A' &O' &OR' &Oi' &Ii' &S');exact(sep_chkR_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActR.
Lemma sep_storeR_site {F} H se env lr ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->Ykr de=None ->sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Yl1 cell H dst(8*LENGTH(flatten v)).
Proof.
intros Hd A K O(Om&Rk)Oi Ii Og So D V;cbn[chkR]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Ydhe se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A]; [exact(YfbH cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(Yfby cell isW(fun _ _=>None)alts inS stat[]H env ie s de(8*n)dst Hd O Og Ii(Yui s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia)D);unfold Yfct,Yl1 in*;lia.
Qed.
Lemma sep_byteR_site {F} H se env lr ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(StoreByte de dv)=true ->sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->Yl1 cell H dst 1.
Proof.
intros Hd A O(Om&Rk)Oi Ii Og D;cbn[chkR]in A;apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A]; [exact(YfbH cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(Yfby cell isW(fun _ _=>None)alts inS stat[]H env ie s de 1 dst Hd O Og Ii(Yui s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de 1 dst Hd O Om Ii Rk A ltac:(lia)D);unfold Yfct,Yl1 in*;lia.
Qed.
Lemma entry_sepR {F} H(s:state 64 F)f args vs bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->fcheckR isW alts inS stat rets prel prr rrel f=true -> (forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Yl1 cell H a r) -> (forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) -> (forall jp,In jp(prel f) ->Yfcx cell H jp vs) ->(forall P,In P(prr f) ->YeQC P vs) ->chkR isW alts inS stat rets prel prr rrel(params f)(env0(fun _=>fst al)f)(lr0 prel prr f)[] (ie0A al f)bd=true/\sepH cell H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\iok(ie0A al f)(set_locals ls(dec_clock s)) /\sepR H(lr0 prel prr f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C En Av Fc Sp Ip Pr Pq.
assert(LR:sepR H(lr0 prel prr f)(set_locals ls(dec_clock s))).
{ unfold fcheckR in Fc;destruct En as(vs' &Av' &L&_);rewrite Av in Av';injection Av' as<-;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YSd _ _ Rel)).
set(x0:=set_locals(FEMPTY|++ZIP(MAP fst ps,vs))(dec_clock s)).
assert(PN:forall i,(i<length ps)%nat ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros i Li;unfold x0,pname,params;cbn[locals set_locals];rewrite D;destruct(nth_error ps i)as[[x sh]|]eqn:Ni;[|apply nth_error_None in Ni;lia].
apply Ydhv;[exact Dist|exact Ln|rewrite nth_error_map,Ni;reflexivity]. }
assert(PNx:forall P:plin,forallb(fun t=>Nat.ltb(fst t)(length ps))(snd P)=true ->forall i,In i(map fst(snd P)) ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros P Fb i I;apply in_map_iff in I as([i' a] & <- &I);rewrite forallb_forall in Fb;pose proof(Fb _ I)as Li;apply Nat.ltb_lt in Li;exact(PN i' Li). }
apply andb_true_iff in Fc as(Fc&_);apply andb_true_iff in Fc as(Fp&Fq).
rewrite forallb_forall in Fp,Fq;split.
- intros x L px I Lx;unfold lr0 in I;cbn[fst]in I;apply in_map_iff in I as([j P] &Eq&I);injection Eq as<- <-;cbn[fst snd]in Lx|-*.
pose proof(Fp _ I)as Fj;cbn[fst snd]in Fj;apply andb_true_iff in Fj as(Lj&Ft);apply Nat.ltb_lt in Lj.
change(FLOOKUP(locals x0)(pname f j)=Some(ValWord px))in Lx;rewrite(PN j Lj)in Lx;destruct(Pr _ I px Lx)as(pv&Pv&B).
exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(YeQK x0 f P vs(PNx P Ft));exact Pv.
- intros L I;unfold lr0 in I;cbn[snd]in I;apply in_map_iff in I as(P& <- &I).
destruct(Pq _ I)as(pv&Pv&B);exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(YeQK x0 f P vs(PNx P(Fq _ I)));exact Pv. }
destruct En as(vs' &Av' &L&_);rewrite Av in Av';injection Av' as<-;unfold lookup_code in L;rewrite C in L.
unfold fcheckR,ie0A,env0,pname,params in Fc,Sp,Ip|-*;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
apply andb_true_iff in Fc as(_&Fa).
rewrite forallb_forall in Fa;specialize(Fa al Ial).
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fa as(Idx&Ck);apply andb_true_iff in Idx as(Idx&Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YSd _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply Ydhv;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split;[|split;[|exact LR]]].
- intros x c p I Lk;apply in_map_iff in I as([j r] &Eq&I);injection Eq as<- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(Ydhy _ _ _ j _ Av Lk)as(xe&Nx&Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(Ydhw ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(Ydhx _ _ j _ _ Rel Nj Nv))].
+apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YSd _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] &Eq&I);cbn in Eq;injection Eq as<- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YSd _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(Ydhy _ _ _ j _ Av Nv)as(xe&Nx&Ex).
destruct(Ip j lo' hi' xe I Nx)as(w&Ew&Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
End ProvR2.
Section GlobalR.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv)(lrs:lrE).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkR isW alts inS stat rets prel prr rrel se0 en0 lrs[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rl:sepR H lrs start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckR isW alts inS stat rets prel prr rrel f=true.
Hypothesis HRall:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Hypothesis HRRall:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->forall pb,In pb(rrel f) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Theorem sep_actR_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env lr ix ie,chkR isW alts inS stat rets prel prr rrel se env lr ix ie q=true/\sepH cell H env u/\sepR H lr u/\okIx ix u/\iok ie u/\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkR_sound isW alts inS stat rets prel prr rrel H rb start C Hd HS _ _ HRall HRRall se0 en0 lrs[] []q u Root Ro Rl(okIx_nil _)(YePM _)Rs R).
+intros y sh args tl s Ry;exact(HAall y sh args tl s(Ydhz rb start rb start _ _(reached_root _ _)Ry)).
+intros p s Ry;exact(HGall p s(Ydhz rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se&env&lr&ix&ie&Ap&Op&ORp&Oip&Iip&Sp).
pose proof(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie p f args Ap Here)as Cok.
pose proof En as En0;destruct En0 as(vs&Av&_).
pose proof(HGall p s(Yk1 isW rb start _ _ _ _ A))as Og.
destruct(sep_cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip Og Cok Av)as(Pr&Pq).
unfold cokR in Cok;rewrite Wf in Cok;apply andb_true_iff in Cok as(Cok&_);apply andb_true_iff in Cok as(Cok&_).
apply andb_true_iff in Cok as(Si&Ex);apply existsb_exists in Ex as(al&Ial&Alok);unfold altokR in Alok;apply andb_true_iff in Alok as(Rooms&Ci).
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Yl1 cell H a r).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(YfbH cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env _ s _ r a Hd Op Oix Og P(YePS ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold iargR in P;cbn[fst snd]in P;rewrite N in P.
destruct(lbi ie(snd lr)x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1&P2);apply N.leb_le in P1,P2.
destruct(mmap_nth _ _ _ j x Av N)as(v&_&Ev).
destruct(YeQI ie(snd lr)s x l h v Iip(proj2 ORp)Ae Ev)as(w& -> &Bw);exists w;split;[exact Ev|lia]. }
pose proof(YN _ _ C _ _(Yk1 isW rb start _ _ _ _ A))as Cs.
destruct(entry_sepR isW alts inS stat rets prel prr rrel H s f args vs bd ls rt al Ial Hd Cs En Av(Fall f Si)Bds Iarg Pr Pq)as(Ab&Ob&Sb&Ib&Rb).
refine(sep_chkR_sound isW alts inS stat rets prel prr rrel H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ HRall HRRall _ _ _[]_ q u Ab Ob Rb(okIx_nil _)Ib Sb R).
+intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(Yk1 _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+intros p0 s0 Ry;exact(HGall p0 s0(Yk1 _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actR_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->Ykr de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Yl1 cell H dst(8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actR_sound _ _ _ _ A)as(se&env&lr&ix&ie&Ap&Op&ORp&Oip&Iip&Sp).
exact(sep_storeR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst v Hd Ap K Op ORp Oip Iip(HGall _ _(Yk1 isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actR_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->Yl1 cell H dst 1.
Proof.
intros A D;destruct(sep_actR_sound _ _ _ _ A)as(se&env&lr&ix&ie&Ap&Op&ORp&Oip&Iip&Sp).
exact(sep_byteR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst Hd Ap Op ORp Oip Iip(HGall _ _(Yk1 isW rb start _ _ _ _ A))D).
Qed.
  Theorem sep_actR_wcall b0 e0 q(s:state 64 F)f args vs:act isW rb start b0 e0 q s ->YJ q f args ->extra.OPT_MMAP(eval s)args=Some vs -> (forall jp,In jp(prel f) ->Yfcx cell H jp vs) /\(forall P,In P(prr f) ->YeQC P vs).
Proof.
intros A Here Av;destruct(sep_actR_sound _ _ _ _ A)as(se&env&lr&ix&ie&Ap&Op&ORp&Oip&Iip&Sp).
exact(sep_cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip(HGall _ _(Yk1 isW rb start _ _ _ _ A))(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie q f args Ap Here)Av).
Qed.
End GlobalR.
End SeparatedR.
End QbH9.
Module QbHA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qag Qv3 Qf9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QJ0 LinDom LinRel QIS.
Local Opaque Yi guestAst evaluate dispatcher.
Import QFt QbH8 QbGa QbH9.
Definition Yfcz:renv:=[(strlit "pre_hdr_buf",96)].
Example modexp_check:chkR isWR ralts(fun g=>memb g rS)Yfcz retsR prelR prrR rrelR[] [] ([],[]) [] [] (bodyof mR)=true/\ forallb(fcheckR isWR ralts(fun g=>memb g rS)Yfcz retsR prelR prrR rrelR)rS=true/\root_keeps(bodyof mR)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yfd0 f:memb f rS=true ->fcheckR isWR ralts(fun g=>memb g rS)Yfcz retsR prelR prrR rrelR f=true.
Proof. intro M;pose proof(proj1(proj2 modexp_check))as A;rewrite forallb_forall in A;exact(A f(YsY f _ M)). Qed.
Section Apart7.
Variable cell:word 64.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof mR)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Start:sepG cell H Yfcz start.
Lemma Yfd1 q(u:state 64 F):reached(bodyof mR)start q u ->sepG cell H Yfcz u.
Proof.
intros R g n p I L;assert(J:In(g,n)statT)by(destruct I as[<-|[]];right;right;left;reflexivity).
pose proof(proj2(proj2 modexp_check))as K;unfold root_keeps in K;rewrite forallb_forall in K.
rewrite(proj2(Yaf _ _(YIS _ _ J)_ _ _ _ C(K _ J)R))in L.
exact(Start g n p I L).
Qed.
Lemma Yfd2:sepH cell H[]start.
Proof. intros x c p[]. Qed.
Theorem Yfd3 b0 e0 q(s:state 64 F)f args vs:act isWR(bodyof mR)start b0 e0 q s ->YJ q f args ->extra.OPT_MMAP(eval s)args=Some vs -> (forall jp,In jp(prelR f) ->Yfcx cell H jp vs) /\(forall P,In P(prrR f) ->YeQC P vs).
Proof.
exact(sep_actR_wcall cell isWR ralts _ Yfcz retsR prelR prrR rrelR H(bodyof mR)start[] [] ([],[])C Hd HS HAall(proj1 modexp_check)Yfd1 Yfd2(sepR_nil cell H start)(sok7 start)Yfd0(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 q s f args vs).
Qed.
Ltac pvs Q:=cbv beta iota delta[pval fst snd]in Q;repeat(erewrite YeQu in Q by reflexivity);rewrite YeQt in Q;cbv beta iota delta[option_map fst snd]in Q;apply(f_equal(fun o=>match o with Some z=>z|None=>0%Z end))in Q;cbv beta iota in Q;rewrite<-Q in*.
  Theorem Yfd4 b0 e0 q(s:state 64 F)args vq vr vu vm vv vn vun vvn:act isWR(bodyof mR)start b0 e0 q s ->YJ q(strlit "bn_divmnu")args ->extra.OPT_MMAP(eval s)args=Some[vq;vr;vu;vm;vv;vn;vun;vvn] ->exists m n,vm=ValWord m/\vn=ValWord n/\w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\ (forall p,vq=ValWord p ->Yl1 cell H p(8*w2n m)) /\(forall p,vr=ValWord p ->Yl1 cell H p(8*w2n n)) /\ (forall p,vun=ValWord p ->Yl1 cell H p(8*w2n m+8)) /\(forall p,vvn=ValWord p ->Yl1 cell H p(8*w2n n)).
Proof.
intros A Here Av;destruct(Yfd3 b0 e0 q s _ args _ A Here Av)as(Pr&Pq);rewrite prelR_divmnu in Pr;rewrite prrR_divmnu in Pq.
destruct(Pq _(or_introl eq_refl))as(pv&Pv&B).
destruct vm as[[m]| |],vn as[[n]| |];try(cbn in Pv;discriminate Pv).
pvs Pv.
destruct(Pq _(or_intror(or_introl eq_refl)))as(pv1&Pv1&B1);pvs Pv1.
destruct(Pq _(or_intror(or_intror(or_introl eq_refl))))as(pv2&Pv2&B2);pvs Pv2.
exists m,n;split;[reflexivity|split;[reflexivity|]];split;[lia|split;[lia|split;[lia|]]].
split;[|split;[|split]];intros p ->.
- destruct(Pr _(or_introl eq_refl)p eq_refl)as(pv3&Pw&Bp);pvs Pw;unfold Yfct,Yl1 in*;lia.
- destruct(Pr _(or_intror(or_introl eq_refl))p eq_refl)as(pv3&Pw&Bp);pvs Pw;unfold Yfct,Yl1 in*;lia.
- destruct(Pr _(or_intror(or_intror(or_introl eq_refl)))p eq_refl)as(pv3&Pw&Bp);pvs Pw;unfold Yfct,Yl1 in*;lia.
- destruct(Pr _(or_intror(or_intror(or_intror(or_introl eq_refl))))p eq_refl)as(pv3&Pw&Bp);pvs Pw;unfold Yfct,Yl1 in*;lia.
Qed.
End Apart7.
End QbHA.
Module QbHB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ QsR Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qmp HandlerFam3 Qvw CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI Qky QxC QaQ Qqf Qbe Qq3 CoreSites3 QeS Qc0 Qs9 QsK Qk2 QsR.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qk2 Qy9 QEO QIq QJJ LinDom LinRel QIS QeS.
Local Opaque Yi guestAst evaluate.
Import QOr QbGa QbGb QbGp QbH8 QbH9.
  Section SeparatedL.
Variable cell:word 64.
Lemma sep_asgR_ok {F} H env ie lr(s:state 64 F)y e val:H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR cell H lr s ->eval s e=Some val ->sepR cell H(asgR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii OR E;unfold asgR;destruct(subpat y e)as[c|]eqn:Sp;[|exact(sep_decR_ok cell H env ie lr s y e val Hd O Ii OR E)].
pose proof(YeQN y e c Sp)as ->.
destruct(ent ie(snd lr)_)eqn:En;[|exact(sepR_keep cell H lr(neqv y)s _ OR(fun k K=>Yhx s y val k(YtA y k K)))].
destruct(YdHP s _ _ _ E)as(w&c' &Ew&Ec& ->);cbn[eval]in Ew,Ec;injection Ec as<-.
destruct OR as(Om&Rk).
pose proof(YePi ie(snd lr)s _ _ Ii Rk En(Y1H s _ _ _ _(YePj s _)(YePk s y w Ew)))as Le.
split.
- intros x L px I Lx;apply in_map_iff in I as([x0 L0] &Eq&I);injection Eq as<- <-;apply filter_In in I as(I&Nx);cbn[fst snd]in*.
apply negb_true_iff in Nx;assert(Nxy:x0<>y)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Nx;discriminate Nx).
rewrite Yhx in Lx by(intro Q;exact(Nxy(eq_sym Q))).
destruct(Om x0 L0 px I Lx)as(v&Ev&B);exists v;split;[exact(YeQO s y w c L0 v Ew ltac:(lia)Ev)|exact B].
- intros L I;apply in_map_iff in I as(L0& <- &I);destruct(Rk L0 I)as(v&Ev&B).
exists v;split;[exact(YeQO s y w c L0 v Ew ltac:(lia)Ev)|exact B].
Qed.
Lemma sep_postL_ok {F} H env ie lr p(s t:state 64 F):H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR cell H lr s ->evaluate(p,s)=(None,t) ->sepR cell H(postL env ie p lr)t.
Proof.
intros Hd O Ii OR E;destruct p;try exact(sep_postR_ok cell H ie lr _ s t Ii OR E).
destruct v;[|exact(sep_postR_ok cell H ie lr _ s t Ii OR E)].
destruct(YF2 _ _ _ _ E)as(val&Ev& ->);exact(sep_asgR_ok H env ie lr s _ _ val Hd O Ii OR Ev).
Qed.
  Lemma Yfd5 {F} H j b lr(s u:state 64 F)wj wj':sepR cell H lr s ->(forall k,keeps_local k b=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->FLOOKUP(locals s)j=Some(ValWord wj) ->FLOOKUP(locals u)j=Some(ValWord wj') ->w2n wj'<=w2n wj ->sepR cell H(cdkeep j b lr)u.
Proof.
intros(Om&Rk)K Ls Lu Le.
assert(T:forall L v,lkeep(fun k=>keeps_local k b||bool_decide(k=j))L=true ->(0<=?coefv j L)%Z=true ->leval s L=Some v ->exists v',leval u L=Some v' /\(v'<=v)%Z).
{ intros L v Kp Cn Ev;apply Z.leb_le in Cn.
assert(Kk:forall k,In k(map fst(snd L)) ->k<>j ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k I N;unfold lkeep in Kp;rewrite forallb_forall in Kp;pose proof(Kp k I)as P;apply orb_true_iff in P as[P|P]; [exact(K k P)|apply bool_decide_spec in P;contradiction]. }
rewrite(YeQM s u j wj wj' L v Kk Ls Lu Ev);eexists;split;[reflexivity|nia]. }
split.
- intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I&P);repeat rewrite andb_true_iff in P;destruct P as((Px&PL) &Pc).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v&Ev&B);destruct(T L v PL Pc Ev)as(v' &Ev' &B');exists v';split;[exact Ev'|unfold Yfct in*;lia].
- intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I&P);apply andb_true_iff in P as(PL&Pc).
destruct(Rk L I)as(v&Ev&B);destruct(T L v PL Pc Ev)as(v' &Ev' &B');exists v';split;[exact Ev'|lia].
Qed.
Lemma sep_lkeepW_same {F} H g b lr(s:state 64 F):sepR cell H lr s ->sepR cell H(lkeepW g b lr)s.
Proof.
intro OR;unfold lkeepW;destruct(cdpat g b)as[j|];[|exact(sepR_keep cell H lr _ s s OR(fun k _=>eq_refl))].
destruct(FLOOKUP(locals s)j)as[[[wj]| |]|]eqn:Lj.
- exact(Yfd5 H j b lr s s wj wj OR(fun k _=>eq_refl)Lj Lj(N.le_refl _)).
- destruct OR as(Om&Rk);split.
+intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I&_);exact(Om x L px I Lx).
+intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I&_);exact(Rk L I).
- destruct OR as(Om&Rk);split.
+intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I&_);exact(Om x L px I Lx).
+intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I&_);exact(Rk L I).
- destruct OR as(Om&Rk);split.
+intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I&_);exact(Om x L px I Lx).
+intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I&_);exact(Rk L I).
Qed.
Section ProvL2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Section ActL.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->scratchStart<=H/\exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->forall pb,In pb(rrel f) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma sep_chkL_step se env lr ix ie p(s:state 64 F)q u:lreach b e p s ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->sepH cell H env s ->sepR cell H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\sepH cell H env' u/\sepR cell H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(Ydb b e p s C At)as Cs.
destruct L;cbn[chkL]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+exact(sep_decI_ok cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+exact(sep_decR_ok cell H env ie lr s x e0 val Hd O Ii OR H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Yhx;exact(YtA x k K).
+exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+exact(YGS se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_&A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postL env ie p lr),(ck(fun k=>keeps_local k p)ix),(postSL ie(snd lr)p);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(YfbB cell H env _ s u O);intros k K;exact(YeO k(p,s)K None u H0(or_introl eq_refl)).
+exact(sep_postL_ok H env ie lr p s u Hd O Ii OR H0).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeO k(p,s)K None u H0(or_introl eq_refl)).
+exact(postSL_ok ie(snd lr)p s u Ii(proj2 OR)H0).
+exact(sok_SP se s u So(YHo(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+pose proof(YePR ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok[]g ie s w Ii(Yui s)H0 Gs).
*exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+pose proof(YePR ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Yui s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdiE(F:=F)_ _ _ _ Fx)as(Cl&Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0)))by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(lkeepW g p lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(YfbB cell H env _ s _ O);intros k K;reflexivity.
+exact(sepR_same cell H _ s(dec_clock s)eq_refl(sep_gaddR_ok cell H J _ s true g w(Mono s Ii)(sep_lkeepW_same H g p lr s OR)H0 Pw)).
+exact(Ydhj g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(Yui s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdiE(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:YcML r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(lkeepW g p lr),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkL];rewrite(YdiF _ 7 J Cl),!YdO3,lkeepW_idem;exact A|split;[|split;[|split;[|split]]]]; [apply(YfbB cell H env _ s u O);intros k K;exact(YeO k(p,dec_clock s)K r u Ev NE) |unfold lkeepW;destruct(cdpat g p)as[j|]eqn:Cp; [destruct(cd_step g p j s u w r Cp G Nz Ev Hr)as(wj&wj' &Lj&Lj' &Le);exact(Yfd5 H j p lr s u wj wj' OR(fun k K=>YeO k(p,dec_clock s)K r u Ev NE)Lj Lj' Le) |apply(sepR_keep cell H lr _ s u OR);intros k K;exact(YeO k(p,dec_clock s)K r u Ev NE)] |apply(okIx_keep ix _ s u Oi);intros k K;exact(YeO k(p,dec_clock s)K r u Ev NE) |refine(YdiC _ _ u Cl(YdiJ[](p,dec_clock s)(refT[]g J)r u eq_refl _(Yui _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Yui s)G Nz:iok _(dec_clock s)) |exact(sok_SP se(dec_clock s)u So(YHo(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(YfbB cell H env _ s _ O);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(sepR_keep cell H lr _ s _ OR);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(Y7W key ie s _ Ii);intros k Nk;rewrite Yhx by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(Ydhl se s _ key So);intros x N;rewrite Yhx by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd|None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(YfbB cell H env _ s _ O);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _|- _=>destruct En as(vs0&Av0&_)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YePQ ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(YfbG cell s u _ body ls rt w val Cs En Ar'(proj2(HA key sh _ q s At))Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite Ypo;intro Q;injection Q as<-;unfold Yl1 in*;lia.
+assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)by(intros k Nk;rewrite Yhx by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(sepR_keep cell H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>YtA key k K(eq_sym Q))))as(Om' &Rk').
destruct OR as(Om&Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>pose proof En as En0;destruct En0 as(vs&Av&_);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
*apply(sepRm_app cell);[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as<-.
destruct(YePu ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv& -> &l0&h0&El&_&Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>destruct(YfbG cell s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(proj2(HA key sh _ q s At))Ev)as(pp& -> &Bd)end.
intros x L px[Eq|[]];injection Eq as<- <-;rewrite Ypo;intro Q;injection Q as<-.
exists l0;split;[rewrite(YeQ0 s _ La(fun k I=>Kk k(fun Q=>YeQ1 key La k M I(eq_sym Q))));exact El|unfold Yfct,Yl1 in*;lia].
*apply YeQH;[|exact Rk'].
refine(YeQG ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w&pv& -> &Pv&B);exists w,pv;split;[apply Ypo|split;assumption].
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
*lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w& -> &Bw)end.
assert(Ii':iok ie(set_locals(locals s)u))by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(Ydi9 key(lo,hi)ie _ w Ii' Bw).
*apply(Y7W key ie s _ Ii);intros k Nk;rewrite Yhx by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YGS se _ key sh val So' Hs)end.
Qed.
Theorem sep_chkL_sound se env lr ix ie q(u:state 64 F):chkL isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->sepH cell H env e ->sepR cell H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\sepH cell H env' u/\sepR cell H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' &env' &lr' &ix' &ie' &A' &O' &OR' &Oi' &Ii' &S');exact(sep_chkL_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActL.
Lemma sep_storeL_site {F} H se env lr ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->Ykr de=None ->sepH cell H env s ->sepR cell H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Yl1 cell H dst(8*LENGTH(flatten v)).
Proof.
intros Hd A K O(Om&Rk)Oi Ii Og So D V;cbn[chkL]in A;rewrite K in A;destruct(vsz se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(YdiK se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A]; [exact(YfbH cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(Yfby cell isW(fun _ _=>None)alts inS stat[]H env ie s de(8*n)dst Hd O Og Ii(Yui s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia)D);unfold Yfct,Yl1 in*;lia.
Qed.
End ProvL2.
End SeparatedL.
End QbHB.
Module QbHC.
Import Base.
Import words.
Import finite_map.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qca Qk2 QbI QJ Qab QcI SiteTracker Qq3 SiteEm QN QT.
Open Scope N_scope.
Import QOj QbGa QJV.
Local Opaque Yi evaluate.
Definition Yfd6 {F}(en:state 64 F)(a:word 64)(H:N):Prop:=forall de dv s dst v,lreach Y1f en(panLang.Store de dv)s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Yl1 a H dst(8*LENGTH(flatten v)).
Theorem Yfd7 {F}(en t:state 64 F)a r H:code en=Yi ->H<dimword 64 ->Yfd6 en a H ->evaluate(Y1f,en)=(r,t) ->memory t a=memory en a.
Proof.
intros Code Hd Bound Run.
destruct ProofBatch0072.QOj.bn_division_sites_checked as(Root&NoBytes&Checked).
destruct dvC_ok as(_&Closed&Stores).
assert(Scope:forall p(s:state 64 F),reached Y1f en p s ->lreach Y1f en p s \/exists g,In g dvC/\In p(subs(bodyof g))).
{ intros p s R;exact(YdiV Y1f en dvC Code(fun f I=>YsY f dvC(proj1(forallb_forall _ _)Root f I)) (fun g f Ig I=>YsY f dvC(proj1(forallb_forall _ _) (proj1(forallb_forall _ _)Closed g Ig)f I))p s R). }
assert(Layout:YfJ Y1f en a).
{ split.
- intros de dv s dst v R D V.
destruct(Scope _ _ R)as[L|(g&G&I)].
+destruct(Bound _ _ _ _ _ L D V)as(Fit& [Low|High]);[apply Y1M;exact Low|apply YeLJ;lia].
+exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N.
- intros de dv s dst R D;exfalso.
destruct(Scope _ _ R)as[L|(g&G&I)].
+pose proof(proj1(forallb_forall _ _)NoBytes _(lreach_sub _ _ _ _ L))as N;discriminate N.
+pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N. }
exact(Yh0 Y1f en a Code Layout(Y1f,en) (reached_root _ _)Checked r t Run).
Qed.
End QbHC.
Module QbHD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ QsR Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 QsR.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qk2 Qy9 LinDom LinRel.
Import Qca QOj QOG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbCD QbH8 QbH9 QbHB QbGa QbHC.
Theorem Yfd8 {F}(a:word 64)(en:state 64 F)(H:N)q r m n un vn:code en=Yi ->H<dimword 64 ->FLOOKUP(locals en)vq=Some q ->FLOOKUP(locals en)vr=Some r ->FLOOKUP(locals en)vm=Some(ValWord m) ->FLOOKUP(locals en)vn'=Some(ValWord n) ->FLOOKUP(locals en)vun=Some un ->FLOOKUP(locals en)vvn=Some vn ->w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 -> (forall p,q=ValWord p ->Yl1 a H p(8*w2n m)) ->(forall p,r=ValWord p ->Yl1 a H p(8*w2n n)) -> (forall p,un=ValWord p ->Yl1 a H p(8*w2n m+8)) ->(forall p,vn=ValWord p ->Yl1 a H p(8*w2n n)) ->Yfd6 en a H.
Proof.
intros C Hd Lq Lr Lm Ln Lun Lvn Nm N1 M4 Bq Br Bun Bvn de dv s dst v R D V.
destruct dv_ok as(Ck&Na&No).
assert(HA:forall y sh args tl(s0:state 64 F),lreach Y1f en(DecCall y sh(strlit "alloc")args tl)s0 ->scratchStart<=H/\exists hp,FLOOKUP(globals s0)(strlit "heap_ptr")=Some(ValWord hp) /\w2n a+8<=w2n hp<=scratchStart).
{ intros y sh args tl s0 R0;exfalso;pose proof(proj1(forallb_forall _ _)Na _(lreach_sub _ _ _ _ R0))as X.
unfold YeQW in X;rewrite(proj2(bool_decide_spec _)eq_refl)in X;discriminate X. }
assert(HG:forall p(s0:state 64 F),lreach Y1f en p s0 ->sepG a H[]s0)by(intros p s0 _ g c p0[]).
assert(OR:sepR a H dv_lr en).
{ split.
- intros x L px I Lx;cbn[dv_lr fst In]in I.
destruct I as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as<- <-.
+rewrite Lq in Lx;injection Lx as Eq;pose proof(Bq _ Eq);unfold Yl1 in*;unfold Yfct;exists(8*Z.of_N(w2n m))%Z;split;[exact(YePa en 8(lx vm)_(YePk en vm m Lm))|lia].
+rewrite Lr in Lx;injection Lx as Eq;pose proof(Br _ Eq);unfold Yl1 in*;unfold Yfct;exists(8*Z.of_N(w2n n))%Z;split;[exact(YePa en 8(lx vn')_(YePk en vn' n Ln))|lia].
+rewrite Lun in Lx;injection Lx as Eq;pose proof(Bun _ Eq);unfold Yl1 in*;unfold Yfct;exists(8+8*Z.of_N(w2n m))%Z;split; [exact(YePZ en(lconst 8)(lscale 8(lx vm))_ _(YePj en 8)(YePa en 8(lx vm)_(YePk en vm m Lm)))|lia].
+rewrite Lvn in Lx;injection Lx as Eq;pose proof(Bvn _ Eq);unfold Yl1 in*;unfold Yfct;exists(8*Z.of_N(w2n n))%Z;split;[exact(YePa en 8(lx vn')_(YePk en vn' n Ln))|lia].
- intros L I;cbn[dv_lr snd In]in I;destruct I as[<-|[<-|[]]].
+exists(Z.of_N(w2n n)-Z.of_N(w2n m))%Z;split;[exact(Y1H en(lx vn')(lx vm)_ _(YePk en vn' n Ln)(YePk en vm m Lm))|lia].
+exists(1-Z.of_N(w2n n))%Z;split;[exact(Y1H en(lconst 1)(lx vn')_ _(YePj en 1)(YePk en vn' n Ln))|lia]. }
assert(Ii:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as<- <- <-;[exists m|exists n];split;try assumption;lia. }
destruct(sep_chkL_sound a(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR H Y1f en C Hd HA HG(fun s0 f args body ls rt val u ie lo hi _ _ Rt=>ltac:(discriminate Rt))(fun s0 f args vs body ls rt val u _ _ _ _ pb I=>ltac:(destruct I)) [] []dv_lr[]dv_ie _ _ Ck(fun x c p I=>ltac:(destruct I))OR(okIx_nil _)Ii(fun x sh G=>ltac:(discriminate G))R)as(se&env&lr&ix&ie&A&O&ORs&Oi&Is&So).
assert(K:Ykr de=None).
{ pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ R))as X;cbn[YeQX]in X;destruct(Ykr de);[discriminate X|reflexivity]. }
exact(sep_storeL_site a(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR H se env lr ix ie de dv s dst v Hd A K O ORs Oi Is(HG _ _ R)So D V).
Qed.
Theorem Yfd9 {F} a(s:state 64 F)args body ls rt q r u m v n un vn(H:N):code s=Yi ->H<dimword 64 ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->extra.OPT_MMAP(eval s)args=Some[q;r;u;ValWord m;v;ValWord n;un;vn] ->w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 -> (forall p,q=ValWord p ->Yl1 a H p(8*w2n m)) ->(forall p,r=ValWord p ->Yl1 a H p(8*w2n n)) -> (forall p,un=ValWord p ->Yl1 a H p(8*w2n m+8)) ->(forall p,vn=ValWord p ->Yl1 a H p(8*w2n n)) ->forall res t,evaluate(body,set_locals ls(dec_clock s))=(res,t) ->memory t a=memory s a.
Proof.
intros Code Ha(vs&Args&Look&_)Ops Nm N1 M4 Bq Br Bun Bvn res t Run.
rewrite Ops in Args;injection Args as<-;rewrite Code in Look.
destruct(division_lookup _ _ _ _ _ _ _ _ _ _ _ Look)as(-> & ->).
set(en:=set_locals _(dec_clock s))in Run.
assert(Ce:code en=Yi)by exact Code.
assert(Bd:Yfd6 en a H).
{ apply(Yfd8 a en H q r m n un vn Ce Ha);try reflexivity;assumption. }
exact(Yfd7 en t a res H Ce Ha Bd Run).
Qed.
End QbHD.
Module QbHE.
Import QQi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QFt QJ0 Qf9 Qk2 LinRel QFE QKJ QLB QLY Qr8 QzX Qap QG0 QEr QJ Qaf QN QT QG Qq3 SiteEm QU.
Open Scope N_scope.
Local Opaque evaluate.
Import QBR QbH8 QbGa QbH9 QbHA Q6D QadA QbGr QbHD.
Local Opaque Yi.
Local Lemma YfdA {F} (a:word 64)(s:state 64 F)args vs i j dx ex dst len:extra.OPT_MMAP(eval s)args=Some vs ->nth_error args i=Some dx ->nth_error args j=Some ex ->eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->Yfcx a scratchStart(i,(0%Z,[(j,1%Z)]))vs ->Yl1 a scratchStart dst(w2n len).
Proof.
intros Map D L EvalD EvalL Room.
pose proof(ProofBatch0073.QBR.evaluated_nth _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(ProofBatch0073.QBR.evaluated_nth _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeQu vs j 1%Z[]len AtL),YeQt in PV.
cbn[option_map]in PV;injection PV as<-.
change(Yfct a scratchStart dst(0+(1*Z.of_N(w2n len)+0))%Z)in Fit.
apply Yfcu;rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.
Local Lemma YfdB {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->Yfcx a scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->YpO a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0073.QBR.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0073.QBR.memcpy_decl))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(YdG s(strlit "memcpy")[dst;src;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter ProofBatch0073.QBR.memcpy_decl eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(YdG s(strlit "memcpy")[dst;src;size]_ ls rt _ _ _ 2%nat(strlit "n")size Code Enter ProofBatch0073.QBR.memcpy_decl eq_refl eq_refl)as(len&_&EvalL&Count).
pose proof(YfdA a s _ vs 0%nat 2%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits;unfold Yl1 in Fits.
apply(YHM s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YdN5(set_locals ls(dec_clock s))base(w2n len)a Base Length ltac:(pose proof ProofBatch0073.QBR.Yq3;lia)ltac:(pose proof ProofBatch0073.QBR.Yq3;lia)ltac:(lia)).
Qed.
Local Lemma YfdC {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->Yfcx a scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->YpO a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0073.QBR.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0073.QBR.memzero_decl))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(YdG s(strlit "memzero")[dst;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter ProofBatch0073.QBR.memzero_decl eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(YdG s(strlit "memzero")[dst;size]_ ls rt _ _ _ 1%nat(strlit "n")size Code Enter ProofBatch0073.QBR.memzero_decl eq_refl eq_refl)as(len&_&EvalL&Length).
pose proof(YfdA a s _ vs 0%nat 1%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits;unfold Yl1 in Fits.
apply(YHM s _ _ _ ls rt a Code Enter).
refine(YdAh(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof ProofBatch0073.QBR.Yq3;lia.
- pose proof ProofBatch0073.QBR.Yq3;lia.
- lia.
Qed.
Local Lemma YfdD {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->Yfcx a scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->YpO a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0073.QBR.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0073.QBR.buffer_decl))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];cbn[length]in Count;try lia.
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;out]body ls rt _ _ _ 4%nat(strlit "out")out Code Enter ProofBatch0073.QBR.buffer_decl eq_refl eq_refl)as(dst& -> &EvalD&Dst).
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 3%nat(strlit "size")size Code Enter ProofBatch0073.QBR.buffer_decl eq_refl eq_refl)as(n&_&EvalL&Size).
apply(YHM s _ _ _ ls rt a Code Enter).
exact(Yfc5 s _ _ ls rt a Code Enter size out dst n eq_refl eq_refl EvalL EvalD(YfdA a s _ vs 4%nat 3%nat out size dst n Map eq_refl eq_refl EvalD EvalL Room)).
Qed.
Import Qayq QbEq QbI QJV Qrv.
Theorem YfdE {F}(caller:state 64 F)args ls rt ev c:code caller=Yi ->QJ.entry_call caller mR args(bodyof mR)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof mR)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->sepG c scratchStart Yfcz en ->YpO c caller(bodyof mR)ls.
Proof.
intros C Entry Ev Fr Below en HAall Statics res last RunAll Flow.
pose proof ProofBatch0073.QBR.modular_portable as Port.
pose proof ProofBatch0073.QBR.Yq3 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
refine(YeR3 isWR(bodyof mR)en c Ce(checked_callee _ _ _ _ _ _ C Entry) (YeR7 _ _ _ _ _ _ C Port Entry)_ _ res last RunAll _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Ykr de)as[k|]eqn:K end.
*exact(YeR9 caller s mR args(bodyof mR)ls rt _ _ k dst v ev c C Port Entry Ev(Yk1 _ _ _ _ _ _ _ A)Fr Out K D V).
*destruct(sep_actR_store c isWR ralts _ Yfcz retsR prelR prrR rrelR scratchStart(bodyof mR)en[] [] ([],[])Ce Hd(N.le_refl _)HAall(proj1 modexp_check) (Yfd1 c scratchStart en Ce Statics)(Yfd2 c scratchStart en)(sepR_nil c scratchStart en)(sok7 en)Yfd0(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 _ _ s dst v A K D V)as(Fit& [Under|Over]); [apply Y1M;exact Under|apply YeLJ;lia].
+intros dst D E;destruct(sep_actR_byte c isWR ralts _ Yfcz retsR prelR prrR rrelR scratchStart(bodyof mR)en[] [] ([],[])Ce Hd(N.le_refl _)HAall(proj1 modexp_check) (Yfd1 c scratchStart en Ce Statics)(Yfd2 c scratchStart en)(sepR_nil c scratchStart en)(sok7 en)Yfd0(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 _ _ s dst A D)as(_& [Under|Over]); [subst c;pose proof(YeOk dst);lia|exact(YeLK c dst Over E)].
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ en C _ _ AtSite)as Cs.
pose proof(YWD isWR(Qf9.bodyof mR)en rS ProofBatch0073.QBR.modular_helpers b be p s f actual C ProofBatch0073.QBR.modular_helpers_checked At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(Yfd3 c scratchStart en Ce Hd(N.le_refl _)HAall Statics b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold ProofBatch0073.QBR.modular_helpers in Checked;apply orb_true_iff in Checked as[Heap|Other].
+intros r out Run _;exact(YeRJ s out f actual bd als art r Cs Heap Enter Run c).
+apply YsY in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YEF caller mR args _ ls rt ev C Port Entry Ev _ _ AtSite)as Current.
apply(YHM s _ _ _ als art c Cs Enter).
exact(YfUZ s actual bd als art ev c Cs Current Enter Fr Out).
*exact(YfdD s actual vs bd als art c Cs Enter Operands(Relative _(or_introl eq_refl))).
*exact(YfdB s actual vs bd als art c Cs Enter Operands(Relative _(or_introl eq_refl))).
*exact(YfdC s actual vs bd als art c Cs Enter Operands(Relative _(or_introl eq_refl))).
*pose proof(ProofBatch0073.QBR.entered_values_length s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ ProofBatch0073.QBR.division_decl))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];cbn[length map]in Arity;try lia.
destruct(Yfd4 c scratchStart en Ce Hd(N.le_refl _)HAall Statics b be p s actual q r u m v n un vn At Called Operands)as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
intros rr t Run _;exact(Yfd9 c s actual bd als art q r u mw v nw un vn scratchStart Cs Hd Enter Operands Order Pos Limit Q R Un Vn rr t Run).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbHE.
Module QbHF.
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
Import QT QN Qae Qad QcB QaB QQ.
Import list.
Import QJ Qag Qav Qqp Qdc QaS Qaq Qak ProtectedGlobal QaM QaA.
Import extra.
Import Parameters.
Import QkH Qmo Qbq Qar QzR Qbs QG Qak QZl Qab Qaxc Qaxd.
Open Scope N_scope.
Import QazC Qv3 Qaf QcA QJD Qaxb Qji.
Definition header_key:=strlit "pre_hdr_buf".
Local Example header_kept:keeps_key header_key(sallow header_key)YGq=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YfdF {F}(s t:state 64 F)ret:mapped s ->YZ s ->evaluate(Yh guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->exists hdr hp,FLOOKUP(globals t)header_key=Some(ValWord hdr) /\Yn t hp/\ w2n hdr+96<=w2n hp<=w2n Yy.
Proof.
intros M A Run;destruct YeJF as(Checked&Good).
destruct(YeJC _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u&last&Path&At&_&Tail).
destruct(Ykq _ _ _ _ _ Path _ _ Tail)as(z&Same&Exit);rewrite Run in Same;injection Same as<-.
destruct(YfS _ _ _ _ _ Path)as(c&Prefix&SameGlobals).
destruct(Yag4 YA8 YK5 _[]Good s c None M A(fun k I=>False_rect _ I)Prefix Logic.I)as(key&fp&sp& (H&_) &Base&Limit&_&_&_&Al&_).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YaG(Ymm YeE 32)_ u last ret eq_refl Tail)as(b&Key&Rest).
destruct(Ytu u b YeE 32 key C H Limit eq_refl Key)as(Grow&High&_&G).
set(next:=Yac key(n2w 32))in*.
destruct(YaG(Ymm(strlit "pre_hdr_buf")96)_ b last ret eq_refl Rest)as(y&Header&End).
assert(P:Yn b next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Ytu b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' &High' &_&G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
exists next,(Yac next(n2w 96));split;[|split].
- change(FLOOKUP(globals(Yj t))header_key=Some(ValWord next));rewrite Exit;change(FLOOKUP(globals y)header_key=Some(ValWord next));unfold header_key;rewrite G',FLOOKUP_UPDATE;reflexivity.
- change(Yn(Yj t)(Yac next(n2w 96)));rewrite Exit;change(Yn y(Yac next(n2w 96)));unfold Yn;rewrite G',!FLOOKUP_UPDATE;reflexivity.
- lia.
Qed.
Lemma YfdG {F}(s t:state 64 F):mapped s ->YZ s ->evaluate(YT6,s)=(None,t) ->exists hdr hp,FLOOKUP(globals t)header_key=Some(ValWord hdr) /\Yn t hp/\w2n hdr+96<=w2n hp<=w2n Yy.
Proof.
intros M A Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&z&Args&Look&Ev&_& ->).
assert(Fn:FLOOKUP Yi(strlit "evm_init")=Some([],(Yh guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(YfdF(set_locals ls(dec_clock s))z v M A Ev).
Qed.
Theorem YfdH {F}(s t u:state 64 F)p:mapped s ->YZ s ->evaluate(YT6,s)=(None,t) ->reached YGq t p u ->YeWk p=true ->exists hdr,FLOOKUP(globals u)header_key=Some(ValWord hdr) /\YaJ(w2n hdr+96)(globals u).
Proof.
intros M A Run At Mark;destruct(YfdG s t M A Run)as(key&hp&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;split.
- rewrite(proj2(Yaf _ _(YIS header_key 96(or_intror(or_intror(or_introl eq_refl))))_ _ _ _ Ct header_kept At));exact K.
- refine(Yom YGq t(w2n key+96)Ct _ YeWk(proj2 block_key_marks)Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaR _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Lemma YfdI {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YeWk Y5C a&&arena_check YA8 a)xs=true ->mapped e ->YZ e ->YeWk p=true ->reached(YS1 xs)e p u ->exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaJ(w2n key+96)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YeWm YT6 YGq e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
exact(YfdH e t u p M A Run R Mark).
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(YeWm a(YS1 rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
exact(IH mid Rest(YI _ _ _ _ Run M)(YwS YA8 YK5 _ Good e mid None M A Run Logic.I)Mark R).
Qed.
Theorem YfdJ {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YeWk p=true ->reached QG.entry_call start p u ->exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaJ(w2n key+96)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq YgO(YS1 YeJL))en p u)in Tail.
destruct(YeWm YgO _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
exact(YfdI YeJL mid u p ltac:(vm_compute;reflexivity)(YI _ _ _ _ Mem M)(Yzy en mid M Base Mem)Mark Rest).
Qed.
End QbHF.
Module QbHG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa6 QbW QbG Qg8 QaA Qak QQ QY Qdi QaX QG.
Import SourceSemantics.
Import Qah Qfq QaT QG.
Import Qv3 Qaw QcB QnI QaB QfX Qfn.
Local Opaque guestAst Yi evaluate.
Import QbHF.
Theorem YfdK input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yev st ->exists bs,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\ exists hdr,FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n bs.
Proof.
intros D Site;set(start:=set_clock k s0)in*.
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
set(root:=Yh guestFn_state_init)in*.
destruct(Yhh _ _ _ _ block_factory_position root _ _ last v(reached_root _ _)Run)as(u&stop&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ E At)as Creation.
assert(AllocAt:reached QG.entry_call start(Ymm(strlit "bs")80)u).
{ eapply reached_child;[exact Creation|apply seq_left_run]. }
destruct(YfdJ start u(Ymm(strlit "bs")80)M(Yaa _ _ _ D)eq_refl AllocAt)as(hdr&Header&bs&Ptr&Low&High).
pose proof(YN _ _(proj1 M)_ _ Creation)as Cu.
destruct(YaG(Ymm(strlit "bs")80)YB7 u stop v eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytu u mid _ 80 bs Cu Ptr High eq_refl Alloc)as(_&_&_&Gl).
destruct(YsJ _ _ _ _ _ Path _ _ Whole)as(z&All&Keep).
change(evaluate(root,set_locals ls(dec_clock pre))=(Some(panSem.Return v),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as G;change(globals last=globals stop)in G.
exists bs;change(globals(set_locals(locals pre)last))with(globals last);rewrite G.
split.
- assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
rewrite(Yao _ _(proj1 QnI.block_pointer_after_init) (YB7,mid)Cm ltac:(vm_compute;reflexivity)_ _ Init).
cbn[snd];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exists hdr;split;[|exact Low].
assert(Member:List.In(header_key,96)statT)by(right;right;left;reflexivity).
assert(Checked:root_keeps YRl=true)by(vm_compute;reflexivity).
unfold root_keeps in Checked;rewrite forallb_forall in Checked.
rewrite(Yao _ _(YIS _ _ Member)(YRl,u)Cu(Checked(header_key,96)Member)_ _ Whole).
exact Header.
Qed.
End QbHG.
Module QbHH.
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
Import QT QN QG QJ Qap.
Open Scope N_scope.
Import Qab Qaj QbGK.
Import QbGL Q8K QaQ Qf5 Qta QzX Qaq Qf9 QMO QaS Qaf Qae Qca.
Local Opaque evaluate Yi.
Definition YfdL {F}(head:state 64 F)(floor a:word 64):Prop:=forall site s args ls rt p f actual als art,reached(Yh guestFn_frame_start)head site s ->YJ site(strlit "run_precompile")args ->QJ.entry_call s(strlit "run_precompile")args Yia ls rt ->let en:=set_locals ls(dec_clock s)in reached Yia en p en ->YJ p f actual ->Yqy f=true ->QJ.entry_call en f actual(Qf9.bodyof f)als art ->let entry:=set_locals als(dec_clock en)in code entry=Yi ->Yx entry=Yx head -> (forall z y sh xs tail,reached(Qf9.bodyof f)entry(DecCall y sh(strlit "alloc")xs tail)z ->exists hp,Yn z hp/\ w2n floor<=w2n hp<=scratchStart) ->YpO a en(Qf9.bodyof f)als.
Lemma YfdM {F}(head:state 64 F)floor a:code head=Yi ->YaJ(w2n floor)(globals head) ->YfdL head floor a ->Yfab head a.
Proof.
intros C Init Keep site s args ls rt r t Reach Here Call Same Run Flow.
pose proof(YN _ _ C _ _ Reach)as Code.
set(en:=set_locals ls(dec_clock s))in*.
refine(YfEs en t r(Yjx a(memory s a))Code _ Run Flow _);[|reflexivity].
intros p z f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(Yfae en z p f actual Code At Called Name)as Origin;subst z.
pose proof(Qca.entry_body en f actual bd als art Code Enter)as ->.
refine(Keep site s args ls rt p f actual als art Reach Here Call At Called Name Enter Code Same _).
intros z y sh xs tail Visit.
refine(YeP6(set_locals als(dec_clock en))z f _ y sh xs tail Name Code _ Visit).
change(YaJ(w2n floor)(globals s)).
assert(G:globals s=globals head)by exact(f_equal snd Same);rewrite G.
exact Init.
Qed.
End QbHH.
Module QbHI.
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
Import QT QN QG QJ Qap.
Open Scope N_scope.
Import QaG Qab QY QbGK.
Import QaQ Qta Qaq Qf9 Qaf Qae Qca.
Import QbGP Qan Qk2 QMH QbGT QNz.
Local Opaque evaluate.
Import Qv3 Qag QbGU.
Import QbGY Qbd QnI QaW QbGZ QbGd QZE QcI QbGg QbGh QbI QbGm QbGn QbGo QbGt QbGw QbGu QwS QbGx QbH0 QNd QbH7 QbH6 QbBx QbHE QJ0 QbHG QbHF QbGa QbHA QbHH.
Local Lemma remaining_cases name:List.In name Yfba ->name=Yfbp \/List.In name Yfbu \/name=Y1R \/name=Y0E \/name=pR \/name=mR.
Proof.
unfold Yfba,Yfbp,Yfbu,Y1R,Y0E,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.
  Theorem YfdN input ctxt s0 k f s head child bs hp a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh f)s -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached(Yh f)s(Yh guestFn_frame_start)head ->YF head child ->YH child ->FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) ->Yn head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->Yfab head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Name Ptr High Above Bound.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbGZ.quiet_after_init as(Closed&Init&Static&Delegate&K).
assert(Bad:YfA Yeg ProofBatch0085.QbGZ.Yfb9 ProofBatch0085.QbGZ.YfbA(Yh f)=false)by(destruct Kind as[->| ->];assumption).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&Q&InitAt&Path).
pose proof(Yc7 Yeg _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Yfb8 input ctxt s0 k st D InitAt)as(base&Bs&Front&Rooms).
pose proof(YN _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as<-.
assert(HeadRooms:YJe head(w2n a)).
{ refine(Yfaw _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(YfdM head hp a(YN _ _ C _ _ Root) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)High)))_).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:YF entry child)by(unfold YF;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YJe handler(w2n a))by(unfold YJe;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply reached_trans;[exact Site|];eapply reached_trans;[exact Reach|].
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(call_child site u _ args _ ls rt Here Dispatch))At). }
assert(Mark:YO3 p=true).
{ destruct p;cbn[YJ]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeP4 input ctxt s0 k p entry D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qf9.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfaj entry actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yh guestFn_frame_start)head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(YeS4 input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(Yfax head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YGg entry h x pad)by(unfold YGg;rewrite G;exact RG).
assert(B:Qf9.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfau entry actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:YfJ(Qf9.bodyof b2R)handler a).
{ refine(YfbU entry actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yh0 _ handler _ Code Full(Qf9.bodyof b2R,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfbb name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
destruct(YePE input ctxt s0 k st _ head D InitAt ToHead)as(ws&digitBase&Ws&Bs' &Fit).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)ToHead))in Bs'.
rewrite Bs in Bs';injection Bs' as<-.
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,reached(Qf9.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yn z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(Yfbo Yfbs kzg_in entry actual als art child a(proj1 kzg_check)Yfbt M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfcC entry name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(Yh0 _ handler _ Code Full(Qf9.bodyof name,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(YfcO entry actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeP8 input ctxt s0 k p entry D Caller Mark)as(_&Layout).
exact(Yfca entry actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(Yfcs entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfFh input ctxt s0 k p entry D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p entry) (call_child p entry _ actual _ als art Called Enter))VisitZ).
- destruct(YfdK input ctxt s0 k st D InitAt)as(headerBase&Bs' &hdr&Header&Limit).
rewrite Bs in Bs';injection Bs' as<-.
assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yaf _ _(YIS _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(YfdE entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold Yl1;lia. }
assert(Full:YfJ(Qf9.bodyof name)handler a).
{ refine(YfbZ entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yh0 _ handler _ Code Full(Qf9.bodyof name,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End QbHI.
Module QbHJ.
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
Import QT.
Open Scope N_scope.
Import QQ Qap Qa2 Qpy Qa7 QJ Qlk QaM QmC Qbr.
Import alignment.
Import Qac QY Qar Qah Qaa QG QJ.
Import SourceSemantics Parameters.
Import Qae.
Import QdJ ProtectedGlobal Qat Qa9.
Import QdE Qq8 QTa QeU QbGH QbGI Qan QbGK.
Theorem YfdO input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->Ykn ev rec tail ->Yff s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydk s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Ymc s ->w2n YG<=w2n bs ->exists head child cr,reached Ybn s(Yh guestFn_frame_start)head/\ YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ Yff head bs pl rows n bo arr tx log builder rootmsg fence first/\ Ygl head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b/\ ((forall hp,Yn head hp ->w2n hp<=scratchStart ->forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->Yfab head addr) ->YdfB t bs pl rows n bo arr tx log builder rootmsg fence first).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run Q Floor.
destruct(YfaY input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run Q)as(head&last&out&child&cr&R&Fr&Sep&Low&Gap&Ih&Live&Quiet&Body&End&St&Finish).
exists head,child,cr;split;[exact R|split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact Ih|split;[exact Live|]]]]]].
intro Calls;apply Finish.
pose proof(reached_trans _ _ _ _ _ _ Site R)as At.
apply(YfaX input ctxt s0 k head last out bs pl rows n bo arr tx log builder rootmsg fence first D At Ih Floor Body).
intros hp Ptr Roof addr Above Below.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(proj1 Live)as(Active&Cur&Empty&_).
refine(Yfad head last child cr out addr(path_mapped _ _ _ _ M At)Empty Active Cur Fr Gap _ Quiet(Calls hp Ptr Roof addr Above Below)Body).
destruct Fr as(Base&Fit&_);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst addr;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst addr;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbHJ.
Module QbHK.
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
Import QT.
Open Scope N_scope.
Import Qap Qa2 Qpy Qa7 QJ Qlk QaM QmC Qbr.
Import alignment.
Import QY Qar QG QJ.
Import SourceSemantics Parameters.
Import QdJ ProtectedGlobal Qat Qa9.
Import Qq8 QTa QeU Qan QbHI QbHJ.
  Theorem YfdP input ctxt s0 k f caller s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh f)caller -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached(Yh f)caller Ybn s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->Ykn ev rec tail ->Yff s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydk s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Ymc s ->w2n YG<=w2n bs ->YdfB t bs pl rows n bo arr tx log builder rootmsg fence first.
Proof.
intros D start Site Kind Into Ev Arenas Ar Geo Ix G Run Q Floor.
destruct(YfdO input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D(reached_trans _ _ _ _ _ _ Site Into)Ev Arenas Ar Geo Ix G Run Q Floor)as(head&child&cr&R&Fr&Low&Gap&Ih&Live&Finish).
apply Finish;intros hp Ptr High addr Above Below.
destruct Live as((Active&_) &Tables&_).
destruct Tables as(h&old&fresh&warm&_&_&_&_&_&_&_&_&Name&_).
exact(YfdN input ctxt s0 k f caller head child bs hp addr D Site Kind(reached_trans _ _ _ _ _ _ Into R)Active Fr Name Ptr High Above Below).
Qed.
End QbHK.
Module QbHL.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qaa Qdf Qac QhI Qan QgP Qag QbY Qab Qaz Qat Qcd QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qcd QCh Qacd Qaco Qap QjU Qb2 QBp Q6X Qx5 QaJ Qbh Qaz Qx1 QgY Qf8.
Local Opaque guestAst Yi evaluate.
Import Q6t Qajj Qaco QjU Qb2 Qajp QBp Qbv Qap Q6X Qx5.
Lemma ordered_region_links {F}(s t:state 64 F)child msg(fence first:word 64):YH child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first -> (forall a,w2n child<=w2n a ->memory t a=memory s a) -> (forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->Ybi s child msg ->Ybi t child msg.
Proof.
intros(Hi&Fit&Al)Lo End Above Below Links.
assert(C:forall i,i<280 ->load_table(memory t)child i=load_table(memory s)child i).
{ intros i Small;unfold load_table;f_equal;apply Above;rewrite Yq by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Small;unfold load_table;f_equal;apply Below;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
unfold Ybi in*;rewrite !C,!B by lia;exact Links.
Qed.
Import QbFr QbA9 QbFn.
Theorem YfdQ {scope:prog 64} input ctxt s0 k sys en ex ef target value child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yd5 ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->YH child ->Ybi ex child msg ->YfF ex floor child a b ->w2n bs<=w2n(Yo a) ->w2n bs<=w2n(Yo b) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->exists next,YfF ef next child a b.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Fr Links Rows LA LB Run.
set(buf:=YE bs).
pose proof(reached_trans _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables&C&A&Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7u _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Rm:Yak mark bs pl rows n bo arr tx log builder msg fence first)by(eapply Ycu;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
pose proof(Y6R mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yj5 ex mark _ _ Entry C) (or_introl eq_refl)eq_refl Mm Addr Mark)as Ca.
pose proof(YdcI input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr&Cr&Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi&Fit)|(H&_)];[left;auto|right;exact H]. }
assert(Sm:FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp))by(change(FLOOKUP(globals(Yj mark))(strlit "scratch_ptr")=Some(ValWord sp));now rewrite Entry).
pose proof(YoC ex mark _ _(f_equal(@memory _ _)Entry)Links)as Lm.
destruct(YfZb input ctxt s0 k sys en mark after result target rv child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(reached_trans _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Sm Cap Fr Lm(Yi5 ex mark _ _ _ _ Entry Rows)LA LB Floor U P Time Tail)as(hr&RowR).
pose proof Rr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&Fence&Msg&First&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y1Z start lookup next M(Yaa _ _ _ D)Root Hn)as An.
destruct(Ym5 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof Tables as(h0&o&f&w&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Rk:Yak lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(YXQ result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
assert(Lr:Ybi result child msg).
{ apply(ordered_region_links mark result child msg fence first Fr Fence Msg);[| |exact Lm].
- intros cell Bound;apply(Yf4h input ctxt s0 k sys en mark after result target rv cell sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(reached_trans _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Sm ltac:(lia)ltac:(pose proof(proj1 Fr);lia)U P Time Tail).
- intros cell Lo End;exact(YfZX input ctxt s0 k sys en mark after result target rv cell lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(reached_trans _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Lo End Floor U P Time Tail). }
destruct(YGI result bs pl rows n bo arr tx log builder msg fence first child hr a b Rr RowR(proj1 Lr)(proj2 Lr))as(h' &H' &_&_&Reb).
assert(Eq:hp=h')by(unfold Yn in H,H';rewrite H in H';now injection H');subst h'.
assert(Above:forall cell,scratchStart<=w2n cell ->memory lookup cell=memory result cell)by(intros cell High;exact(Yd8C input ctxt s0 k _ ex result lookup cell D(reached_trans _ _ _ _ _ _ Sys Site)Matched High)).
pose proof(Yda7 result lookup hp child a b Reb Fr Dom Byte Old Above)as RowsK.
assert(Lk:Ybi lookup child msg).
{ apply(ordered_region_links result lookup child msg fence first Fr Fence Msg);[| |exact Lr];intros;[apply Above;pose proof(proj1 Fr);lia|apply Old;lia]. }
destruct(Ydce lookup codefin bs pl rows n bo arr tx log builder msg fence first cv hp child a b(path_mapped _ _ _ _ M Root)Rk Buf(proj1 Order)(proj2 Order)Fr RowsK Lk Code)as(stop&RowsF).
exists stop;exact(Yi5 codefin ef _ _ _ _ Exit RowsF).
Qed.
End QbHL.
Module QbHM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qae Qad Qab QU Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau Qbg Qak Q7M QP8 Qbf Qaj Qac Qeu QcZ QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qy0 Qac6 Qaz QD1 Qbh Qaj5 QgY Qaj9 QaJ Qajq.
Theorem YfdR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YE bs in let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R s ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a.
Proof.
intros buf R Tables Lo Floor M Buf Run a Low End.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Bound:w2n buf+64<=w2n Yy)by lia.
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YXQ s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yn;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around);assert(Rentry:R entry)by(eapply(Ycu en entry);[reflexivity|exact Re]);pose proof(YdaF entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycu z u);[unfold u;reflexivity|exact Rz]).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
rewrite Mem,(Ydcf u mid bs pl rows n bo arr tx log builder msg fence first code_row "k" buf Ru Member Mu Key Write fence(w2n first-w2n fence)a(or_intror(conj eq_refl eq_refl))ltac:(unfold YD;lia)).
change(memory z a=memory s a);rewrite(Around a ltac:(right;lia));exact(f_equal(fun pair=>fst pair a)Before).
Qed.
End QbHM.
Module QbHN.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf Qac QhI Qan QgP Qag QbY Qab Qaz Qat Qcd QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qcd QCh Qacd Qap QaJ Qbh Qaz Qx1 QgY Qf8.
Local Opaque guestAst Yi evaluate.
Import Q6t Qajj QbHM QbFn.
Theorem YfdS {scope:prog 64} input ctxt s0 k sys en ex ef target value addr lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yd5 ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->w2n fence<=w2n addr ->w2n addr+8<=w2n first ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->memory ef addr=memory ex addr.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Low End Run.
set(buf:=YE bs).
pose proof(reached_trans _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables&C&A&Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7u _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Rm:Yak mark bs pl rows n bo arr tx log builder msg fence first)by(eapply Ycu;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
pose proof(Y6R mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yj5 ex mark _ _ Entry C) (or_introl eq_refl)eq_refl Mm Addr Mark)as Ca.
pose proof(YdcI input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr&Cr&Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi&Fit)|(H&_)];[left;auto|right;exact H]. }
pose proof(YfZX input ctxt s0 k sys en mark after result target rv addr lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(reached_trans _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Low End Floor U P Time Tail)as Hr.
pose proof Rr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&Fence&Msg&First&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
assert(Hk:memory lookup addr=memory result addr)by(apply Old;lia).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y1Z start lookup next M(Yaa _ _ _ D)Root Hn)as An.
destruct(Ym5 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof Tables as(h&o&f&w&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Rk:Yak lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(YXQ result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(YfdR lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code addr Low End)as Hf.
change(memory(Yj ef)addr=memory(Yj ex)addr);rewrite Exit,<-Entry;change(memory codefin addr=memory mark addr);now rewrite Hf,Hk,Hr.
Qed.
End QbHN.
Module QbHO.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf Qac QhI Qan QgP Qag QbY Qab Qaz Qat Qcd QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qcd QCh Qacd Qaco Qap QaJ Qbh Qaz Qx1 QgY Qf8.
Local Opaque guestAst Yi evaluate.
Import Q6t Qajj Qajk Qaco QbA9.
Theorem YfdT {scope:prog 64} input ctxt s0 k sys en ex ef target value addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yd5 ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->memory ef addr=memory ex addr.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap High Run.
set(buf:=YE bs).
pose proof(reached_trans _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables&C&A&Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7u _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Rm:Yak mark bs pl rows n bo arr tx log builder msg fence first)by(eapply Ycu;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
pose proof(Y6R mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yj5 ex mark _ _ Entry C) (or_introl eq_refl)eq_refl Mm Addr Mark)as Ca.
pose proof(YdcI input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr&Cr&Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi&Fit)|(H&_)];[left;auto|right;exact H]. }
assert(Sm:FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp))by(change(FLOOKUP(globals(Yj mark))(strlit "scratch_ptr")=Some(ValWord sp));now rewrite Entry).
pose proof(Yf4h input ctxt s0 k sys en mark after result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(reached_trans _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Sm Cap High U P Time Tail)as Hr.
pose proof(Yd8C input ctxt s0 k _ ex result lookup addr D(reached_trans _ _ _ _ _ _ Sys Site)Matched High)as Hk.
pose proof Rr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&Fence&Msg&First&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y1Z start lookup next M(Yaa _ _ _ D)Root Hn)as An.
destruct(Ym5 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof Tables as(h&o&f&w&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Rk:Yak lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(YXQ result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(YdcM lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code addr High)as Hf.
change(memory(Yj ef)addr=memory(Yj ex)addr);rewrite Exit,<-Entry;change(memory codefin addr=memory mark addr);now rewrite Hf,Hk,Hr.
Qed.
End QbHO.
Module QbHP.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QgW Qhy QaX QG.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qap Qb2 Qf8.
Local Opaque guestAst Yi evaluate.
Import Qap Qbv Qb2 QbHO QbHN.
Theorem YfdU {scope:prog 64} input ctxt s0 k sys en ex ef target value(ev:word 64)child sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yd5 ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->w2n ev<=w2n child ->YH child ->Ybi ex child msg ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Ybi ef child msg.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Below(Hi&Roof&Al)Links Run.
pose proof Ix as((hp&old&fresh&warm&H&A&Lim&Bs&Tx&Fence&Msg&First&_) &_).
assert(High:forall i,i<280 ->load_table(memory ef)child i=load_table(memory ex)child i).
{ intros i Small;unfold load_table;f_equal.
apply(YfdT input ctxt s0 k sys en ex ef target value _ sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp);[| |exact Run].
all:rewrite Yq by(change(w2n child+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Low:forall i,i+8<=176 ->load_table(memory ef)msg i=load_table(memory ex)msg i).
{ intros i Small;unfold load_table;f_equal.
apply(YfdS input ctxt s0 k sys en ex ef target value _ lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode);[| |exact Run].
all:rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold Ybi in*;rewrite !High,!Low by lia;exact Links.
Qed.
End QbHP.
Module QbHQ.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QgW Qhy QaX QG.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa QhI Qan Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qap Qf8.
Local Opaque guestAst Yi evaluate.
Import QdU QbD Qes Qap Qk0.
Example ext_keeps_frame_pointer:keeps_key Y1x Yb6g(Yh guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
Import QbHO.
Theorem YfdV {scope:prog 64} input ctxt s0 k sys en ex ef target value ev lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yd5 ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->Yhs ex ev ->YH ev ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->(forall i,i<280 ->Yl ef ev i=Yl ex ev i) /\(Yad ex ev ->Yad ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Stack Fr Run.
destruct Stack as(base&height&cap&fp&sp&_&_&_&_&_&_&_&Sp&_&_&_&Below).
destruct Fr as(High&End&Al).
assert(Cells:forall i,i<280 ->Yl ef ev i=Yl ex ev i).
{ intros i Small;unfold Yl.
apply(YfdT input ctxt s0 k sys en ex ef target value _ sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp);[| |exact Run].
all:rewrite Yq by(change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact Cells|apply YjP].
- assert(Code:code start=Yi)by exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D).
exact(Yb6h _ ex ef _(YN _ _(YN _ _(YN _ _ Code _ _ Sys)_ _ Active)_ _ Sub)ext_keeps_frame_pointer Run).
- intros i Off;apply Cells;destruct Off as[->|[->| ->]];lia.
Qed.
End QbHQ.
Module QbHR.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan Qar QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qap Qf8.
Local Opaque guestAst Yi evaluate.
Import QbD Qap Qk0 Qajo Qajl QLr Qct QmC QbHQ.
Theorem YfdW {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yd5 ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->YZ ex ->Ya9 ex ev rec ->child_arena ex rec ->YH ev ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YZ ef/\Ya9 ef ev rec/\child_arena ef rec/\(Yad ex ev ->Yad ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Arenas Stack Child Fr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)Active)Sub)as Me.
destruct(YfdV input ctxt s0 k sys en ex ef target value ev lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode(proj2(proj2(proj2 Stack)))Fr Run)as(Fields&Buffer).
destruct(Ydcd ex ef ev rec value Me Stack Child Fields Run)as(St&Ch).
split;[|exact(conj St(conj Ch Buffer))].
destruct(YdcF input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Active Sub)U P Time Floor Ix Order Key Mode Run)as((next&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_) &_).
destruct Arenas as(hp&fp&top& (Hp&Fp&Sp) & (_&_&A&B&C&_&Af&As_)).
exists next,fp,top;split.
- split;[exact H|split;[|exact(Ydcb ex ef top value Me Sp Run)]].
change(FLOOKUP(globals ef)Y1x=Some(ValWord fp));rewrite(Yb6h _ ex ef _(proj1 Me)ext_keeps_frame_pointer Run);exact Fp.
- assert(Low:sourceBase<=w2n YG)by(vm_compute;discriminate).
unfold YbD;change(w2n Yy)with scratchStart in Lim;repeat split;assumption||lia.
Qed.
End QbHR.
Module QbHS.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY QgW Qhy QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qap QjU Qf8.
Local Opaque guestAst Yi evaluate.
Import QbD Qap Qqq QjU QbHP QbHR.
Theorem YfdX {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yd5 ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->YH ev ->YH root ->w2n ev<=w2n root ->Ygs ex ev rec root bs pl rows n bo arr tx log builder msg fence first -> (forall hp a b,YfF ex hp root a b ->exists next,YfF ef next root a b) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Ygs ef ev rec root bs pl rows n bo arr tx log builder msg fence first/\(Yad ex ev ->Yad ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo(A&Ch&St&Links&a&b&G& (hp&Rows) &RL)RowsAfter Run.
destruct(YfdW input ctxt s0 k sys en ex ef target value ev rec lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode A St Ch Fr Run)as(Ae&Se&Ce&Buffer).
destruct(YdcF input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Active Sub)U P Time Floor Ix Order Key Mode Run)as(Re&_).
destruct(proj2(proj2(proj2 St)))as(base&height&cap&fp&sp&_&_&_&_&_&_&_&Sp&_&_&_&Cap).
pose proof(YfdU input ctxt s0 k sys en ex ef target value ev ev sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap(N.le_refl _)Fr Links Run)as L.
pose proof(YfdU input ctxt s0 k sys en ex ef target value ev root sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Geo Root RL Run)as Rl.
split;[|exact Buffer];split;[exact Ae|split;[exact Ce|split;[exact Se|split;[exact L|]]]].
exists a,b;exact(conj Re(conj(RowsAfter hp a b Rows)Rl)).
Qed.
End QbHS.
Module QbHT.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QgW Qhy QaX QG.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qap QjU Qf8.
Local Opaque guestAst Yi evaluate.
Import QbD Qqq QjU Qbv Qap.
Definition ordered_message_handles {F}(s:state 64 F)(bs msg:word 64):=w2n bs<=w2n(load_table(memory s)msg 152) /\w2n bs<=w2n(load_table(memory s)msg 160).
Import QbHL QbHN QbHS.
Theorem YfdY {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yd5 ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->YH ev ->YH root ->w2n ev<=w2n root ->Ygs ex ev rec root bs pl rows n bo arr tx log builder msg fence first ->ordered_message_handles ex bs msg ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Ygs ef ev rec root bs pl rows n bo arr tx log builder msg fence first/\ordered_message_handles ef bs msg/\(Yad ex ev ->Yad ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo Setup Handles Run.
pose proof Setup as(_&_&St&_&a&b&R&_&RootLinks).
pose proof(proj2(proj2(proj2 St)))as(base&height&cap&fp&sp&_&_&_&_&_&_&_&Sp&_&_&_&Cap).
assert(Rows:forall hp a b,YfF ex hp root a b ->exists next,YfF ef next root a b).
{ intros hp ra rb Rows;pose proof Rows as(A&B&_);destruct Handles as(La&Lb);destruct RootLinks as(L&S).
apply(YfdQ input ctxt s0 k sys en ex ef target value root hp ra rb sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp ltac:(lia)Root(conj L S)Rows);[rewrite A,L;exact La|rewrite B,S;exact Lb|exact Run]. }
destruct(YfdX input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo Setup Rows Run)as(SetupT&Buffer).
split;[exact SetupT|split;[|exact Buffer]].
destruct R as(h&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_).
assert(Keep:forall i,i+8<=176 ->load_table(memory ef)msg i=load_table(memory ex)msg i).
{ intros i Small;unfold load_table;f_equal;apply(YfdS input ctxt s0 k sys en ex ef target value _ lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode);[| |exact Run];rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
unfold ordered_message_handles in*;rewrite !Keep by lia;exact Handles.
Qed.
End QbHT.
Module QbHU.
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
Import QT.
Open Scope N_scope.
Import QQ Qap Qa2 Qpy Qa7 QJ QaM Qaj Qax Qer.
Import alignment.
Import QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal.
Import Qab Qaj QMs QaM Qhl QaT Qat Qa9 Qby Qr7 Qbe Qap Qbf QKr QDc QZK Qajt QaS.
Theorem YfdZ {F}(s t:state 64 F)bs msg ret:mapped s ->evaluate(YjG,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->ordered_message_handles z bs msg/\YaJ(w2n msg+176)(globals z)) ->ordered_message_handles t bs msg.
Proof.
intros M Run Code.
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdFM,s)=(Some(panSem.Return ret),t))in Run.
pose proof(YaoZ _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
destruct(Code b ls rt val z ltac:(exists vs;auto)Call)as(Bz&Hz).
apply(Yddu last t bs msg);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdFN,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(Yb3 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
apply(Yddu fin last bs msg);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YI _ _ _ _ Validate Mm).
assert(Bg:ordered_message_handles gate bs msg)by exact(Yddu z gate bs msg Ec Bz).
assert(Hg:YaJ(w2n msg+176)(globals gate))by(destruct Hz as(h&Hp&Hi);exists h;split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord h));rewrite(f_equal snd Ec:globals y=globals mid);exact Hp|exact Hi]).
change(evaluate(Seq YQv YdFO,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YQv,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Yddu gate after bs msg(YdJ _(Yb3 12)YQv(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)Bg).
- pose proof(YdJ _(Yb3 12)YQv(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
assert(Ha:YaJ(w2n msg+176)(globals after))by(destruct Hg as(h&Hp&Hi);exists h;split;[rewrite(f_equal snd Data:globals after=globals gate);exact Hp|exact Hi]).
rewrite cost_buffer_shape in Decision;destruct(Yddv after fin(strlit "da")YdFQ YdFP bs msg ret(YI _ _ _ _ Guard Mg)Ha(Yddu gate after bs msg Data Bg)Decision)as(u&out&Mu&Bu&Q&Eq).
apply(Yddu out fin bs msg(f_equal(@Yx _)Eq)).
exact(Yddu u out bs msg(YdJ _(Yb3 12)YdFP(proj2(proj2 delegation_readers))u out _(proj1 Mu)Q)Bu).
Qed.
End QbHU.
Module QbHV.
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
Import QT QN.
Open Scope N_scope.
Import QQ Qap Qa2 Qpy Qa7 QJ QaM Qak.
Import alignment.
Import Qbv Qaa QJ.
Import SourceSemantics Parameters.
Import Qae.
Import QBp ProtectedGlobal Qat Qa9.
Import Qab QMs QaM Qqq QcI Qadx QbI Qcf QKr QCO Q1c Qbj Qka Qae9 Qa7.
Lemma gas_keeps_warm_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:YH ev ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->globals t=globals s -> (forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->YyJ s(load_table(memory s)ev 168)key ->YyJ t(load_table(memory t)ev 168)key.
Proof.
intros Fr(_&_&_& (Av&Sv) &a&b&Tables& (floor&Rows) &A&B)Gl Mem(hp&Hp&Rel).
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj1 Ra)as(_&_&_&_&_&_&_&End&pos&next&live&slots& ((HL&NR&_) &_) &_).
assert(Tab:load_table(memory s)ev 168=Yo a)by congruence.
assert(Hd:load_table(memory t)ev 168=load_table(memory s)ev 168).
{ unfold load_table;rewrite Mem;[reflexivity|]. intros i[<-|[<-|[]]]E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Word:forall i,i<=80 ->load_table(memory t)(Yo a)i=load_table(memory s)(Yo a)i).
{ intros i Small;unfold load_table;rewrite Mem;[reflexivity|]. intros j J;apply Yrv;[exact Fr|cbn in J;intuition lia|rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n hp<=scratchStart)in Limit;lia]. }
exists hp;split;[unfold Yn;now rewrite Gl|]. rewrite Hd,Tab in*;now rewrite !Word by lia.
Qed.
Definition delegation_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))].
Import Qajt Qbv.
Theorem Yfda {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->ordered_message_handles s bs msg ->evaluate(delegation_charge,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Live Handles E;destruct(Ydh s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Gl:globals t=globals s)by(change(globals(Yj t)=globals s);rewrite Frame;exact(YdEX en z _ _(or_intror eq_refl)(proj1 M)Run)).
assert(Mem:forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;change(memory(Yj t)addr=memory s addr);rewrite Frame.
assert(Safe:YfJ(Yh guestFn_charge_gas)en addr).
{ apply(YDT(Yh guestFn_charge_gas)en ev(Ydz[]) [64;184]addr(proj1 M) (proj1(proj1(proj2(proj2 Live)))) (YA1[]0 eq_refl) (Yx9[]_ eq_refl)eq_refl Away). }
exact(Yh0(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Run). }
pose proof Live as(_&_&_&_&a&b& (hp&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_) &_).
assert(Keep:forall j,j+8<=176 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j Small;unfold load_table;f_equal;apply Mem;intros i In Eq.
destruct Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof;apply(f_equal w2n)in Eq.
destruct In as[<-|[<-|[]]];rewrite !Yq in Eq by(pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;lia);change(w2n hp<=scratchStart)in Lim;lia. }
unfold ordered_message_handles in*;rewrite !Keep by lia;exact Handles.
Qed.
End QbHV.
Module QbHW.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ Qap Qa2 Qpy Qa7 QJ QaM Qaj Qak.
Import alignment.
Import Qbv QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QaM Qqq QKr QCO Q1c QGG Qbj Q34 Qae9 Qa7 Q6n Q0X Qak7 QbFz QbHV Qajt QZK.
Lemma Yfdb {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->YH root ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->ordered_message_handles s bs msg ->Ya s(strlit "code_address")key ->YyJ s(load_table(memory s)ev 168)key ->evaluate(delegated_warm,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Root Live Handles Word Key E;destruct(Ydh s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(YdFF s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
apply(Yddu z t bs msg(f_equal(@Yx _)Frame)).
exact(Yfa3 en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M(Ype s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)Handles Addr ltac:(right;right;exists key;auto)Run).
Qed.
Theorem Yfdc {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->ordered_message_handles s bs msg ->YdFX s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret -> (forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->evaluate(YW0,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Root Geo Live Handles Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;exact Handles.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdFZ s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
pose proof(Yfda s mid ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Live Handles C)as Keep.
assert(Wm:Ya mid(strlit "code_address")key)by(unfold Ya;now rewrite L).
exact(Yfdb mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YI _ _ _ _ C M)Fr Root Pm Keep Wm At E).
Qed.
End QbHW.
Module QbHX.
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
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qdc.
Import QU QaS ProtectedGlobal.
Import QG QQ Qak Qaj QY QgW QaX Qad Qac Qah QaT Qan QhI QbY Qab Qat QfS Qa9 Qba Qap Qa2 Qpy Qa7 QMs Qqq QKr QCO Q1c QDc Q34 Qbg Q0X QF0 Qajx Qak2 QbD Qak6 Qf8 QDV Q8Y QakA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qajt QbHU QbHW QaS Qh0 Quu QbHT.
Theorem Yfdd {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->YdUY scope dispatch anchor origin ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in let Ready:=fun u=>Yd5 u bs pl rows n bo arr tx log builder msg fence first in ordered_message_handles s bs msg ->reached anchor origin(price_and_warm name rest)s ->P s ->Ready s ->Ya s name orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->evaluate(price_and_warm name rest,s)=(None,t) ->exists u last key,reached anchor origin rest u/\P u/\(Yad s ev ->Yad u ev) /\Ready u/\ordered_message_handles u bs msg/\Ya u(strlit "code_address")key/\Yet u bs tx key/\evaluate(rest,u)=(None,last) /\Yj t=Yj last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles At Live Ix Original High Fit Run.
assert(Mstart:mapped start).
{ split.
- exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D).
- exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D). }
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold price_and_warm in At,Run.
destruct(YCz _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&last&Args&L&CallAt&Call&Shape&BodyAt&Body& ->).
set(en:=set_locals ls(dec_clock s))in*.
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fd L)as ->.
assert(RealPrice:reached scope dispatch YjG en).
{ apply(Origins _ _(strlit "calculate_delegation_cost") [Var Local name]YjG ls rt At(conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(YHU _ _ _ _ _ _ _ Run)]]. }
assert(Same:forall x y:state 64 _,Yj y=Yj x ->P x ->P y).
{ intros x y E;apply(Ype x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
assert(Aen:Ya en(strlit "addr")orig).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Original in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fd in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L];reflexivity. }
assert(PriceEntry:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z/\(Yad s ev ->Yad z ev) /\ordered_message_handles z bs msg/\YaJ(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms:code en=Yi)Fc Look)as ->.
assert(R:reached anchor origin(Yh guestFn_ext_code_of)(set_locals l(dec_clock en)))by(eapply reached_child;[exact CallAt|eapply bound_run;exact Entry]).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(YfdY input ctxt s0 k sys dispatch(set_locals l(dec_clock en))y orig v ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry])U Saved Time Floor(YiX s(set_locals l(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Arg0(or_introl(conj High Fit))Fr Root ltac:(destruct Geo as[->|G];lia) (Same s(set_locals l(dec_clock en))eq_refl Live)Handles E)as(Py&Hy&By).
split;[exact Py|split;[exact By|split;[exact Hy|]]].
destruct Py as(_&_&_&_&a&b& (h&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_) &_);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(YfdZ en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(proj2(PriceEntry pc l sh v y Entry E)))).
pose proof(YdFR en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root(Same s en eq_refl Live)Call Inner)as Pz.
pose proof(YdFY en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed.
destruct(YddG input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Active RealPrice)U Saved Time Floor(YiX s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Aen High Fit Call)as(Iz&Pr).
lazymatch type of Body with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Dl:FLOOKUP(locals mid)(strlit "dl")=Some val)by(unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold after_price in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
destruct(eval mid(RField 1(Var Local(strlit "dl"))))as[Ybpa|]eqn:Addr in Body;[|discriminate Body].
destruct(bool_decide _)eqn:Sh in Body;[apply bool_decide_spec in Sh|discriminate Body].
lazymatch type of Body with context[evaluate(_,?st)]=>set(g:=st)in*end.
destruct(evaluate(Seq YW0 rest,g))as[r out]eqn:Tail in Body;injection Body as E1 E2;subst r last.
assert(G:reached anchor origin(Seq YW0 rest)g)by(eapply reached_child;[exact BodyAt|apply dec_run;assumption]).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;destruct(evaluate(YW0,g))as[[res|]u]eqn:Gate in Tail;[discriminate Tail|].
assert(Project:forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros key fee R;cbn[eval]in Addr;rewrite Dl,R in Addr;injection Addr as<-;apply YaS. }
destruct(YddM g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YiX z g _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl) (YddB z g _ _ _ Pr eq_refl eq_refl eq_refl) (YZb z g ev val eq_refl Placed)Dl Project Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
assert(Kg:Ya g(strlit "code_address")key).
{ cbn[eval]in Addr;rewrite Dl,Form in Addr;injection Addr as<-;apply YaS. }
exists u,out,key;split;[eapply reached_child;[exact G|apply seq_right_run;exact Gate]|split].
- exact(YdFb g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YZb z g ev val eq_refl Placed)Dl Project Gate).
- split.
+intros Buf;apply(Ydcp g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YZb z g ev val eq_refl Placed)Dl Project Gate).
apply(Ydd9 en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py&By&_);destruct(proj1 Py)as(h&fp&sp& (Hp&_) &_&Hi&_);split;[exact(By Buf)|exists h;exact(conj Hp Hi)].
+split;[exact Iu|split;[|split;[unfold Ya;now rewrite Loc|exact(conj Ku(conj Tail eq_refl))]]].
exact(Yfdc g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz)Hz(YZb z g ev val eq_refl Placed)Dl Project Gate).
Qed.
End QbHX.
Module QbHY.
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
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qdc.
Import QU ProtectedGlobal.
Import QG QQ QY QgW QaX Qad Qac Qah QaT Qan QhI QbY Qab Qat QfS Qa9 Qba Qap Qa2 Qpy Qa7 QMs Qqq QKr QCO Q1c QF0 QbD Qf8 QDV QakA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q8J Qajt Qh0 Quu QbHT QbHX.
Theorem Yfde {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->YdUY scope dispatch anchor origin ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in let Ready:=fun u=>Yd5 u bs pl rows n bo arr tx log builder msg fence first in ordered_message_handles s bs msg ->reached anchor origin(price_and_warm name(YddN rest))s ->P s ->Ready s ->Ya s name orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->evaluate(price_and_warm name(YddN rest),s)=(None,t) ->exists u last,reached anchor origin rest u/\P u/\(Yad s ev ->Yad u ev) /\Ready u/\ordered_message_handles u bs msg/\evaluate(rest,u)=(None,last) /\Yj t=Yj last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles Site Live Ix Original High Fit Run.
destruct(Yfdd input ctxt s0 k sys dispatch anchor origin s t lower name(YddN rest)orig ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles Site Live Ix Original High Fit Run)as(u&last&key&Bind&Pu&Bu&Iu&Hu&Key&Mode&Body&Exit).
unfold YddN in Bind,Body.
destruct(YCz _ _ _ _ _ _ _ _ _ Bind Body)as(vs&b&ls&rt&val&z&fin&Args&L&At&Call&Shape&RestAt&Tail&E).
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M Bind)as Mu.
assert(Real:reached scope dispatch b(set_locals ls(dec_clock u))).
{ apply(Origins _ _(strlit "ext_code_of")[Var Local(strlit "code_address")]b ls rt Bind(conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(YHU _ _ _ _ _ _ _ Body)]]. }
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YfdY input ctxt s0 k sys dispatch en z key val ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Real U Saved Time Floor(YiX u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)Order eq_refl(YC6 u en _ _ _ Mode eq_refl eq_refl eq_refl)Fr Root ltac:(destruct Geo as[->|G];lia) (Ype u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pu)Hu Call)as(Pz&Hz&Bz).
pose proof(YdcF input ctxt s0 k sys en z lower key val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Active Real)U Saved Time Floor(YiX u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)Order eq_refl(YC6 u en _ _ _ Mode eq_refl eq_refl eq_refl)Call)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in*end.
exists v,fin;split;[exact RestAt|split;[exact(Ype z v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pz)|split;[intros Buf;exact(Bz(Bu Buf))|split;[exact(YiX z v _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl)|split;[exact Hz|split;[exact Tail|rewrite Exit,E;reflexivity]]]]]].
Qed.
End QbHY.
Module QbHZ.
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
Import QT QN.
Open Scope N_scope.
Import QQ Qap Qa2 Qpy Qa7 QJ QaM Qaj.
Import alignment.
Import Qar QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QaM Qqq Qadw Qcf QKr QCO Q1c Qka Qa7 Qre Qbq QZT Qby.
Definition expansion_names:=Ydz(map strlit["frame_mem_alloc";"memzero"]).
Lemma expansion_arenas {F}(s t:state 64 F)ret:mapped s ->YZ s ->evaluate(Yh guestFn_extend_memory,s)=(Some(panSem.Return ret),t) ->YZ t.
Proof.
intros M A E;refine(YwS expansion_names _(Yh guestFn_extend_memory)eq_refl s t _ M A E Logic.I).
intros f Allow vs b ls sh L x y val Mx Ax Run;change(bool_decide(strlit "frame_mem_alloc"=f)||(bool_decide(strlit "memzero"=f)||false)=true)in Allow.
repeat rewrite orb_true_iff in Allow;destruct Allow as[X|[X|X]];[apply bool_decide_spec in X|apply bool_decide_spec in X|discriminate X];subst f.
- assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]. exact(Yazk(set_locals ls x)y val(proj1 Mx)Ax Run).
- assert(Fn:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct Ax as(h&fp&sp&Ptr&Ord);exists h,fp,sp;split;[unfold YaH;rewrite(YbSd(set_locals ls x)y _(proj1 Mx)Run);exact Ptr|exact Ord].
Qed.
Definition expansion_global_keys:=map strlit["heap_ptr";"bs";"ts";"scratch_ptr";"ev";"cur_cont";"evm_empty"].
Definition expansion_memory {F}(s t:state 64 F)ev:= (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) /\ (forall a,w2n ev<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
Import QaeI Qadw Qj6 QyM QeU.
Definition Yfdf {F}(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:=Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yff s bs pl rows n bo arr tx log builder msg fence first.
Lemma Yfdg {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yfdf s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yfdf t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof. intros E D B(P&Ix);exact(conj(Ype s t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B P)(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first Ix E D B)). Qed.
Theorem Yfdh {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->YZ t -> (forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->Yfdf s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yfdf t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Geo Arenas Keys D B Mem(Live&Ix);split;[exact(YdFn s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo Arenas Keys D B Mem Live)|].
apply(YVZ s t bs pl rows n bo arr tx log builder msg fence first Ix);try assumption;[intros k In;apply Keys;cbn in In|-*;tauto|exact(proj1 Mem)].
Qed.
Theorem Yfdi {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall addr,(forall i,List.In i[32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->Yfdf s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yfdf t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Geo Gl D B Mem(Live&Ix);split;[exact(YdEN s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo Gl D B Mem Live)|].
apply(YVZ s t bs pl rows n bo arr tx log builder msg fence first Ix);try assumption;[intros;now rewrite Gl|].
intros addr H;apply Mem;intros i In;apply Yrv;try exact Fr;cbn in In;intuition lia.
Qed.
End QbHZ.
Module QbHa.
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
Import QT.
Open Scope N_scope.
Import QQ Qap Qa2 Qpy QaO QaK Qa7 QJ QaM.
Import alignment.
Import Qaf QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QjM QaM QKr Qbf.
Import Qka QCO Q1c QLg Q8t QIP QaO QaK Qcf Qa7 QaG QbD.
Definition buffer_setup_leaf(p:prog 64):=(match p with panLang.Store a e=>YwN[64;72;184]a e|_=>false end)||arithmetic_read_only(arithmetic_reader 5)p.
Definition buffer_warm_leaf op(p:prog 64):bool:=buffer_setup_leaf p||match p with|panLang.Call _ f _=>bool_decide(f=strlit "warm_address") &&bool_decide(p=YdFd(YhS op)) |DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost") &&bool_decide(p=price_and_warm(YhS op)(YdFf op)) |_=>false end.
Lemma buffer_warm_leaf_cases op p:buffer_warm_leaf op p=true ->buffer_setup_leaf p=true \/p=YdFd(YhS op) \/p=price_and_warm(YhS op)(YdFf op).
Proof.
unfold buffer_warm_leaf;rewrite orb_true_iff;intros[L|C];[left;exact L|right];destruct p;try discriminate C;apply andb_true_iff in C as[_ Eq];apply bool_decide_spec in Eq;auto.
Qed.
Example buffer_warm_sites op:op=244 \/op=250 ->fallthrough_check(buffer_warm_leaf op)YdFG(Yo5 op)=true/\ keeps_operand_on_descent(YhS op)(buffer_warm_leaf op)(Yo5 op)=true/\ fallthrough_check buffer_setup_leaf YdFG(YdFf op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
Import QakB QbHZ Qj6 QyM.
Lemma Yfdj {F}op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first q:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->buffer_setup_leaf q=true ->YdEK(Yo5 op)s(fun u=>Yfdf u ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yad u ev)q.
Proof.
intros M Fr Root Order Q x y R((P&Ix) &Buf)Run.
destruct(YddQ op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Order Q x y R(conj P Buf)Run)as(Py&By).
split;[split;[exact Py|]|exact By].
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Ex:YF x ev)by exact(proj1(proj1(proj2(proj2 P)))).
apply orb_true_iff in Q as[Store|Read].
- destruct q;try discriminate Store;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Run with evaluate(panLang.Store ?a ?e,_) =_=>destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E end.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YB8 _ _ _ x ev dst v Store Ex A V)as(i&scalar&J& -> & ->).
apply(YVZ x y bs pl rows n bo arr tx log builder msg fence first Ix);try assumption.
+intros;now rewrite(proj2(Ybr _ _ _ _ Run)).
+intros addr Small;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));apply Yrv;try exact Fr;cbn in J;intuition lia.
- apply(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first Ix);[exact(YdJ _(Yb3 5)q Read x y None(YN _ _(proj1 M)_ _ R)Run)|exact Dom|exact Byte].
Qed.
End QbHa.
Module QbHb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qre QQ QaO QaK Qam Qap Qar QaB.
Import string.
Import mlstring.
Open Scope N_scope.
Import QU QaeJ QbHZ.
Lemma Yfdk {F}(s t:state 64 F)dst len base size ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->scratchStart<=w2n base ->w2n base+size<=w2n ev ->evaluate(YHF dst len,s)=(None,t) ->let P:=fun u=>Yfdf u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->locals t=locals s/\ P t.
Proof.
intros M Fr Root Order D N Low High Run P Live.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YRw s t dst len base size(proj1 M)D N ltac:(change(size+32<18446744073709551616);lia)ltac:(pose proof(w2n_lt ev);lia)Run)as(L&G&W).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
split;[exact L|]. apply(Yfdh s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order);try assumption.
- destruct(proj1(proj1 Live))as(h&fp&top&Ptr&Ord);exists h,fp,top;split;[unfold YaH in*;now rewrite G|exact Ord].
- intros k _;now rewrite G.
- split;[intros a A;apply W;left;lia|intros a A _ _;apply W;right;lia].
Qed.
Lemma Yfdl {F}(s t:state 64 F)e w ev rec root bs pl rows n bo arr tx log builder msg fence first:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->eval s e=Some(ValWord w) ->evaluate(panLang.Store(YfP(strlit "ev")32)e,s)=(None,t) ->let P:=fun u=>Yfdf u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->P t.
Proof.
intros Fr Root Order V Run P Live.
pose proof(YdQ s _ ev 32(proj1(proj1(proj2(proj2(proj1 Live))))))as Addr.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(Yfdi s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order(proj2(Ybr _ _ _ _ Run))Dom End);[|exact Live].
intros a H;apply(proj2(proj2(YbT _ _ _ _ _ _ Addr V Run)));apply H;cbn;auto.
Qed.
Lemma Yfdm {F}(s t:state 64 F)dst len base size newlen rv ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->scratchStart<=w2n base ->w2n base+size<=w2n ev ->Ya s(strlit "nlen")newlen ->evaluate(YdFq dst len,s)=(Some(panSem.Return rv),t) ->let P:=fun u=>Yfdf u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->P t.
Proof.
intros M Fr Root Order D N Low High New Run P Live.
destruct(YaG(YHF dst len)_ _ _ _ eq_refl Run)as(u&Clear&Rest).
destruct(YaG(panLang.Store(YfP(strlit "ev")32) (Var Local(strlit "nlen")))_ _ _ _ eq_refl Rest)as(v&Store&End).
destruct(Yfdk s u dst len base size ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Order D N Low High Clear Live)as(Loc&Pu).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(Ya u(strlit "nlen")newlen);unfold Ya in*;now rewrite Loc).
pose proof(Yfdl u v _ newlen ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order V Store Pu)as Pv.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;first[exact Pv|exact(Yfdg v(empty_locals v)ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Pv)].
Qed.
End QbHb.
Module QbHc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ Qap.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QaeJ QU QT Qa1 Qbg QZ Qbr Qc9 Qjf QmU QaBF Qi9.
Local Opaque evaluate.
Definition expand_quantity:=Var Local(strlit "expand_by"):exp 64.
Definition expansion_cond:=Cmp Lower(Var Local(strlit "cap"))(Var Local(strlit "nlen")):exp 64.
Definition clear_address:=Op Add[Yhb 24;Var Local(strlit "len")]:exp 64.
Definition growth_arm:=match Ydm with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(If _ p _)_))))=>p|_=>panLang.Skip end.
Definition capacity_body:=Seq(If expansion_cond growth_arm panLang.Skip)(YdFq clear_address expand_quantity).
Definition expansion_decls:=Dec(strlit "len")One(Yhb 32)(Dec(strlit "cap")One(Yhb 40) (Dec(strlit "nlen")One(Op Add[Var Local(strlit "len");expand_quantity])capacity_body)).
Example expansion_split:Ydm=Seq(If(Cmp Equal expand_quantity(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)expansion_decls.
Proof. reflexivity. Qed.
Import Q4R QbHZ QbHb.
Theorem Yfdn {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(base len cap size:N)rv:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Yl s ev 24=Word(n2w base) ->Yl s ev 32=Word(n2w len) ->Yl s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->evaluate(Ydm,s)=(Some(panSem.Return rv),t) ->let P:=fun u=>Yfdf u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->P t.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Floor Enough Limit Run P Live.
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbZd in Run by(rewrite YYX by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(Yfl s ev 32 _ Ev(Ycr s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Yhb 40)=Some v2)in R2.
rewrite(Yfl s ev 40 _ Ev(Ycr s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y9n "len" "expand_by")=Some v3)in R3.
rewrite(Y4R _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite YbZd in B3 by(rewrite YYX by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(Yfl entry ev 24 _ Ev(Ycr s ev 24 M Fr ltac:(lia)eq_refl)Base)as Slot.
remember(Yhb 24)as expr in Slot|-;unfold clear_address;fold expr||idtac;rewrite<-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Pe:P entry)by exact(Yfdg s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
pose proof(Yfdm entry u3 clear_address expand_quantity(n2w(base+len))size(n2w(len+size))rv ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Order A Sz ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)New B3 Pe)as Pu.
unfold P;apply(Yfdg u3);[reflexivity|reflexivity|reflexivity|exact Pu].
Qed.
End QbHc.
Module QbHd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaeI Qre QQ QaO QaK Qam Qap Qar.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QU QT QZ Qbr Qc9 Qjf.
Local Opaque evaluate.
Import QakI QaZ Qre Qka Qaa.
Definition capacity_delta:=Op Sub[Var Local(strlit "ncap");Var Local(strlit "cap")]:exp 64.
Definition slack_start:=Op Add[Yhb 24;Var Local(strlit "cap")]:exp 64.
Definition install_capacity:=panLang.Store(YfP(strlit "ev")40)(Var Local(strlit "ncap")).
Definition reserve_and_clear:=Seq(Yddb capacity_delta)(Seq(YHF slack_start capacity_delta)install_capacity).
Lemma eval_capacity_delta {F}(s:state 64 F)cap nc:Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->eval s capacity_delta=Some(ValWord(nc-cap)%w).
Proof. intros C N;cbn[capacity_delta eval extra.OPT_MMAP];rewrite N,C;reflexivity. Qed.
Import QakK QbHZ.
Lemma Yfdo {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(fp sp base cap nc:word 64):mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->Yl s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->evaluate(reserve_and_clear,s)=(None,t) ->let P:=fun u=>Yfdf u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->P t/\locals t=locals s/\Yl t ev 24=Word base/\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run P Live.
destruct(Ya5 _ _ _ _ Run)as(u&Alloc&Rest);destruct(Ya5 _ _ _ _ Rest)as(v&Clear&Store).
destruct(Yddc s u _ fp sp(nc-cap)%w(proj1 M)(proj1(proj1 Live))Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Room&Au&Lu&Mu&ptr&Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact(proj1(proj1(proj2(proj2(proj1 Live)))))).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YI _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(Yhb 24)=Some(ValWord base)).
{ apply(Yfl u ev);[exact Ev|apply(Ycr u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yl;rewrite Mu;exact Base]. }
unfold slack_start;remember(Yhb 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YRw u v slack_start capacity_delta(base+cap)%w amount(proj1 Mapped)D Count ltac:(change(amount+32<18446744073709551616);lia)ltac:(lia)Clear)as(Lv&Gv&W).
pose proof(proj1(Ybr _ _ _ _ Store))as Lt;pose proof(proj2(Ybr _ _ _ _ Store))as Gt.
assert(Addr:eval v(YfP(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply YdQ;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(Ya v(strlit "ncap")nc);unfold Ya;now rewrite Lv).
pose proof(proj2(proj2(YbT _ _ _ _ _ _ Addr Nv Store)))as Wt.
assert(At:YZ t).
{ destruct Au as(h&f&top&Ptr&Good);exists h,f,top;split;[unfold YaH;rewrite Gt,Gv;exact Ptr|exact Good]. }
assert(High:forall a,w2n ev<=w2n a ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
{ intros a H Diff;rewrite Wt by exact Diff;rewrite W by(right;lia);now rewrite Mu. }
split;[|split;[congruence|split;[|lia]]].
- pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(Yfdh s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order At);try assumption.
+intros k I;rewrite Gt,Gv;apply Keys;exact I.
+split;[intros a H;rewrite Wt by(apply Yrv;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu|intros a H _ Dif;exact(High a H Dif)].
- unfold Yl;rewrite High;[exact Base|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qa7.YdI ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
End QbHd.
Module QbHe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ Qap Qaj.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QU QT Qbg QZ Qi9.
Local Opaque evaluate.
Import Q4R QaZ QakK QaC.
Definition cap_name:=strlit "ncap".
Definition growth_choice:=match growth_arm with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition initial_capacity:=match growth_arm with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition proposed_capacity(c len:word 64):=if w2n c<? w2n len then(len+n2w 1024)%w else c.
Definition choice_state {F}(s:state 64 F)(c len:word 64):=if w2n c<? w2n len then set_var cap_name(ValWord(len+n2w 1024)%w)s else s.
Lemma doubled_capacity {F}(s:state 64 F)cap:Ya s(strlit "cap")cap ->eval s initial_capacity=Some(ValWord(cap*n2w 2)%w).
Proof. intro C;cbn[initial_capacity growth_arm Ydm Yh guestFn_extend_memory body eval extra.OPT_MMAP];rewrite C;reflexivity. Qed.
Lemma capacity_choice_run {F}(s t:state 64 F)c len:Ya s cap_name c ->Ya s(strlit "nlen")len ->evaluate(growth_choice,s)=(None,t) ->t=choice_state s c len.
Proof.
intros C L E.
change(evaluate(If(Cmp Lower(Var Local cap_name)(Var Local(strlit "nlen"))) (Assign Local cap_name(Op Add[Var Local(strlit "nlen");panLang.Const(n2w 1024)]))panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite C,L in E.
cbn[ValWord]in E;change(word_cmp Lower c len)with(c<+len)%w in E;rewrite word_lo_w2n in E;unfold choice_state.
destruct(w2n c<? w2n len);cbn[ValWord]in E.
- change(bool_decide(n2w 1=n2w 0:>word 64))with false in E;cbn iota in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite L in E;cbn in E;destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
change(n2w 1024+n2w 0:word 64)%w with(n2w 1024:word 64)in E;injection E as<-;reflexivity.
- change(bool_decide(n2w 0=n2w 0:>word 64))with true in E;cbn iota in E;rewrite evaluate_eqn in E;injection E as<-;reflexivity.
Qed.
Lemma proposed_room c len:w2n len+1024<dimword 64 ->w2n len<=w2n(proposed_capacity c len).
Proof.
intros Fit;unfold proposed_capacity;destruct(w2n c<? w2n len)eqn:Small;[|apply N.ltb_ge in Small;exact Small].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1024:word 64))with 1024;rewrite N.mod_small by lia;lia.
Qed.
Import QakN QbHZ QbHd.
Theorem Yfdp {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(fp sp base cap newlen:word 64):mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->Yl s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->evaluate(growth_arm,s)=(None,t) ->let P:=fun u=>Yfdf u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->P t/\Yl t ev 24=Word base/\w2n base+w2n newlen<=w2n ev/\ (forall k w,k<>cap_name ->Ya s k w ->Ya t k w).
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run P Live.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&Calc&Body& ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as<-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya5 _ _ _ _ Body)as(mid&Choose&Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yat;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaS _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in*;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_<? _);repeat(apply Yat;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_<? _);apply YaS).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yx after=Yx s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_<? _);exact M).
pose proof(Yfdg s after ev rec root bs pl rows n bo arr tx log builder msg fence first Same Dom Endian Live)as Pa.
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yl after ev 24=Word base)by(unfold Yl;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(Yfdo after u ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc Ma Fr Root Order ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest Pa)as(Pu&Lu&Bu&Room).
split;[unfold P;apply(Yfdg u);[reflexivity|reflexivity|reflexivity|exact Pu]|].
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply YcJ;[congruence|unfold Ya;rewrite Lu;apply Keep;assumption].
Qed.
End QbHe.
Module QbHf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ Qap QaB.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QU QT Qa1 Qbg QZ Qbr Qc9 Qjf QmU QaBF Qi9.
Local Opaque evaluate.
Import Q4R QbHZ QbHb QbHe.
Theorem Yfdq {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(base len cap size:N)(fp sp:word 64)rv:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Yl s ev 24=Word(n2w base) ->Yl s ev 32=Word(n2w len) ->Yl s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->cap<len+size ->len+size+1024<dimword 64 ->evaluate(Ydm,s)=(Some(panSem.Return rv),t) ->let P:=fun u=>Yfdf u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->P t.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run P Live.
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbZd in Run by(rewrite YYX by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(Yfl s ev 32 _ Ev(Ycr s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Yhb 40)=Some v2)in R2.
rewrite(Yfl s ev 40 _ Ev(Ycr s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y9n "len" "expand_by")=Some v3)in R3.
rewrite(Y4R _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(YaG(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid&Branch&Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.
assert(Pe:P entry)by exact(Yfdg s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
destruct(Yfdp entry mid ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Root Order Fp Sp Ord Below ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch Pe)as(Pm&Bm&Room&Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Branch(M:mapped entry)).
assert(Lm:Ya mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(Yfl mid ev 24 _(proj1(proj1(proj2(proj2(proj1 Pm))))) (Ycr mid ev 24 Mm Fr ltac:(lia)eq_refl)Bm)as Slot.
unfold clear_address;remember(Yhb 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(Yfdm mid u3 clear_address expand_quantity(n2w(base+len))size(n2w(len+size))rv ev rec root bs pl rows n bo arr tx log builder msg fence first Mm Fr Root Order A(Keep(strlit "expand_by")(n2w size)ltac:(discriminate)Sz)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep(strlit "nlen")(n2w(len+size))ltac:(discriminate)New)Tail Pm)as Pu.
unfold P;apply(Yfdg u3);[reflexivity|reflexivity|reflexivity|exact Pu].
Qed.
End QbHf.
Module QbHg.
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
Import QT.
Open Scope N_scope.
Import QU QQ QZ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import Qac Qbv Qco QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QjM QaM QKr QCO Qi9.
Import QSK QbD QbHZ QbHc QbHf.
Lemma Yfdr {F} op(u v out:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first val: (op=244 \/op=250) ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached(Yo5 op)u Ydm v ->Yfdf v ev rec root bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(locals v)(strlit "expand_by")<>Some(ValWord(n2w 0:word 64)) ->evaluate(Ydm,v)=(Some(panSem.Return val),out) ->Yad v ev ->Yfdf out ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op Mu Ev Gap Fr Order R Pv Nonzero Expand(fp&Fp&Floor&Len&Cap).
pose proof(path_mapped _ _ _ _ Mu R)as Mv;destruct(YdGE op u v Op(proj1 Mu)R)as(amount&Sz&Bound).
destruct(proj1(proj2(proj1 Pv)))as(f&sp&Fp' &Sp&Ord&Below);rewrite Fp in Fp';injection Fp' as<-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(load_table(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=load_table(memory v)ev 24)in*;set(len:=load_table(memory v)ev 32)in*;set(cap:=load_table(memory v)ev 40)in*.
assert(B:Yl v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybx).
assert(L:Yl v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybx).
assert(C:Yl v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybx).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(intro E;apply Nonzero;rewrite<-E;exact Sz').
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
- exact(Yfdn v out ev rec root bs pl rows n bo arr tx log builder msg fence first(w2n base)(w2n len)(w2n cap)(w2n amount)val Mv Ev Fr Order B L C Sz' NZ Floor Within ltac:(lia)Expand Pv).
- exact(Yfdq v out ev rec root bs pl rows n bo arr tx log builder msg fence first(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Fr Order B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand Pv).
Qed.
End QbHg.
Module QbHh.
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
Import QT QN.
Open Scope N_scope.
Import QQ Qap Qa2 Qpy Qa7 QJ QaM Qaj Qak.
Import alignment.
Import Qac QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QjM QaM QKr Qcf QJp Qaq QCO QLg Qi9.
Import Qpy Q1c Qbf QaG QQ QaMt QdU QbD Qa7 QaeH QakG QakR QaeC Q8J QakB.
Definition remaining_setup_call f:=YdFG f&&negb(bool_decide(f=strlit "ext_code_of")).
Example remaining_setup_checks op:op=244 \/op=250 ->fallthrough_check(buffer_warm_leaf op)remaining_setup_call(Yo5 op)=true/\ fallthrough_check buffer_setup_leaf remaining_setup_call(YddO op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
Import QakS QbHZ QbHg QzY.
Theorem Yfds {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun v=>Yfdf v ev rec root bs pl rows n bo arr tx log builder msg fence first in forall q f args,remaining_setup_call f=true ->YJ q f args ->YdEL(Yo5 op)s(fun v=>P v/\Yad v ev)q f args.
Proof.
intros Op M Fr Gap Root Order P q f args Allow Here x p ls rt rv z R(Px&B)Entry Run.
assert(Same:forall x y:state 64 F,Yj y=Yj x ->P x ->P y).
{ intros u v E;exact(Yfdg u v ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E) (f_equal(@be _ _)E)). }
apply andb_true_iff in Allow as[Allow NotExt];apply andb_true_iff in Allow as[Allowed Exclude];pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(YdFc _ _ _ _ _ _ _ _ _ R Here Entry)as Site.
set(en:=set_locals ls(dec_clock x))in*;assert(Pen:P en)by exact(Same x en eq_refl Px).
assert(Be:Yad en ev)by exact(Yem x en ev eq_refl B).
pose proof Entry as(vs&_&L&_);assert(Ev:YF x ev)by exact(proj1(proj1(proj2(proj2(proj1 Px))))).
apply orb_true_iff in Allowed as[Named|Read].
2:{ rewrite(proj1 Mx)in L;pose proof(Yb3 12 f Read vs p ls rt L en z _(proj1 Mx)Run)as Data.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_);split;[exact(Yfdg en z ev rec root bs pl rows n bo arr tx log builder msg fence first Data D Byte Pen)|exact(Yem en z ev Data Be)]. }
unfold YdEP in Named;apply Ync in Named;destruct Named as[<-|[<-|Names]].
+split;[exact(Yddn x z ev rec root bs pl rows n bo arr tx log builder msg fence first _ args p ls rt _ Mx Fr Root Order(or_introl eq_refl)Px Entry Run)|exact(YdcJ x z(strlit "charge_gas")args p ls rt ev _ eq_refl Mx Ev Entry Run B)].
+split;[exact(Yddn x z ev rec root bs pl rows n bo arr tx log builder msg fence first _ args p ls rt _ Mx Fr Root Order(or_intror eq_refl)Px Entry Run)|].
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(YcOM,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
exact(Yem x z ev(YddY en z ev rv Mx Fr Ev Run)B).
+destruct Names as[<-|[<-|[<-|[<-|[]]]]];try discriminate Exclude.
*discriminate NotExt.
*assert(Fe:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fe L)as ->.
destruct(classical_dec(FLOOKUP(locals en)(strlit "expand_by")=Some(ValWord(n2w 0:word 64))))as[Zero|NZ].
-- pose proof(YdFB en z rv Zero Run)as Eq;split;[exact(Same en z Eq Pen)|exact(Yem en z ev(f_equal(@Yx _)Eq)Be)].
-- split;[exact(Yfdr op s en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Op M Fr Gap Root Order Site Pen NZ Run Be)|exact(Yddm op s en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Op M Fr Gap Root Order Site(proj1 Pen)NZ Run Be)].
Qed.
End QbHh.
Module QbHi.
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
Import SourceSemantics Parameters.
Import Qai Qaa QN QT QJ QaM Qdc.
Import QU ProtectedGlobal.
Import QG QQ Qaj QY QgW QaX Qad Qac Qah QaT Qan QhI QbY Qab Qat QfS Qa9 Qba Qap Qa2 Qpy Qa7 QMs QjM QlI QKr QCO Q1c QbD QdU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q8J.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QjM QaM QKr QlI.
Import Qa7 QCO Q1c QakC QdU QbD Qh0 QakS QakB QbHY QbHa QbHh QbHZ QbG0.
Theorem Yfdt {scope:prog 64} input ctxt s0 k sys dispatch op s t lower ev rec root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->reached scope dispatch(YpE op)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx -> (op=244 \/op=250) ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let name:=YhS op in let P:=fun u=>Yfdf u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Yad s ev ->Ya s name(ev+n2w 240)%w ->evaluate(Yo5 op,s)=(None,t) ->P t/\Yad t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:YdUY scope dispatch(Yo5 op)s).
{ intros q x f args b ls rt At Here Enter;eapply reached_trans;[exact Parent|exact(Y63 YgI(YpE op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u/\Yad u ev).
assert(Same:forall x y:state 64 _,Yj y=Yj x ->J x ->J y).
{ intros x y E(Px&B);split;[apply(Yfdg x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]|exact(Yem x y ev(f_equal(@Yx _)E)B)]. }
pose proof(Yfdj op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(Yfds op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_&Keeps&_);destruct(remaining_setup_checks op Op)as(Checked&Tail).
refine(YdFE(Yo5 op)s J(YhS op)(ev+n2w 240)%w Same(buffer_warm_leaf op)remaining_setup_call _ _ _ Checked Keeps s t(reached_root _ _) (conj Ps Buf)Key Run).
- intros q Allow x y R(Px&B)Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
+exact(Leaf q M Fr Root Geo L x y R(conj Px B)E).
+subst q;split;[exact(Yfa4 x y(YhS op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R)Fr Root Px Word E)|exact(YddR x y(YhS op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R)Fr Root(proj1 Px)Word E B)].
+subst q;destruct(proj2 Px)as(Ix&Handles).
pose proof(YddP op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite Yq;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(Yfde input ctxt s0 k sys dispatch(Yo5 op)s x y lower(YhS op)(YddO op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R(proj1 Px)Ix Word ltac:(change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia)ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia)E)as(u&last&At&Pu&Bu&Iu&Hu&Rest&Eq).
apply(Same last y Eq);exact(YdEM(Yo5 op)s J Same buffer_setup_leaf remaining_setup_call(fun q C=>Leaf q M Fr Root Geo C)Call _ Tail u last At(conj(conj Pu(conj Iu Hu))(Bu B))Rest).
- intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
Qed.
End QbHi.
Module QbHj.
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
Import QT.
Open Scope N_scope.
Import QQ Qap Qa2 Qpy Qa7 QJ QaM Qaj Qbr Qbb.
Import alignment.
Import Qac QY Qah QG QJ.
Import SourceSemantics Parameters.
Import Qbk ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QjM Qft QGo QlI QaM QCO Qqq QbD QeU QbG8 QyM QGj QbEG QrX QbHK QTa QbHi Qai Qan Qba QHG Qct.
Theorem Yfdu {scope:prog 64} input ctxt s0 k sys dispatch op s t ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->reached scope dispatch(Yh(Yax op))s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx -> (op=244 \/op=250) ->Ykn ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in Yff s bs pl rows n bo arr tx log builder msg fence first ->P s ->Yad s ev ->evaluate(Yh(Yax op),s)=(Some(panSem.Return ret),t) ->YdfB t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Active Handler U Saved Time Floor Order Op Geo Fr SeparatedRanges ready Entries Live Buf Run.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active Handler))as Site.
pose proof Live as(Ars&Ar&Stack&Links&a&b&G).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YfaF op s t ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b ltac:(tauto)Ms Ars Ar Geo Fr SeparatedRanges Stack(conj Buf Entries)Links G Run)as(u&last&Suffix&Body&End&Key&Bu&ArsU&ArU&StU&LinkU&GU).
assert(Cut:prefix_target YgI[] (YpE op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(YpE op)))after_started))by(destruct Op as[->| ->];reflexivity).
destruct(YfRS op _ u last ret Op eq_refl Cut(path_mapped _ _ _ _ Ms Suffix)Body)as(pre&en&mid&flag&Prefix&Data&Inner&Call&Args&Exit&SuffixTransfer).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Suffix Inner))as At.
assert(AtU:ready u)by(exact(conj ArsU(conj ArU(conj StU(conj LinkU(ex_intro _ a(ex_intro _ b GU))))))).
destruct Bu as(Bu&Iu).
destruct(Yfdt input ctxt s0 k sys dispatch op u pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active(reached_trans _ _ _ _ _ _ Handler Suffix)U Saved Time Floor Order Op(proj1 Geo)(proj1(proj2 Geo))Fr SeparatedRanges(conj AtU Iu)Bu Key Prefix)as((Pre&Ipre) &Bpre).
assert(En:ready en).
{ apply(Ype pre en ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data));[rewrite(YbH _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity|exact Pre]. }
assert(Ien:Yff en bs pl rows n bo arr tx log builder msg fence first).
{ apply(lookup_handles_data pre en bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data));[rewrite(YbH _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity]. }
destruct En as(ArsE&ArE&StE&LinkE&ac&sk&GE).
destruct(classic(flag=ValWord(n2w 1)))as[One|Zero].
2: { assert(Rejected:YeN t ev rec bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(YfRM en mid ev rec flag bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)(proj1 Geo)(conj StE Ien)Call Zero)as(_&Im).
exact(YkO last t ev rec bs pl rows n bo arr tx log builder msg fence first End(SuffixTransfer ev rec bs pl rows n bo arr tx log builder msg fence first(proj1 Geo)Im)). }
destruct Rejected as(S&It);split;[exact It|exists ev,rec;split;[exact(proj1 Geo)|split;[|exact(conj(proj1(proj2 Geo))S)]]].
destruct Live as((hp&fp&sp& (_&Fp&Sp) &_&_&Low&Ord&_) & (f&top&Fp' &Sp' &Inside) &_).
rewrite Sp in Sp';injection Sp' as<-;lia.
}
pose proof(eq_trans End(Exit One))as Eq;subst flag.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(YfdP input ctxt s0 k _ s en mid ev rec tail bs pl rows n bo arr tx log builder msg fence first ac sk D Site Kind(reached_trans _ _ _ _ _ _ Suffix Inner) (proj1 StE)ArsE ArE Geo Ien(YdDb en bs pl rows n bo arr tx log builder msg fence first root ev ac sk GE(proj1 Geo)LinkE)Call Args Floor)as(Im&child&cr&Fc&Low&Gap&St).
split;[exact(YNW mid t bs pl rows n bo arr tx log builder msg fence first Eq Im)|].
exists child,cr;split;[exact Fc|split;[exact Low|split;[exact Gap|]]].
exact(YiU mid t child cr(f_equal(@Yx _)Eq)St).
Qed.
End QbHj.
Module QbHk.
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
Import SourceSemantics Parameters.
Import Qai QN QT QJ Qaf QaM Qdc.
Import ProtectedGlobal.
Import QG Qaj QY QgW QaX QaT Qan QhI QbY Qab Qat QfS Qa9 Qba Qap Qao Qay Qbr Qa2 Qpy Qa7 Qct QMs Qqq QKr QCO Q1c QbD QdU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QaM Qqq QKr.
Import Qa7 QCO Q1c QbD.
Import QeU.
Import QaH Qay Qao Qbc Qct QTa Qgz QaF FrameIterationWork QdU.
Import QbHj.
Theorem Yfdv input ctxt s0 k sys head op s t lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx -> (op=244 \/op=250) ->Ykn ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->eval s Yar=Some(ValWord(n2w op)) ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yad s ev ->evaluate(Yz,s)=(None,t) ->YdfB t bs pl rows n bo arr tx log builder msg fence first \/ (exists exn z,evaluate(dispatcher,Ya2 s(n2w op))=(Some(Exception(strlit "EvmErr")exn),z)).
Proof.
intros D start main Sys Drive Site U P Time Floor Order Op Sep Fr Geo Fetch Ix Live Buf Call.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Cs _ _(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Drive Site)))).
pose proof(Yjn driver head s t(n2w op)C Site Fetch Call)as Ds.
destruct(Yaz YA Yz s)as(j&W).
destruct(YhL s t(n2w op)j C Fetch Call W)as(z&cost&Price& [(rv&Run& -> &_)|(exn&h&Fail&_)]).
2:{ right;exists exn,z;exact Fail. }
destruct(Yerp driver head(Ya2 s(n2w op))z op rv Op C eq_refl Ds Run)as(en&last&ret&Hen&Entry&Body&End).
pose proof(f_equal(@Yx _)Entry:Yx en=Yx s)as Data.
pose proof(Yfdu input ctxt s0 k sys head op en last ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Drive Hen U P Time Floor Order Op Sep Fr Geo(YNW s en bs pl rows n bo arr tx log builder msg fence first Entry Ix) (Ype s en ev rec root bs pl rows n bo arr tx log builder msg fence first Data(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Live)(Yem s en ev Data Buf)Body)as Good.
assert(Same:Yj(set_locals(locals s)z)=Yj last)by exact End.
assert(Transfer:YdfB last bs pl rows n bo arr tx log builder msg fence first ->YdfB(set_locals(locals s)z)bs pl rows n bo arr tx log builder msg fence first).
{ intros(I&active&ptr&F&Low&Gap&St);split;[exact(YNW last _ bs pl rows n bo arr tx log builder msg fence first Same I)|exists active,ptr;split;[exact F|split;[exact Low|split;[exact Gap|change(Ya9(Yj(set_locals(locals s)z))active ptr);now rewrite Same]]]]. }
left;exact(Transfer Good).
Qed.
End QbHk.
Module QbHl.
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
Open Scope N_scope.
Import Parameters.
Import QJ QT QN QQ Qab QaF FrameIterationWork.
Local Opaque evaluate Yi.
Import QTa QrX Q9r QFX QgH.
  Lemma Yfdw {F}(s z t:state 64 F)exn bs pl rows n bo arr tx log builder msg fence first:mapped z ->YdfB z bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yxl,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->YdfB t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(Ix&ev&rec&Fr&Low&Gap&Stack)Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in*.
destruct(Yiv caught t exn(proj1 M)eq_refl Catch)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YkO z entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl(conj Stack Ix))as((Ev&Cur&Empty&Placed) &G).
pose proof(YYP entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(Ydf2 entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first M G Empty Ev Fr Cur Low Gap Arg Body)as Iu.
destruct(YkO u t ev rec bs pl rows n bo arr tx log builder msg fence first End(conj St Iu))as(S&I).
split;[exact I|exists ev,rec;auto].
Qed.
End QbHl.
Module QbHm.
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
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qdc.
Import QU ProtectedGlobal.
Import QG QQ Qaj QY QgW QaX Qac Qah QaT Qan QhI QbY Qab Qat QfS Qa9 Qba Qap Qao Qay Qbr Qa2 Qpy Qa7 QMs Qft Qqq QKr QCO Q1c QbD QdU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs Qft QaM Qqq QKr.
Import Qa7 QCO Q1c QbD.
Import QeU.
Import QaH Qay Qao QTa Qgz QaF FrameIterationWork QdU.
Import QvL QaP Qa3 QbG4 Qbp QnA QbHk QbFR QbHl QrX QY QbF.
Theorem Yfdx input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->let L:=fun st=>YdfB st bs pl rows n bo arr tx log builder msg fence first in L head -> (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->~YdD3 a ->L a ->Yff b bs pl rows n bo arr tx log builder msg fence first/\(Ya b(strlit "go")(n2w 0) \/L b)) -> (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->~Ydf7 a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a -> ((w2n op<>244/\w2n op<>250) ->L b) /\ ((w2n op=244 \/w2n op=250) ->exists ev rec tail root,Ykn ev rec tail/\YH root/\(root=ev \/w2n ev+280<=w2n root) /\Ygs a ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yad a ev) /\ ((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,Ykn ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached driver head(Yh(Yax(w2n op)))en ->Ygs en ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yad en ev ->Yff en bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh(Yax(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->lower<=clock last ->L last)) ->evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->forall x,driver_prefix head x ->reached driver head Yce x/\Yff x bs pl rows n bo arr tx log builder msg fence first/\(Yam Yap x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
apply(YfaA head ended rv lower bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Hd))Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary&Layout&Exit).
destruct(classic(w2n op=244 \/w2n op=250))as[Call|Different];[|apply Ordinary;tauto].
destruct(Layout Call)as(ev&rec&tail&root&Sep&Fr&Geo&Ready&Buf).
destruct(Yfdv input ctxt s0 k sys head(w2n op)a b lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr Geo Fetch(proj1 La)Ready Buf Step)as[Done|[exn[z Fail]]];[exact Done|].
assert(Ma:mapped a)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd At)))).
pose proof(Yjn Yz a a b(n2w(w2n op)) (proj1 Ma) (reached_root _ _)Fetch Step)as Ds.
destruct(YfXy Yz a(Ya2 a(n2w(w2n op)))z(w2n op)exn Call(proj1 Ma)eq_refl Ds Fail)as(en&last&Hen&Entry&Body&End).
pose proof(f_equal(@Yx _)Entry:Yx en=Yx a)as Data.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hen Step Body)as TimeLast.
pose proof(Exit Call ev rec tail root en last exn Sep Fr Geo(reached_trans _ _ _ _ _ _ At Hen) (Ype a en ev rec root bs pl rows n bo arr tx log builder msg fence first Data(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Ready) (Yem a en ev Data Buf) (YNW a en bs pl rows n bo arr tx log builder msg fence first Entry(proj1 La))Body(N.le_trans _ _ _ Bound TimeLast))as(I&child&ptr&F&Low&Gap&Stack).
destruct(Yaz YA Yz a)as(j&W).
destruct(YhL a b(n2w(w2n op))j(proj1 Ma)Fetch Step W)as(z' &cost&Price& [(val&Run' &_)|(err&h&Run' &Catch&_)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as<- <-.
refine(Yfdw a z b exn bs pl rows n bo arr tx log builder msg fence first(YI _(Ya2 a(n2w(w2n op)))_ _ Fail Ma)_ Catch).
destruct(YkO last z child ptr bs pl rows n bo arr tx log builder msg fence first End(conj Stack I))as(Sz&Iz).
split;[exact Iz|exists child,ptr;auto].
Qed.
End QbHm.
Module QbHn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qmy Qak Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaM QQR QK4 Qon QCO Qmy Qf2.
Import extra.
Local Example masked_quiet:YeU(strlit "to_address_masked")=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yfdy {F} key sh f args q root(start s t:state 64 F)err price:Ytk f=Some price ->code s=Yi ->reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(Exception(strlit "EvmErr")err),t) ->Yx t=Yx s \/exists mid last,Yzo s mid key f args/\reached root start q mid/\ evaluate(q,mid)=(Some(Exception(strlit "EvmErr")err),last) /\Yj t=Yj last.
Proof.
intros Price C Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
- destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
right;exists(set_var key v(set_locals(locals s)z)),last;split.
+exists vs,b,ls,rt,v,z;exact(conj A(conj L(conj Call eq_refl))).
+split;[eapply reached_child;[exact Site|eapply continuation_run;eassumption]|exact(conj Tail eq_refl)].
- injection E as -> -> <-.
unfold Ytk in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
+apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as Eq;subst b.
left;exact(YR8(set_locals ls(dec_clock s))z _ _ C Call).
+destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate Price].
exfalso;exact(YjH(b,set_locals ls(dec_clock s))C(YsZ _ _ _ _ _ _ C Entry masked_quiet)_ _ Call err eq_refl).
Qed.
End QbHn.
Module QbHo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qct Qoa QdE Qft QjM QaM QQ QQR QK4 QSo QCO QbG5 QbD QeU QbHn QrX QyM.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem Yfdz {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev -> (Yad s ev/\Yff s bs pl rows count bo arr tx log builder msg fence first) ->Ygl s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s -> (bound=true ->Ya s operand_name(ev+n2w 240)%w) ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ret),t) ->YeN t ev rec bs pl rows count bo arr tx log builder msg fence first \/exists u last,reached root start tail u/\evaluate(tail,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yj t=Yj last/\ (Yad u ev/\Yff u bs pl rows count bo arr tx log builder msg fence first) /\Ygl u ev rec bs pl rows count bo arr tx log builder msg fence first a b/\Yp3 s u ev/\globals u=globals s/\(scanned_to operand_name fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac Y0L Scan s t:=right;injection Scan as<- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- Y0L Scan s t.
- destruct p;try solve[Y0L Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(Ytk f)as[cost|]eqn:Price;[|Y0L Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Yfdy _ _ _ _ _ _ _ _ _ _ _ Price(proj1 M)Site Run)as[Same|(mid&last&Bind&At&Body&End)].
{ left;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);split.
- exact(YiU s t ev rec Same(proj1 Live)).
- exact(lookup_handles_data s t _ _ _ _ _ _ _ _ _ _ _ _(proj2 Buf)Same D B). }
destruct(Y1I s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New&Hi&Gl).
assert(Mid:mapped mid)by(destruct Bind as(vs&body&ls&rt&val&z&_&_&Call& ->);exact(YI _ _ _ _ Call M)).
pose proof(YdEU operand_name s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
pose proof(YfaB s mid _ f _ ev cost Price M Fr(proj1(proj1 Live))Bind(proj1 Buf))as Bmid.
pose proof(Y3L s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr(proj1(proj1 Live))Bind(proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr(conj Bmid Hmid)New At NextTo Body)as[Early|(u&fin&Reach&Eval&Data&Bu&Group&High&Gend&To)].
{ left;exact(YkO last t ev rec _ _ _ _ _ _ _ _ _ _ _ _ End Early). }
right.
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.
End BufferedTracking.
Theorem Yfe0 {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b: (op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YH ev ->(Yad s ev/\Yff s bs pl rows n bo arr tx log builder msg fence first) ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Yh(Yax op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first \/exists u last,reached(Yh(Yax op))s(YpE op)u/\ evaluate(YpE op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yj t=Yj last/\ (Yad u ev/\Yff u bs pl rows n bo arr tx log builder msg fence first) /\Ygl u ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yp3 s u ev/\globals u=globals s/\Ya u(YhS op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold YpE,YcNI.
destruct(scan_message_operands 8(Yh(Yax op)))as[q price]eqn:Cut;cbn.
destruct(Yfdz(YhS op)8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live(reached_root _ s)ltac:(discriminate)Run)as[Early|(u&last&R&E&Frame&Bu&G&Hi&Gl&Key)];[left;exact Early|right].
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End QbHo.
Module QbHp.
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
Import QT.
Open Scope N_scope.
Import QU QQ Qap Qa2 Qpy Qa7 QJ QaM QmC Qbr.
Import alignment.
Import Qar QJ.
Import SourceSemantics Parameters.
Import Qct QHG QdJ Qb2 ProtectedGlobal Qat Qa9.
Import Qoa Qab QMs QjM Qft QCO QbG6 QbD QeU QbG7 QbHo QrX.
Theorem Yfe1 {F} op(s t:state 64 F)ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b: (op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YZ s ->child_arena s rec ->Ykn ev rec tail ->YH root -> (root=ev \/w2n ev+280<=w2n root) ->Ya9 s ev rec ->(Yad s ev/\Yff s bs pl rows n bo arr tx log builder msg fence first) ->Ybi s ev msg ->Ydk s bs pl rows n bo arr tx log builder msg fence first root a b ->evaluate(Yh(Yax op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first \/exists u last,reached(Yh(Yax op))s(YpE op)u/\ evaluate(YpE op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yj t=Yj last/\ Ya u(YhS op)(ev+n2w 240)%w/\(Yad u ev/\Yff u bs pl rows n bo arr tx log builder msg fence first) /\YZ u/\child_arena u rec/\Ya9 u ev rec/\Ybi u ev msg/\ Ydk u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(YdDb s bs pl rows n bo arr tx log builder msg fence first root ev a b G(proj1 Geo)Links)as Child.
destruct(Yfe0 op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M(proj1 Geo)Buf(conj Stack Child)Run)as[Done|(u&last&R&Body&Eq&Bu& (St&New) &High&Gl&Key)];[left;exact Done|right].
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h&f&top&Ptr&Ord);exists h,f,top;split;[unfold YaH in*;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in*;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(YdE1 s u ev root High Fr Above)as(KeepA&KeepB).
assert(Share:Ybi u root msg).
{ destruct G as(_& (floor&A&B&_) &_);destruct New as(_& (hp&Pa&Pb&_) & (At&Bt));unfold Ybi;split;congruence. }
exact(YdDb u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End QbHp.
Module QbHq.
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
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qdc.
Import QU ProtectedGlobal.
Import QG QQ QY QgW QaX Qac Qah QaT Qan QhI QbY Qab Qat QfS Qa9 Qba Qap Qbr Qa2 Qpy Qa7 QMs QjM Qqq QKr QCO Q1c QbD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QjM QaM Qqq QKr.
Import Qa7 Q1c QbD.
Import QeU.
Import QaH QTa QaF FrameIterationWork.
Import QvL QaP Qa3 Qbp QnA QrX QY QbF QbHm QbHp QK4 QCO.
Theorem Yfe2 input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->let L:=fun st=>YdfB st bs pl rows n bo arr tx log builder msg fence first in L head -> (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->~YdD3 a ->L a ->Yff b bs pl rows n bo arr tx log builder msg fence first/\(Ya b(strlit "go")(n2w 0) \/L b)) -> (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->~Ydf7 a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a -> ((w2n op<>244/\w2n op<>250) ->L b) /\ ((w2n op=244 \/w2n op=250) ->exists ev rec tail root,Ykn ev rec tail/\YH root/\(root=ev \/w2n ev+280<=w2n root) /\Ygs a ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yad a ev) /\ ((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,Ykn ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached driver head(YpE(w2n op))en ->Ya en(YhS(w2n op))(ev+n2w 240)%w ->Ygs en ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yad en ev ->Yff en bs pl rows n bo arr tx log builder msg fence first ->evaluate(YpE(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->lower<=clock last ->L last)) ->evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->forall x,driver_prefix head x ->reached driver head Yce x/\Yff x bs pl rows n bo arr tx log builder msg fence first/\(Yam Yap x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
apply(Yfdx input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first D Sys Hd U P Cut Floor Order Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary&Layout&Exit).
split;[exact Ordinary|split;[exact Layout|]].
intros Call ev rec tail root en last exn Geo Fr Place Site Ready Buf Ix Body TimeLast.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars&Ar&Stack&Links&ac&sk&G).
destruct(Yfe1(w2n op)en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk ltac:(tauto)Me Ars Ar Geo Fr Place Stack(conj Buf Ix)Links G Body)as[(S&I)|(u&z&Reach&Eval&End&Key& (Bu&Iu) &Au&Cu&Su&Lu&Gu)].
- split;[exact I|exists ev,rec;split;[exact(proj1 Geo)|split;[|exact(conj(proj1(proj2 Geo))S)]]].
destruct Ready as((hp&fp&sp& (_&Fp&Sp) &_&_&Low&Ord&_) & (f&top&Fp' &Sp' &Inside) &_).
rewrite Sp in Sp';injection Sp' as<-;lia.
- pose proof(Ya7 _ _ _ _ _ _ _ _ Reach Body Eval)as Tz.
destruct(Exit Call ev rec tail root u z exn Geo Fr Place(reached_trans _ _ _ _ _ _ Site Reach)Key(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu))))))Bu Iu Eval(N.le_trans _ _ _ TimeLast Tz))as(I&child&ptr&F&Low&Gap&St).
destruct(YkO z last child ptr bs pl rows n bo arr tx log builder msg fence first End(conj St I))as(S&J).
split;[exact J|exists child,ptr;auto].
Qed.
End QbHq.
Module QbHr.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM Qay QbM QQ QSF.
Open Scope N_scope.
Import finite_map.
Import QN QlI QJ Qa5.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QAQ Qji Qab QEt Qq8 QcA QjM Qaj Qac Qap Qf2 QGj QSe.
Local Example Ybvv:evm_free YeU after_started=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfe3 {F} op(s t:state 64 F)err: (op=244 \/op=250) ->mapped s ->evaluate(YpE op,s)=(Some(Exception(strlit "EvmErr")err),t) ->evaluate(Yo5 op,s)=(Some(Exception(strlit "EvmErr")err),t) \/exists pre en mid,evaluate(Yo5 op,s)=(None,pre) /\Yx pre=Yx en/\ reached(YpE op)s(Yh guestFn_generic_call)en/\ Ymc en/\ evaluate(Yh guestFn_generic_call,en)=(Some(Exception(strlit "EvmErr")err),mid) /\ Yj t=Yj mid.
Proof.
intros Kind M Run.
assert(Cut:prefix_target YgI[] (YpE op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(YpE op)))after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(YDG _ _ _ Cut _ _ _ _ _ _(reached_root _ s)Run)as[Early|(site&last&Path&Site&Bind)];[left;exact Early|right].
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Bind].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate Bind].
destruct(clock site=?0)eqn:Tick;[discriminate Bind|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Bind.
assert(Q:Ymc(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(YlT _ _ _ _ Site)).
pose proof(YdEI op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlT _ _ _ _ Site),(proj1 M)in Fn;apply Yap8 in Fn;subst b.
assert(Entry:QJ.entry_call site(strlit "generic_call")(fst(Yls(YpE op)))(Yh guestFn_generic_call)ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ _ _ _ _ Entry))as At.
destruct(evaluate(Yh guestFn_generic_call,_))as[[r|]mid]eqn:Body;[destruct r|];try discriminate Bind.
- destruct(_&&_)%bool;[|discriminate Bind].
destruct(evaluate(after_started,_))as[r fin]eqn:Tail;injection Bind as ->_.
exfalso;refine(YjH(after_started,_)_ Ybvv _ _ Tail err eq_refl).
exact(proj1(YI _ _ _ _ Body(path_mapped _ _ _ _ M At))).
- injection Bind as -> -> <-.
exists pre,(set_locals ls(dec_clock site)),mid;exact(conj Exec(conj Data(conj At(conj Q(conj Body Exit))))).
Qed.
End QbHr.
Module QbHs.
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
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qdc.
Import QU ProtectedGlobal.
Import QG QQ QY QgW QaX Qac Qah QaT Qan QhI QbY Qab Qat QfS Qa9 Qc7 Qkt Qba QO5 QBM Qap Qbr Qa2 Qpy Qa7 Qlk Qbb Qbk QMs QjM Qq8 Qqq QKr QCO Q1c QbD QdU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbk ProtectedGlobal Qat Qa9.
Import Qab QMs QjM QaM Qqq QKr.
Import Qa7 Q1c QbD.
Import QeU.
Import QaH QTa QaF FrameIterationWork QdU.
Import QvL QaP Qa3 Qbp QnA QrX QY QbF QK4 QCO QbHq QbHr QbHi Qq8 QyM.
Theorem Yfe4 input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->let L:=fun st=>YdfB st bs pl rows n bo arr tx log builder msg fence first in L head -> (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->~YdD3 a ->L a ->Yff b bs pl rows n bo arr tx log builder msg fence first/\(Ya b(strlit "go")(n2w 0) \/L b)) -> (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->~Ydf7 a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a -> ((w2n op<>244/\w2n op<>250) ->L b) /\ ((w2n op=244 \/w2n op=250) ->exists ev rec tail root,Ykn ev rec tail/\YH root/\(root=ev \/w2n ev+280<=w2n root) /\Ygs a ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yad a ev) /\ ((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,Ykn ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached driver head(YpE(w2n op))en ->Ya en(YhS(w2n op))(ev+n2w 240)%w ->Ygs en ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yad en ev ->Yff en bs pl rows n bo arr tx log builder msg fence first -> (evaluate(Yo5(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->lower<=clock last ->L last) /\ (forall g,reached(YpE(w2n op))en Ybn g ->Ygs g ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yad g ev ->Yff g bs pl rows n bo arr tx log builder msg fence first ->Ymc g ->evaluate(Ybn,g)=(Some(Exception(strlit "EvmErr")exn),last) ->lower<=clock last ->L last))) ->evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->forall x,driver_prefix head x ->reached driver head Yce x/\Yff x bs pl rows n bo arr tx log builder msg fence first/\(Yam Yap x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
apply(Yfe2 input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first D Sys Hd U P Cut Floor Order Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary&Layout&Exit).
split;[exact Ordinary|split;[exact Layout|]].
intros Call ev rec tail root en last exn Geo Fr Place Site Key Ready Buf Ix Body TimeLast.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd Site)))as Me.
destruct(Yfe3(w2n op)en last exn Call Me Body)as[Early|(pre&g&mid&Prefix&Data&Reach&Quiet&Throw&End)].
- exact(proj1(Exit Call ev rec tail root en last exn Geo Fr Place Site Key Ready Buf Ix)Early TimeLast).
- destruct(Yfdt input ctxt s0 k sys head(w2n op)en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Prefix)as((Pre&Ipre) &Bpre).
assert(Dom:memaddrs g=memaddrs pre)by(rewrite(YbH _ _ _ _ Reach),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity).
assert(Byte:be g=be pre)by(rewrite(reached_byte_order _ _ _ _ Reach),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity).
pose proof(Ya7 _ _ _ _ _ _ _ _ Reach Body Throw)as Tmid.
destruct(proj2(Exit Call ev rec tail root en mid exn Geo Fr Place Site Key Ready Buf Ix)g Reach(Ype pre g ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data)Dom Byte Pre) (Yem pre g ev(eq_sym Data)Bpre) (lookup_handles_data pre g bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data)Dom Byte)Quiet Throw(N.le_trans _ _ _ TimeLast Tmid))as(I&child&ptr&F&Low&Gap&St).
destruct(YkO mid last child ptr bs pl rows n bo arr tx log builder msg fence first End(conj St I))as(S&J).
split;[exact J|exists child,ptr;auto].
Qed.
End QbHs.
Module QbHt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import QbED QbEE QsU QC7 QvD QrX QbEF QbEK Qf2.
Local Example refund_quiet:evm_free YeU YqQ=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfe5 {F}(s t:state 64 F)ev rec rv bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YTn,s)=(Some(Exception evm_tag rv),t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(YH2(Ywf 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YH2(Ywf 72 "reservoir")_ u t rv(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YH2 YqQ _ v t rv(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))refund_quiet End)as(w&Cond&Push).
pose proof(YfRJ s u ev rec(YfP(strlit "ev")64)(Op Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])bs pl rows n bo arr tx log builder msg fence first eq_refl Fr I A)as Iu.
pose proof(YfRJ u v ev rec(YfP(strlit "ev")72)(Op Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])bs pl rows n bo arr tx log builder msg fence first eq_refl Fr Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YfRK v w ev rec bs pl rows n bo arr tx log builder msg fence first Mv Fr Iv Cond)as Iw.
exact(Ysa YLr w t ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first reject_push_effect(YI _ _ _ _ Cond Mv)Fr Iw Push eq_refl).
Qed.
End QbHt.
Module QbHu.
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
Import QT QN.
Open Scope N_scope.
Import Qap Qa2 Qpy Qa7 QJ QaM Qlt.
Import alignment.
Import Qaa QJ.
Import SourceSemantics Parameters.
Import Qqz.
Import MessageFields QrX Qj6 QSx QaG Qct.
Local Opaque evaluate Yi.
Lemma Yfe6 {F}(s t:state 64 F)ev rec gas bank val bs pl rows n bo arr tx log builder msg fence first:code s=Yi ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YapJ s gas bank ->evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return val),t) -> (exists m,val=ValWord m) /\ YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fr((Ev&Cur& (empty&Empty) &Stack) &Ix)Args Run.
pose proof Stack as(base&height&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Floor&Ord&Top).
destruct(YPx s t fp sp val C Sp Fp Ord Run)as(m&V&Low&High&Globals).
destruct(YTT s t fp sp gas bank val C Sp Fp Ord Args Run)as(region&Above&End&Keep).
assert(Key:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Globals,FLOOKUP_UPDATE;match goal with|-context[if ?b then _ else _]=>destruct b eqn:E end;[congruence|reflexivity]. }
split;[now exists m|split].
- unfold Ya9,YF;rewrite Key by discriminate;split;[exact Ev|].
rewrite Key by discriminate;split;[exact Cur|split].
+exists empty;rewrite Key by discriminate;exact Empty.
+apply(YfA2 s t ev Stack).
*intros a(i&In& ->);apply Keep;right.
pose proof(proj1(proj2 Fr))as Fit;change(w2n ev+280<=2965299200)in Fit.
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*exists fp,m;split;[rewrite Key by discriminate;exact Fp|].
rewrite Globals,FLOOKUP_UPDATE;split;[reflexivity|lia].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YVZ s t bs pl rows n bo arr tx log builder msg fence first Ix _ D B _).
+intros k In;apply Key;destruct In as[<-|[<-|[<-|[]]]];discriminate.
+intros a H;apply Keep;left;lia.
Qed.
End QbHu.
Module QbHv.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ Qap Qa2 Qpy Qa7 QsU QJ Qlk Qos Qtj QaM QcA Qaj Qa5 Qbb Qt9.
Import alignment.
Import Qos QJ.
Import SourceSemantics Parameters.
Import QHb.
Import MessageFields QrX.
Local Opaque evaluate Yi.
Import QbHu QSe Ql4 QBF Qf2 QbEM Qji Qbk.
Lemma Yfe7 {F}(s t:state 64 F)ev rec err bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(snd YxW,s)=(Some(Exception evm_tag err),t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run.
destruct(YDG _ _ _ QHb.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)as[Early|(v&last&Path&Here&Bind)].
{ destruct(evaluate_invariants _ _ _ _ Early)as(D&_&B&_).
exact(Ydem s t ev rec bs pl rows n bo arr tx log builder msg fence first(YgH _(@Yd3s F)_ child_prefix_is_read_only s t _(proj1 M)Early)D B I). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(w&Prefix&Data).
pose proof(YgH _(@Yd3s F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep.
pose proof(Ydem s v ev rec bs pl rows n bo arr tx log builder msg fence first(eq_trans(eq_sym Data)Keep)(YbH _ _ _ _ Here)(Qbk.reached_byte_order _ _ _ _ Here)I)as Iv.
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,Ybn in Bind,Here;rewrite YapS in Bind,Here.
assert(Avoid:@YbOI F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YI3 x vs p ls rt Look)as(-> &_).
exact(YjH(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yd6k true _ _ _ _(strlit "cm")One(strlit "child_message")YapR launch_tail err Cv Avoid Here Bind)as(vs&b&ls&rt&val&mid&fin&Args&Look&R&Body&Launch&Tail&End).
rewrite Cv in Look;destruct(YI3(dec_clock v)vs b ls rt Look)as(-> &gas&bank&Typed).
destruct(Yfe6(set_locals ls(dec_clock v))mid ev rec gas bank val bs pl rows n bo arr tx log builder msg fence first Cv Fr(YkO v(set_locals ls(dec_clock v))ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Iv)Typed Body)as([m ->] &Im).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in*end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(YlT _ _ _ _ Launch);exact(proj1 M)).
pose proof(YfRY site fin m err Cs Cm Tail)as Same.
apply(YkO fin t ev rec bs pl rows n bo arr tx log builder msg fence first(eq_trans Exit End)).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
exact(Ydem site fin ev rec bs pl rows n bo arr tx log builder msg fence first Same D B(YkO mid site ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Im)).
Qed.
End QbHv.
Module QbHw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qbk Qac.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Q7k QrX Qbk Qlk QbEK QbHt QbHv Qf2.
Theorem Yfe8 {F}(s t:state 64 F)ev rec err bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run;pose proof(proj1 I)as(Ev&Cur& (empty&Empty) &Placed).
destruct(YfRV s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YeN u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(YfRI s u ev rec bs pl rows n bo arr tx log builder msg fence first Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbk.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in*;tauto. }
apply(YkO last t ev rec bs pl rows n bo arr tx log builder msg fence first End).
destruct Cases as[->| ->].
- exact(Yfe5 u last ev rec err bs pl rows n bo arr tx log builder msg fence first Mu Fr Iu Branch).
- exact(Yfe7 u last ev rec err bs pl rows n bo arr tx log builder msg fence first Mu Fr Iu Branch).
Qed.
End QbHw.
Module QbHx.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import Qab Qaq QU QKr QaN Qbg Q1c Qf2.
Section exceptional.
Context {F:Type}(root:prog 64)(start:state 64 F)(P Q:state 64 F->Prop)(key:mlstring)(w:word 64).
Variable transfer:forall x y,Yj y=Yj x ->P x ->P y.
Variable exit_frame:forall x y,Yj y=Yj x ->Q x ->Q y.
Variables(leaf:prog 64->bool)(allow:funname->bool).
Hypothesis normal:forall p,fallthrough_check leaf allow p=true ->keeps_operand_on_descent key leaf p=true ->forall x t,reached root start p x ->P x ->Ya x key w ->evaluate(p,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->YdFD root start P key w site f args.
Hypothesis leaves:forall q,leaf q=true ->forall x t err,reached root start q x ->P x ->Ya x key w ->evaluate(q,x)=(Some(Exception evm_tag err),t) ->Q t.
Hypothesis throws:forall site f args,allow f=true ->YJ site f args ->forall x b ls rt err t,reached root start site x ->P x ->Ya x key w ->QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->Q t.
Theorem Yfe9 p:fallthrough_check leaf allow p=true ->keeps_operand_on_descent key leaf p=true ->forall x t err,reached root start p x ->P x ->Ya x key w ->evaluate(p,x)=(Some(Exception evm_tag err),t) ->Q t.
Proof.
induction p;cbn[fallthrough_check keeps_operand_on_descent];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ _ x t err R Px Key E;exact(leaves q H x t err R Px Key E)|]end;try discriminate.
- intros Check Keep x t err R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(exit_frame z);[reflexivity|];apply andb_true_iff in Keep as[No Sh];eapply(IHp Check Sh en z err);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|apply Yat;[apply YdFC;exact No|exact Key]|exact B].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E;apply andb_true_iff in Keep as[Frame AB];apply andb_true_iff in AB as[KA KB].
{ injection E as -> <-;exact(IHp1 A KA x z err(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Px Key L). }
apply(IHp2 B KB z t err);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(normal p1 A KA x z);[eapply reached_child;[exact R|constructor]|exact Px|exact Key|exact L]|unfold Ya;rewrite(Ybg key p1 Frame x z None L Logic.I);exact Key|exact E].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[cond]| |]|]eqn:V in E;try discriminate.
apply andb_true_iff in Keep as[KA KB];pose proof(branch_run e p1 p2 x cond V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A KA x t err(reached_child _ _ _ _ _ _ R Path)Px Key E)|exact(IHp2 B KB x t err(reached_child _ _ _ _ _ _ R Path)Px Key E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check Keep x t err R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Check(conj eq_refl eq_refl)x b ls rt err z R Px Key)end;[exists vs;auto|exact B].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
2:{ injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Allow(conj eq_refl eq_refl)x b ls rt err z R Px Key)end;[exists vs;auto|exact B]. }
destruct(_&&_)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:QJ.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(exit_frame u);[reflexivity|];apply andb_true_iff in Keep as[No Shd];apply(IHp Check Shd en u err At);[apply(transfer z en eq_refl)|apply Yat;[apply YdFC;exact No|exact Key]|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow(conj eq_refl eq_refl)x b ls rt _ z R Px Key)end;[exists vs;auto|exact B].
Qed.
End exceptional.
End QbHx.
Module QbHy.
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
Import QT QN.
Open Scope N_scope.
Import QQ Qap Qa2 Qpy Qa7 QJ QaM Qaj Qak.
Import alignment.
Import QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QaM QKr Qcf QJp QCO.
Import Qpy Q1c Qbf QQ Qa7 QakB QbHh Qf2 Q4e.
Lemma YfeA {F}(x t:state 64 F)f args b ls rt err:mapped x ->remaining_setup_call f=true ->QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->Yx t=Yx x.
Proof.
intros M Allow Entry Run.
pose proof Entry as(vs&_&L&_).
set(en:=set_locals ls(dec_clock x))in*.
assert(Quiet:YeU f=true ->False).
{ intro Q;exact(YjH(b,en) (proj1 M) (YsZ x f args b ls rt(proj1 M)Entry Q)_ _ Run err eq_refl). }
apply andb_true_iff in Allow as[Allow NotExt];apply andb_true_iff in Allow as[Allowed Exclude].
apply orb_true_iff in Allowed as[Named|Read].
2:{ rewrite(proj1 M)in L;exact(Yb3 12 f Read vs b ls rt L en t _(proj1 M)Run). }
unfold YdEP in Named;apply Ync in Named;destruct Named as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try discriminate Exclude;try discriminate NotExt;try solve[exfalso;apply Quiet;vm_compute;reflexivity].
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
exact(YbNo en t _ err(proj1 M)Run).
Qed.
Lemma YfeB {F}(x t:state 64 F)q err:mapped x ->buffer_setup_leaf q=true ->evaluate(q,x)=(Some(Exception evm_tag err),t) ->Yx t=Yx x.
Proof.
intros M Allow Run;apply orb_true_iff in Allow as[Store|Read].
- destruct q;try discriminate Store;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
repeat match type of Run with context[match ?v with _=>_ end]=>destruct v;try discriminate Run end.
- exact(YdJ _(Yb3 5)q Read x t _(proj1 M)Run).
Qed.
End QbHy.
Module QbHz.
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
Import SourceSemantics Parameters.
Import Qai Qaa QN QT QJ Qaf QaM Qdc.
Import QU ProtectedGlobal.
Import QG QQ Qaj QY QgW QaX Qad Qac Qah QaT Qan QhI QbY Qab Qat QfS Qa9 Qba Qap Qa2 Qpy Qa7 QMs QjM QlI QKr QCO Q1c QbD QdU QakA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q8J.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QjM QaM QKr QlI.
Import Qa7 QCO Q1c Q8t QIP QakC QakA QdU QbD Qh0 QakS QakB QbHY QbHa QbHh QbHZ QbG0 QbHx QbHy Qf2.
Theorem YfeC {scope:prog 64} input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->reached scope dispatch(YpE op)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx -> (op=244 \/op=250) ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let name:=YhS op in let P:=fun u=>Yfdf u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Yad s ev ->Ya s name(ev+n2w 240)%w -> (forall x y ex,reached(Yo5 op)s(price_and_warm name(YdFf op))x ->P x/\Yad x ev ->Ya x name(ev+n2w 240)%w ->evaluate(price_and_warm name(YdFf op),x)=(Some(Exception evm_tag ex),y) ->P y/\Yad y ev) ->evaluate(Yo5 op,s)=(Some(Exception evm_tag err),t) ->P t/\Yad t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Price Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:YdUY scope dispatch(Yo5 op)s).
{ intros q x f args b ls rt At Here Enter;eapply reached_trans;[exact Parent|exact(Y63 YgI(YpE op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u/\Yad u ev).
assert(Same:forall x y:state 64 _,Yj y=Yj x ->J x ->J y).
{ intros x y E(Px&B);split;[apply(Yfdg x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]|exact(Yem x y ev(f_equal(@Yx _)E)B)]. }
pose proof(Yfdj op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(Yfds op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_&Keeps&_);destruct(remaining_setup_checks op Op)as(Checked&Tail).
assert(Data:forall(x y:state 64 _)p r,J x ->evaluate(p,x)=(r,y) ->Yx y=Yx x ->J y).
{ intros a b p r(Pa&Ba)E Eq;destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
split;[exact(Yfdg a b ev rec root bs pl rows n bo arr tx log builder msg fence first Eq Dom Byte Pa)|exact(Yem a b ev Eq Ba)]. }
refine(Yfe9(Yo5 op)s J J(YhS op)(ev+n2w 240)%w Same Same(buffer_warm_leaf op)remaining_setup_call _ _ _ _ _ Checked Keeps s t err(reached_root _ _) (conj Ps Buf)Key Run).
- apply(YdFE(Yo5 op)s J(YhS op)(ev+n2w 240)%w Same(buffer_warm_leaf op)remaining_setup_call).
+intros q Allow x y R(Px&B)Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
*exact(Leaf q M Fr Root Geo L x y R(conj Px B)E).
*subst q;split;[exact(Yfa4 x y(YhS op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R)Fr Root Px Word E)|exact(YddR x y(YhS op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R)Fr Root(proj1 Px)Word E B)].
*subst q;destruct(proj2 Px)as(Ix&Handles).
pose proof(YddP op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite Yq;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(Yfde input ctxt s0 k sys dispatch(Yo5 op)s x y lower(YhS op)(YddO op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R(proj1 Px)Ix Word ltac:(change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia)ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia)E)as(u&last&At&Pu&Bu&Iu&Hu&Rest&Eq).
apply(Same last y Eq);exact(YdEM(Yo5 op)s J Same buffer_setup_leaf remaining_setup_call(fun q C=>Leaf q M Fr Root Geo C)Call _ Tail u last At(conj(conj Pu(conj Iu Hu))(Bu B))Rest).
+intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
- intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
- intros q Allow x y ex R Jx Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
+exact(Data x y _ _ Jx E(YfeB x y q ex(path_mapped _ _ _ _ M R)L E)).
+subst q;exfalso;exact(YjH(YdFd(YhS op),x) (YN _ _(proj1 M)_ _ R)ltac:(vm_compute;reflexivity)_ _ E ex eq_refl).
+subst q;exact(Price x y ex R Jx Word E).
- intros site f args Allow Here x b ls rt ex y R Jx Word Enter E.
exact(Data(set_locals ls(dec_clock x))y _ _(Same x(set_locals ls(dec_clock x))eq_refl Jx)E(YfeA x y f args b ls rt ex(path_mapped _ _ _ _ M R)Allow Enter E)).
Qed.
End QbHz.
Module QbI0.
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
Import SourceSemantics Parameters.
Import QN QT QJ QaM Qdc.
Import ProtectedGlobal.
Import QQ Qaj QaX QaT QhI QbY Qab Qat QfS Qa9 Qap Qa2 Qpy Qa7 QMs QKr QCO Q1c QDc Q0X.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QvE QBF Qf2 QaMo Q0X QbHy.
Lemma YfeD {F} k sh fn args p(s t:state 64 F)err:evaluate(DecCall k sh fn args p,s)=(Some(Exception evm_tag err),t) ->clock s<>0.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate].
intros Z;rewrite Z in E;discriminate.
Qed.
Lemma YfeE {F} f:f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" ->@YbOI F f.
Proof.
intros H vs p ls rt Look x y ex Code Bad.
assert(Quiet:evm_free YeU p=true).
{ destruct H as[->| ->].
- assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fd in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look];vm_compute;reflexivity.
- assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fc in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look];vm_compute;reflexivity. }
exact(YjH(p,x)Code Quiet _ _ Bad ex eq_refl).
Qed.
Lemma YfeF {F}(s t:state 64 F)err:mapped s ->evaluate(YW0,s)=(Some(Exception evm_tag err),t) ->Yx t=Yx s.
Proof.
intros M Run;unfold YW0 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;discriminate Run].
assert(Avoid:@YEX F Q0X.delegated_warm).
{ intros a b ex Code E;exact(YjH(Q0X.delegated_warm,a)Code eq_refl _ _ E ex eq_refl). }
pose proof(YcNo _ _ s t err(proj1 M)Avoid Run)as E.
change(evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))],s)=(Some(Exception evm_tag err),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate E.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
exact(YfeA s z(strlit "charge_gas") [RField 2(Var Local(strlit "dl"))]b ls rt err M eq_refl(ex_intro _ vs(conj A(conj L Tick)))B).
Qed.
End QbI0.
Module QbI1.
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
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qdc.
Import QU QaS ProtectedGlobal.
Import QG QQ Qak Qaj QY QgW QaX Qad Qac Qah QaT Qan QhI QbY Qab Qat QfS Qa9 Qba Qap Qa2 Qpy Qa7 QMs Qqq QKr QCO Q1c QDc Q34 Qbg Q0X Qajx Qak2 QbD QdU Qak6 Qf8 QDV Q8Y QakA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qajt QbHU QbHW QaS Qh0 QbHT QacC QbI0 QbHZ Qf2.
Theorem YfeG {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t err lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->YdUY scope dispatch anchor origin ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in let Ready:=fun u=>Yd5 u bs pl rows n bo arr tx log builder msg fence first in ordered_message_handles s bs msg ->reached anchor origin(price_and_warm name rest)s ->P s ->Ready s ->Ya s name orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->evaluate(price_and_warm name rest,s)=(Some(Exception evm_tag err),t) -> (Yfdf t ev rec root bs pl rows n bo arr tx log builder msg fence first/\ (Yad s ev ->Yad t ev)) \/exists u last key,reached anchor origin rest u/\P u/\(Yad s ev ->Yad u ev) /\Ready u/\ordered_message_handles u bs msg/\Ya u(strlit "code_address")key/\Yet u bs tx key/\evaluate(rest,u)=(Some(Exception evm_tag err),last) /\Yj t=Yj last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles At Live Ix Original High Fit Run.
assert(Mstart:mapped start).
{ split.
- exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D).
- exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D). }
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold price_and_warm in At,Run.
destruct(Yd6j _ _ _ _ _ _ _ _ _ _(proj1 Ms) (YfeE _(or_introl eq_refl))At Run)as(vs&b&ls&rt&val&z&last&Args&L&CallAt&Call&BodyAt&Body&Exit).
set(en:=set_locals ls(dec_clock s))in*.
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fd L)as ->.
assert(RealPrice:reached scope dispatch YjG en).
{ apply(Origins _ _(strlit "calculate_delegation_cost") [Var Local name]YjG ls rt At(conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(YfeD _ _ _ _ _ _ _ _ Run)]]. }
assert(Same:forall x y:state 64 _,Yj y=Yj x ->P x ->P y).
{ intros x y E;apply(Ype x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
assert(Aen:Ya en(strlit "addr")orig).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Original in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fd in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L];reflexivity. }
assert(PriceEntry:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z/\(Yad s ev ->Yad z ev) /\ordered_message_handles z bs msg/\YaJ(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms:code en=Yi)Fc Look)as ->.
assert(R:reached anchor origin(Yh guestFn_ext_code_of)(set_locals l(dec_clock en)))by(eapply reached_child;[exact CallAt|eapply bound_run;exact Entry]).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(YfdY input ctxt s0 k sys dispatch(set_locals l(dec_clock en))y orig v ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry])U Saved Time Floor(YiX s(set_locals l(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Arg0(or_introl(conj High Fit))Fr Root ltac:(destruct Geo as[->|G];lia) (Same s(set_locals l(dec_clock en))eq_refl Live)Handles E)as(Py&Hy&By).
split;[exact Py|split;[exact By|split;[exact Hy|]]].
destruct Py as(_&_&_&_&a&b& (h&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_) &_);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(YfdZ en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(proj2(PriceEntry pc l sh v y Entry E)))).
pose proof(YdFR en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root(Same s en eq_refl Live)Call Inner)as Pz.
pose proof(YdFY en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed.
destruct(YddG input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Active RealPrice)U Saved Time Floor(YiX s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Aen High Fit Call)as(Iz&Pr).
lazymatch type of Body with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Dl:FLOOKUP(locals mid)(strlit "dl")=Some val)by(unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold after_price in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
destruct(eval mid(RField 1(Var Local(strlit "dl"))))as[Ybpa|]eqn:Addr in Body;[|discriminate Body].
destruct(bool_decide _)eqn:Sh in Body;[apply bool_decide_spec in Sh|discriminate Body].
lazymatch type of Body with context[evaluate(_,?st)]=>set(g:=st)in*end.
destruct(evaluate(Seq YW0 rest,g))as[r out]eqn:Tail in Body;injection Body as E1 E2;subst r last.
assert(G:reached anchor origin(Seq YW0 rest)g)by(eapply reached_child;[exact BodyAt|apply dec_run;assumption]).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;destruct(evaluate(YW0,g))as[[res|]u]eqn:Gate in Tail.
{ injection Tail as -> <-;left.
pose proof(YfeF g u err(path_mapped _ _ _ _ M G)Gate)as Mg.
destruct(evaluate_invariants _ _ _ _ Gate)as(Dg&_&Bg&_).
assert(Eout:Yj t=Yj u)by exact Exit.
assert(Data:Yx t=Yx z)by(exact(eq_trans(f_equal(@Yx _)Eout)Mg)).
split.
- exact(Yfdg z t ev rec root bs pl rows n bo arr tx log builder msg fence first Data(eq_trans(f_equal(@memaddrs _ _)Eout)Dg) (eq_trans(f_equal(@be _ _)Eout)Bg) (conj Pz(conj Iz Hz))).
- intros Buf;apply(Yem z t ev Data).
apply(Ydd9 en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py&By&_);destruct(proj1 Py)as(h&fp&sp& (Hp&_) &_&Hi&_);split;[exact(By Buf)|exists h;exact(conj Hp Hi)]. }
right.
assert(Project:forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros key fee R;cbn[eval]in Addr;rewrite Dl,R in Addr;injection Addr as<-;apply YaS. }
destruct(YddM g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YiX z g _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl) (YddB z g _ _ _ Pr eq_refl eq_refl eq_refl) (YZb z g ev val eq_refl Placed)Dl Project Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
assert(Kg:Ya g(strlit "code_address")key).
{ cbn[eval]in Addr;rewrite Dl,Form in Addr;injection Addr as<-;apply YaS. }
exists u,out,key;split;[eapply reached_child;[exact G|apply seq_right_run;exact Gate]|split].
- exact(YdFb g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YZb z g ev val eq_refl Placed)Dl Project Gate).
- split.
+intros Buf;apply(Ydcp g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YZb z g ev val eq_refl Placed)Dl Project Gate).
apply(Ydd9 en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py&By&_);destruct(proj1 Py)as(h&fp&sp& (Hp&_) &_&Hi&_);split;[exact(By Buf)|exists h;exact(conj Hp Hi)].
+split;[exact Iu|split;[|split;[unfold Ya;now rewrite Loc|exact(conj Ku(conj Tail Exit))]]].
exact(Yfdc g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz)Hz(YZb z g ev val eq_refl Placed)Dl Project Gate).
Qed.
End QbI1.
Module QbI2.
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
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qdc.
Import QU ProtectedGlobal.
Import QG QQ QY QgW QaX Qad Qac Qah QaT Qan QhI QbY Qab Qat QfS Qa9 Qba Qap Qa2 Qpy Qa7 QMs Qqq QKr QCO Q1c QbD Qf8 QDV QakA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q8J Qajt Qh0 QbHT QacC QbI0 QbHZ Qf2 QbI1.
Theorem YfeH {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t err lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->YdUY scope dispatch anchor origin ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in let Ready:=fun u=>Yd5 u bs pl rows n bo arr tx log builder msg fence first in ordered_message_handles s bs msg ->reached anchor origin(price_and_warm name(YddN rest))s ->P s ->Ready s ->Ya s name orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->evaluate(price_and_warm name(YddN rest),s)=(Some(Exception evm_tag err),t) -> (Yfdf t ev rec root bs pl rows n bo arr tx log builder msg fence first/\ (Yad s ev ->Yad t ev)) \/exists u last,reached anchor origin rest u/\P u/\(Yad s ev ->Yad u ev) /\Ready u/\ordered_message_handles u bs msg/\evaluate(rest,u)=(Some(Exception evm_tag err),last) /\Yj t=Yj last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles Site Live Ix Original High Fit Run.
destruct(YfeG input ctxt s0 k sys dispatch anchor origin s t err lower name(YddN rest)orig ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles Site Live Ix Original High Fit Run)as[Early|(u&last&key&Bind&Pu&Bu&Iu&Hu&Key&Mode&Body&Exit)];[left;exact Early|right].
unfold YddN in Bind,Body.
destruct(Yd6j _ _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M Bind)) (YfeE _(or_intror eq_refl))Bind Body)as(vs&b&ls&rt&val&z&fin&Args&L&At&Call&RestAt&Tail&E).
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M Bind)as Mu.
assert(Real:reached scope dispatch b(set_locals ls(dec_clock u))).
{ apply(Origins _ _(strlit "ext_code_of")[Var Local(strlit "code_address")]b ls rt Bind(conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(YfeD _ _ _ _ _ _ _ _ Body)]]. }
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YfdY input ctxt s0 k sys dispatch en z key val ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Real U Saved Time Floor(YiX u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)Order eq_refl(YC6 u en _ _ _ Mode eq_refl eq_refl eq_refl)Fr Root ltac:(destruct Geo as[->|G];lia) (Ype u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pu)Hu Call)as(Pz&Hz&Bz).
pose proof(YdcF input ctxt s0 k sys en z lower key val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Active Real)U Saved Time Floor(YiX u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)Order eq_refl(YC6 u en _ _ _ Mode eq_refl eq_refl eq_refl)Call)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in*end.
exists v,fin;split;[exact RestAt|split;[exact(Ype z v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pz)|split;[intros Buf;exact(Bz(Bu Buf))|split;[exact(YiX z v _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl)|split;[exact Hz|split;[exact Tail|rewrite Exit,E;reflexivity]]]]]].
Qed.
End QbI2.
Module QbI3.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import Qab Qaq QKr Q1c Qf2.
Section exceptional.
Context {F:Type}(root:prog 64)(start:state 64 F)(P Q:state 64 F->Prop).
Variable transfer:forall x y,Yj y=Yj x ->P x ->P y.
Variable exit_frame:forall x y,Yj y=Yj x ->Q x ->Q y.
Variables(leaf:prog 64->bool)(allow:funname->bool).
Hypothesis normal:forall p,fallthrough_check leaf allow p=true ->forall x t,reached root start p x ->P x ->evaluate(p,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->YdEL root start P site f args.
Hypothesis leaves:forall q,leaf q=true ->forall x t err,reached root start q x ->P x ->evaluate(q,x)=(Some(Exception evm_tag err),t) ->Q t.
Hypothesis throws:forall site f args,allow f=true ->YJ site f args ->forall x b ls rt err t,reached root start site x ->P x ->QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->Q t.
Theorem YfeI p:fallthrough_check leaf allow p=true ->forall x t err,reached root start p x ->P x ->evaluate(p,x)=(Some(Exception evm_tag err),t) ->Q t.
Proof.
induction p;cbn[fallthrough_check];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ x t err R Px E;exact(leaves q H x t err R Px E)|]end;try discriminate.
- intros Check x t err R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(exit_frame z);[reflexivity|];eapply(IHp Check en z err);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|exact B].
- intros Check x t err R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E.
{ injection E as -> <-;exact(IHp1 A x z err(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Px L). }
apply(IHp2 B z t err);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(normal p1 A x z);[eapply reached_child;[exact R|constructor]|exact Px|exact L]|exact E].
- intros Check x t err R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[cond]| |]|]eqn:V in E;try discriminate.
pose proof(branch_run e p1 p2 x cond V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A x t err(reached_child _ _ _ _ _ _ R Path)Px E)|exact(IHp2 B x t err(reached_child _ _ _ _ _ _ R Path)Px E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check x t err R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Check(conj eq_refl eq_refl)x b ls rt err z R Px)end;[exists vs;auto|exact B].
- intros Check x t err R Px E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
2:{ injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Allow(conj eq_refl eq_refl)x b ls rt err z R Px)end;[exists vs;auto|exact B]. }
destruct(_&&_)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:QJ.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(exit_frame u);[reflexivity|];apply(IHp Check en u err At);[apply(transfer z en eq_refl)|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow(conj eq_refl eq_refl)x b ls rt _ z R Px)end;[exists vs;auto|exact B].
Qed.
End exceptional.
End QbI3.
Module QbI4.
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
Import SourceSemantics Parameters.
Import Qai Qaa QN QT QJ QaM Qdc.
Import QU ProtectedGlobal.
Import QG QQ Qaj QY QgW QaX Qad Qac Qah QaT Qan QhI QbY Qab Qat QfS Qa9 Qba Qap Qa2 Qpy Qa7 QMs QjM QlI QKr QCO Q1c QbD QdU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q8J.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QjM QaM QKr QlI.
Import Qa7 QCO Q1c QdU QbD Qh0 QakS QakB QbHa QbHh QbHZ QbHx QbHy Qf2 QbHz QbI2 QbI3.
Theorem YfeJ {scope:prog 64} input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->reached scope dispatch(YpE op)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx -> (op=244 \/op=250) ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let name:=YhS op in let P:=fun u=>Yfdf u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Yad s ev ->Ya s name(ev+n2w 240)%w ->evaluate(Yo5 op,s)=(Some(Exception evm_tag err),t) ->P t/\Yad t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:YdUY scope dispatch(Yo5 op)s).
{ intros q x f args b ls rt At Here Enter;eapply reached_trans;[exact Parent|exact(Y63 YgI(YpE op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u/\Yad u ev).
assert(Same:forall x y:state 64 _,Yj y=Yj x ->J x ->J y).
{ intros x y E(Px&B);split;[apply(Yfdg x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]|exact(Yem x y ev(f_equal(@Yx _)E)B)]. }
pose proof(Yfdj op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(Yfds op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_&Keeps&_);destruct(remaining_setup_checks op Op)as(Checked&Tail).
assert(Data:forall(x y:state 64 _)p r,J x ->evaluate(p,x)=(r,y) ->Yx y=Yx x ->J y).
{ intros a b p r(Pa&Ba)E Eq;destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
split;[exact(Yfdg a b ev rec root bs pl rows n bo arr tx log builder msg fence first Eq Dom Byte Pa)|exact(Yem a b ev Eq Ba)]. }
refine(YfeC input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo Ps Buf Key _ Run).
intros x y ex R(Px&B)Word E;destruct(proj2 Px)as(Ix&Handles).
pose proof(YddP op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite Yq;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(YfeH input ctxt s0 k sys dispatch(Yo5 op)s x y ex lower(YhS op)(YddO op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R(proj1 Px)Ix Word ltac:(change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia)ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia)E)as[(Done&Frame)|(u&last&At&Pu&Bu&Iu&Hu&Rest&Eq)];[exact(conj Done(Frame B))|].
apply(Same last y Eq).
refine(YfeI(Yo5 op)s J J Same Same buffer_setup_leaf remaining_setup_call(YdEM(Yo5 op)s J Same buffer_setup_leaf remaining_setup_call(fun q C=>Leaf q M Fr Root Geo C)Call)Call _ _ _ Tail u last ex At(conj(conj Pu(conj Iu Hu))(Bu B))Rest).
- intros q Allow a b rv Reach Ja Eval.
exact(Data a b _ _ Ja Eval(YfeB a b q rv(path_mapped _ _ _ _ M Reach)Allow Eval)).
- intros site f args Allow Here a body ls rt rv b Reach Ja Enter Eval.
exact(Data(set_locals ls(dec_clock a))b _ _(Same a(set_locals ls(dec_clock a))eq_refl Ja)Eval(YfeA a b f args body ls rt rv(path_mapped _ _ _ _ M Reach)Allow Enter Eval)).
Qed.
End QbI4.
Module Qqi.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QG QQ QJ QaF Qcc Qar QiZ QT.
Open Scope N_scope.
Import Qai QbEj.
Theorem Yvk {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->lower<=clock s ->YZ s.
Proof.
intros M B U Pairs Site Bound.
refine(Yld YfU0 start s Yz lower dispatch_external dispatch_after_init eq_refl eq_refl _ _ _ M B U Pairs eq_refl Site Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qqi.
Module QbI5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QJ Qab FrameIterationWork QaF Qa3 QaP QaH Qbp Qb7 Qnn QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QarE QaI QkN Qai Qcy Qct.
Lemma YfeK {F}(start s:state 64 F)lower ev rec:code start=Yi ->YPs start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->lower<=clock s ->Ya9 s ev rec ->exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec.
Proof.
intros C Banks U P At Cut(_&Cur&_).
destruct(YeX _ _ _ _ start s dispatch_iteration_route C At)as(iter&I&R).
destruct(Yrc start iter C I)as(head&pre&H&Path&On&Iter);subst iter.
assert(Route:forall ds p(x:state 64 F)q y,follows_route ds p x q y ->clock y<=clock x).
{ induction ds as[|d rest IH];intros p x q y Run;[destruct Run as[_ ->];lia|].
destruct Run as(b&u&_&Edge&Tail);pose proof(YBG _ _ _ _ Edge);pose proof(IH _ _ _ _ Tail);lia. }
assert(Tick:lower+1<=clock pre).
{ pose proof(Route _ _ _ _ _ R)as Time;change(clock s<=clock pre-1)in Time.
destruct(Yfo pre On)as(w&_&_&Nz);lia. }
destruct(YcDl QG.entry_call start lower(lower+1)ltac:(lia)U P)as(U1&P1).
destruct(Banks lower U1 P1 head pre H Path On Tick)as(child&ptr&tail&root&stack& ((_&Prev&_) & (base&cap&top&_&_&Top&Bound&_) &_) &_).
pose proof(f_equal(@globals 64 F) (dispatch_route_frame _ _ R):globals s=globals pre)as G.
rewrite G,Prev in Cur;injection Cur as<-.
exists top;rewrite G;exact(conj Top Bound).
Qed.
End QbI5.
Module QbI6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QJ Qab FrameIterationWork QaF Qa3 QaP QaH Qbp Qb7 Qnn QaX QbG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QY Qaf QT QarE QqR Qahj Q1X.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YfeL {F}(start sys x:state 64 F):code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys Yce x ->exists head,reached system_body sys driver head/\driver_prefix head x.
Proof.
intros C Base At;assert(All:forall p s,reached system_body sys p s -> (p=driver_sequence ->exists head,reached system_body sys driver head/\s=Ydf head) /\ (p=Yce ->exists head,reached system_body sys driver head/\driver_prefix head s)).
{ intros p s Path;induction Path as[|p s q t Here IH Edge];[split;discriminate|split;intros ->].
- pose proof(YdD5 YdD7 start s t p driver_sequence(proj2 internal_driver_sites)C(reached_trans _ _ _ _ _ _ Base Here)Edge eq_refl)as P;rewrite sequence_parents in P;destruct P as[<-|[]].
exists s;split;[exact Here|];inversion Edge;subst;match goal with H:eval _ _=Some ?v|- _=>change(Some(ValWord(n2w 1))=Some v)in H;injection H as<-;reflexivity end.
- pose proof(YdD5 YdD6 start s t p Yce(proj1 internal_driver_sites)C(reached_trans _ _ _ _ _ _ Base Here)Edge eq_refl)as P;rewrite loop_parents in P;destruct P as[<-|[<-|[]]].
+destruct(seq_child_cases _ _ _ _ _ Edge)as[(_& ->)|(Bad&_)];[|discriminate Bad].
destruct(proj1 IH eq_refl)as(head&H& ->);exists head;split;[exact H|constructor].
+destruct(proj2 IH eq_refl)as(head&H&Seen);exists head;split;[exact H|exact(YdD8 head s t Seen Edge)]. }
exact(proj2(All _ _ At)eq_refl).
Qed.
Theorem YfeM {F}(start sys x:state 64 F):code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys YR x ->exists head pre,reached system_body sys driver head/\driver_prefix head pre/\Yam Yap pre=true/\x=dec_clock pre.
Proof.
intros C Base At;inversion At as[|p s q u Here Edge];subst.
pose proof(YdD5 YdDK start s x p YR(proj2 iteration_parent)C(reached_trans _ _ _ _ _ _ Base Here)Edge eq_refl)as P;rewrite(proj1 iteration_parent)in P;destruct P as[<-|[]].
destruct(YfeL start sys s C Base Here)as(head&Begin&Prefix);inversion Edge;subst.
exists head,s;split;[exact Begin|split;[exact Prefix|split;[|reflexivity]]].
unfold Yam;match goal with G:eval s Yap=Some(ValWord ?w),NZ:?w<>_,Cl:clock s<>_|- _=>rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|destruct(clock s=?0)eqn:Time;[apply N.eqb_eq in Time;contradiction|reflexivity]]end.
Qed.
Theorem YfeN {F}(start sys head a:state 64 F):code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys driver head ->reached driver head Yz a ->exists pre,driver_prefix head pre/\Yam Yap pre=true/\Yj a=Yj(dec_clock pre).
Proof.
intros C Base Hd At.
destruct(YdXx _ _ _ _ system_body start sys a dispatch_iteration_route ltac:(vm_compute;reflexivity)C Base(reached_trans _ _ _ _ _ _ Hd At))as(iter&I&R).
destruct(YfeM start sys iter C Base I)as(h&pre&Visit&Past&On&Eq).
assert(h=head)by(exact(YYb sys h head(YN _ _ C _ _ Base)Visit Hd)).
subst h iter;exists pre;exact(conj Past(conj On(dispatch_route_frame _ _ R))).
Qed.
End QbI6.
Module QbI7.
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
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qdc.
Import QU ProtectedGlobal.
Import QG QQ QY QgW QaX Qac Qah QaT Qan QhI QbY Qab Qat QfS Qa9 Qc7 Qkt Qba QO5 QBM Qap Qbr Qa2 Qpy Qa7 Qbb Qbk QMs QjM Qft Qqq QKr QCO Q1c QbD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbk ProtectedGlobal Qat Qa9.
Import Qab QMs QjM QaM Qqq QKr.
Import Qa7 Q1c QbD.
Import QeU.
Import QaH FrameIterationWork.
Import QaP Qa3 Qbp QrX QY QbF QbHp QK4 QCO Qft QbHr QbHi QyM QbHw QbI4.
Lemma YfeO input ctxt s0 k sys head(op:word 8)lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx -> (w2n op=244 \/w2n op=250) ->Ykn ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached driver head(YpE(w2n op))en ->Ya en(YhS(w2n op))(ev+n2w 240)%w ->Ygs en ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yad en ev ->Yff en bs pl rows n bo arr tx log builder msg fence first ->evaluate(YpE(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->YeN last ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Key Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd Site)))as Me.
destruct(Yfe3(w2n op)en last exn Call Me Body)as[Early|(pre&g&mid&Prefix&Data&Reach&Quiet&Throw&End)].
- destruct(YfeJ input ctxt s0 k sys head(w2n op)en last exn lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Early)as(((_&_&S&_) &I) &_);exact(conj S I).
- destruct(Yfdt input ctxt s0 k sys head(w2n op)en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Prefix)as((Pre&Ipre) &Bpre).
assert(Dom:memaddrs g=memaddrs pre)by(rewrite(YbH _ _ _ _ Reach),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity).
assert(Byte:be g=be pre)by(rewrite(reached_byte_order _ _ _ _ Reach),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity).
pose proof(Ype pre g ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data)Dom Byte Pre)as(_&_&Stack&_).
pose proof(lookup_handles_data pre g bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data)Dom Byte)as Ig.
exact(YkO mid last ev rec bs pl rows n bo arr tx log builder msg fence first End(Yfe8 g mid ev rec exn bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ Me Reach) (proj1 Geo)(conj Stack Ig)Throw)).
Qed.
Theorem YfeP input ctxt s0 k sys head(op:word 8)lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx -> (w2n op=244 \/w2n op=250) ->Ykn ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached driver head(Yh(Yax(w2n op)))en ->Ygs en ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yad en ev ->Yff en bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh(Yax(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->YeN last ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars&Ar&Stack&Links&ac&sk&G).
destruct(Yfe1(w2n op)en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk ltac:(tauto)Me Ars Ar Geo Fr Place Stack(conj Buf Ix)Links G Body)as[(S&I)|(u&z&Reach&Eval&End&Key& (Bu&Iu) &Au&Cu&Su&Lu&Gu)].
- exact(conj S I).
- apply(YkO z last ev rec bs pl rows n bo arr tx log builder msg fence first End).
exact(YfeO input ctxt s0 k sys head op lower ev rec tail root u z exn bs pl rows n bo arr tx log builder msg fence first D Sys Hd U P Cut Floor Order Call Geo Fr Place(reached_trans _ _ _ _ _ _ Site Reach)Key(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu))))))Bu Iu Eval).
Qed.
End QbI7.
Module QbI8.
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
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qdc.
Import ProtectedGlobal.
Import QG QQ Qaj QY QgW QaX Qac Qah QaT Qaw Qan QhI QbY Qab Qat QfS Qa9 Qba Qap Qao Qay Qbr Qa2 Qpy Qa7 QMs Qqq QKr QCO Q1c QdU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QaM Qqq QKr.
Import Qa7 Q1c.
Import QeU.
Import QaH Qay Qao QTa Qgz QaF FrameIterationWork QdU.
Import QaP Qa3 Qbp QbHk QbFR QbHl QrX QY QbF QK4 QCO Qqi Qaw QkN QbI5 QbAR QbI7 QaG.
Theorem YfeQ input ctxt s0 k sys head a b(op:word 8)lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YPs start ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->(w2n op=244 \/w2n op=250) ->Yff a bs pl rows n bo arr tx log builder msg fence first ->Yf6o bs pl rows n bo arr tx log builder msg fence first a ->YdfB b bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Banks main Sys Hd U P Cut Floor Order At Fetch Step Bound Call Ix((ev&rec&acc&store&Fr&Lo&Gap&Stack&Memory) &v&r&_&_& (V&_) &Buf).
pose proof(proj1 Stack)as Ev;unfold YF in V,Ev;rewrite Ev in V;injection V as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(N.le_trans _ _ _ Bound(evaluate_clock _ _ _ _ Step))as Time.
pose proof(Yvk start a lower M(Qaw.Yaa _ _ _ D)U P Site Time)as Arena.
destruct(YfeK start a lower ev rec(proj1 M)Banks U P Site Time Stack)as(top&Top&Below).
assert(Ready:Ygs a ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct Arena as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
rewrite Sp in Top;injection Top as<-;exists fp,sp;auto.
- split;[exact Stack|split;[exact(proj2(proj2 Memory))|exists acc,store;exact Memory]]. }
assert(Sep:Ykn ev rec[])by(split;[exact Fr|split;[exact Gap|intros f I;inversion I]]).
destruct(Yfdv input ctxt s0 k sys head(w2n op)a b lower ev rec[]ev bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr(or_introl eq_refl)Fetch Ix Ready Buf Step)as[Done|[exn[z Fail]]];[exact Done|].
pose proof(Yjn Yz a a b(n2w(w2n op)) (proj1 Ma) (reached_root _ _)Fetch Step)as Ds.
destruct(YfXy Yz a(Ya2 a(n2w(w2n op)))z(w2n op)exn Call(proj1 Ma)eq_refl Ds Fail)as(en&last&Hen&Entry&Body&End).
pose proof(f_equal(@Yx _)Entry:Yx en=Yx a)as Data.
pose proof(YfeP input ctxt s0 k sys head op lower ev rec[]ev en last exn bs pl rows n bo arr tx log builder msg fence first D Sys Hd U P Cut Floor Order Call Sep Fr(or_introl eq_refl) (reached_trans _ _ _ _ _ _ At Hen) (Ype a en ev rec ev bs pl rows n bo arr tx log builder msg fence first Data(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Ready) (Yem a en ev Data Buf) (YNW a en bs pl rows n bo arr tx log builder msg fence first Entry Ix)Body)as Thrown.
destruct(Yaz YA Yz a)as(j&W).
destruct(YhL a b(n2w(w2n op))j(proj1 Ma)Fetch Step W)as(z' &cost&Price& [(val&Run' &_)|(err&h&Run' &Catch&_)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as<- <-.
refine(Yfdw a z b exn bs pl rows n bo arr tx log builder msg fence first(YI _(Ya2 a(n2w(w2n op)))_ _ Fail Ma)_ Catch).
destruct(YkO last z ev rec bs pl rows n bo arr tx log builder msg fence first End Thrown)as(Sz&Iz).
split;[exact Iz|exists ev,rec;auto].
Qed.
End QbI8.
Module QbI9.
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
Open Scope N_scope.
Import Parameters.
Import QJ QT QN QQ Qab QaF FrameIterationWork.
Local Opaque evaluate Yi.
Import QFX QgH.
  Import QgA QdE QadT.
Lemma YfeR {F}(s z t:state 64 F)exn bs pl rows n bo arr tx log builder msg fence first:mapped z ->Ym3 bs pl rows n bo arr tx log builder msg fence first z ->evaluate(Yxl,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->Ym3 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros M(ev&rec&a&b&Fr&Low&Gap&L)Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in*.
destruct(Yiv caught t exn(proj1 M)eq_refl Catch)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YgQ z entry ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl L)as((Ev&Cur&Empty&Placed) &G).
pose proof(YYP entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(YdC4 entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first a b M G Empty Ev Fr Cur Low Gap Arg Body)as Mem.
apply(Yoz bs pl rows n bo arr tx log builder msg fence first u t End).
exists ev,rec,a,b;exact(conj Fr(conj Low(conj Gap(conj St Mem)))).
Qed.
End QbI9.
Module QbIA.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM Qay QbM QQ QSF.
Open Scope N_scope.
Import finite_map.
Import QN QlI QJ Qa5.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QAQ Qji Qax Qab QU QGj QEt Qq8 QcA QjM Qaj Qac Qap.
Import Qs6 QIo.
Theorem YfeS {F} op(p:prog 64)(s t:state 64 F)ret: (op=244 \/op=250) ->fst(Yls p)=fst(Yls(YpE op)) ->prefix_target YgI[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls p))after_started) ->mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists pre en mid flag,evaluate(Ydu p,s)=(None,pre) /\Yx pre=Yx en/\ reached p s(Yh guestFn_generic_call)en/\evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\ Ymc en/\(flag=ValWord(n2w 1) ->Yj t=Yj mid) /\ (forall ev rec,YH ev ->YjK mid ev rec ->YjK t ev rec).
Proof.
intros Kind Actual Cut M Run.
destruct(Yhh _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs&b&ls&rt&flag&mid&fin&Args&Look&R&Body&Reach&Tail).
assert(Q:Ymc(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(YlT _ _ _ _ Site)).
rewrite Actual in Args;pose proof(YdEI op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlT _ _ _ _ Site),(proj1 M)in Fn;apply Yap8 in Fn;subst b.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
exists pre,(set_locals ls(dec_clock site)),mid,flag;split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[exact Q|]]]]].
assert(End:Yj t=Yj fin).
{ destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs' &b' &ls' &rt' &val&z&u&A&L&B&T&E).
rewrite Args in A;injection A as<-;rewrite Look in L;injection L as<- <- <-;rewrite Body in B;injection B as<- <-;rewrite Tail in T;injection T as<-;rewrite Exit,E;reflexivity. }
split.
2:{ intros ev rec Fr Im.
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in*.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
apply(YQq fin t ev rec End).
exact(Ytd after_started post fin ev rec 1 _ started_tail_checked Mp Fr(YQq mid post ev rec eq_refl Im)Tail Logic.I). }
intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
Qed.
End QbIA.
Module QbIB.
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
Import QT.
Open Scope N_scope.
Import QQ Qap Qa2 Qpy Qa7 QJ Qlk QaM QmC Qbr Qbb.
Import alignment.
Import Qac QY Qar Qah QG QJ.
Import SourceSemantics Parameters.
Import Qbk QdJ ProtectedGlobal Qat Qa9.
Import Qab QMs QjM Qft QGo Qq8 QlI QaM QCO Qqq QbD QeU QbG8 QyM QGj QbHi Qai Qan Qba QHG QbIA QbEI QIo QJA QdU.
Definition YfeT {F}(start:state 64 F)bs pl rows n bo arr tx log builder rootmsg fence first:=forall f caller s t ev rec tail a b,reached QG.entry_call start(Yh f)caller -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached(Yh f)caller Ybn s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->Ykn ev rec tail ->Yff s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydk s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Ymc s ->w2n YG<=w2n bs ->Yad s ev ->YIh t.
Theorem YfeU {scope:prog 64} input ctxt s0 k sys dispatch op s t ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->reached scope dispatch(Yh(Yax op))s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx -> (op=244 \/op=250) ->Ykn ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in Yff s bs pl rows n bo arr tx log builder msg fence first ->P s ->Yad s ev ->evaluate(Yh(Yax op),s)=(Some(panSem.Return ret),t) ->YfeT start bs pl rows n bo arr tx log builder msg fence first ->YIh t.
Proof.
intros D start main Sys Active Handler U Saved Time Floor Order Op Geo Fr SeparatedRanges ready Entries Live Buf Run Launch.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active Handler))as Site.
pose proof Live as(Ars&Ar&Stack&Links&a&b&G).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YfaF op s t ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b ltac:(tauto)Ms Ars Ar Geo Fr SeparatedRanges Stack(conj Buf Entries)Links G Run)as(u&last&Suffix&Body&End&Key&Bu&ArsU&ArU&StU&LinkU&GU).
assert(Cut:prefix_target YgI[] (YpE op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(YpE op)))after_started))by(destruct Op as[->| ->];reflexivity).
destruct(YfeS op _ u last ret Op eq_refl Cut(path_mapped _ _ _ _ Ms Suffix)Body)as(pre&en&mid&flag&Prefix&Data&Inner&Call&Args&Exit&SuffixTransfer).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Suffix Inner))as At.
assert(AtU:ready u)by(exact(conj ArsU(conj ArU(conj StU(conj LinkU(ex_intro _ a(ex_intro _ b GU))))))).
destruct Bu as(Bu&Iu).
destruct(Yfdt input ctxt s0 k sys dispatch op u pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active(reached_trans _ _ _ _ _ _ Handler Suffix)U Saved Time Floor Order Op(proj1 Geo)(proj1(proj2 Geo))Fr SeparatedRanges(conj AtU Iu)Bu Key Prefix)as((Pre&Ipre) &Bpre).
assert(En:ready en).
{ apply(Ype pre en ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data));[rewrite(YbH _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity|exact Pre]. }
assert(Ien:Yff en bs pl rows n bo arr tx log builder msg fence first).
{ apply(lookup_handles_data pre en bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data));[rewrite(YbH _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity]. }
destruct En as(ArsE&ArE&StE&LinkE&ac&sk&GE).
pose proof(Yem pre en ev(eq_sym Data)Bpre)as Ben.
destruct(classic(flag=ValWord(n2w 1)))as[One|Zero].
2:{ destruct(YfRR en mid ev rec flag(path_mapped _ _ _ _ M At)(proj1 Geo)(conj StE Ben)Call Zero)as(_&Lm).
exists ev,rec;split;[exact(proj1 Geo)|split;[exact(proj1(proj2 Geo))|]].
exact(YQq last t ev rec End(SuffixTransfer ev rec(proj1 Geo)Lm)). }
pose proof(eq_trans End(Exit One))as Eq;subst flag.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
apply(Ydcw mid t Eq).
exact(Launch _ s en mid ev rec tail ac sk Site Kind(reached_trans _ _ _ _ _ _ Suffix Inner) (proj1 StE)ArsE ArE Geo Ien(YdDb en bs pl rows n bo arr tx log builder msg fence first root ev ac sk GE(proj1 Geo)LinkE)Call Args Floor Ben).
Qed.
End QbIB.
Module QbIC.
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
Import SourceSemantics Parameters.
Import Qai QN QT QJ Qaf QaM Qdc.
Import ProtectedGlobal.
Import QG Qaj QY QgW QaX QaT Qan QhI QbY Qab Qat QfS Qa9 Qba Qap Qao Qay Qbr Qa2 Qpy Qa7 QMs Qqq QKr QCO Q1c QbD QdU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QaM Qqq QKr.
Import Qa7 QCO Q1c QbD.
Import QeU.
Import QaH Qay Qao Qbc QTa Qgz QaF FrameIterationWork QdU.
Import QbIB QJA.
Theorem YfeV input ctxt s0 k sys head op s t lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx -> (op=244 \/op=250) ->Ykn ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->eval s Yar=Some(ValWord(n2w op)) ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yad s ev ->evaluate(Yz,s)=(None,t) ->YfeT start bs pl rows n bo arr tx log builder msg fence first ->YIh t \/ (exists exn z,evaluate(dispatcher,Ya2 s(n2w op))=(Some(Exception(strlit "EvmErr")exn),z)).
Proof.
intros D start main Sys Drive Site U P Time Floor Order Op Sep Fr Geo Fetch Ix Live Buf Call Launch.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Cs _ _(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Drive Site)))).
pose proof(Yjn driver head s t(n2w op)C Site Fetch Call)as Ds.
destruct(Yaz YA Yz s)as(j&W).
destruct(YhL s t(n2w op)j C Fetch Call W)as(z&cost&Price& [(rv&Run& -> &_)|(exn&h&Fail&_)]).
2:{ right;exists exn,z;exact Fail. }
destruct(Yerp driver head(Ya2 s(n2w op))z op rv Op C eq_refl Ds Run)as(en&last&ret&Hen&Entry&Body&End).
pose proof(f_equal(@Yx _)Entry:Yx en=Yx s)as Data.
pose proof(YfeU input ctxt s0 k sys head op en last ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Drive Hen U P Time Floor Order Op Sep Fr Geo(YNW s en bs pl rows n bo arr tx log builder msg fence first Entry Ix) (Ype s en ev rec root bs pl rows n bo arr tx log builder msg fence first Data(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Live)(Yem s en ev Data Buf)Body Launch)as Good.
assert(Same:Yj(set_locals(locals s)z)=Yj last)by exact End.
left;exact(Ydcw last _ Same Good).
Qed.
End QbIC.
Module QbID.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import QsU QC7 QvD QbEH QbEF QbEK Qf2.
Local Example refund_quiet:evm_free YeU YqQ=true.
Proof. vm_compute;reflexivity. Qed.
Import Qs6.
Lemma YfeW {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->YjK s ev rec ->evaluate(YTn,s)=(Some(Exception evm_tag rv),t) ->YjK t ev rec.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(YH2(Ywf 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YH2(Ywf 72 "reservoir")_ u t rv(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YH2 YqQ _ v t rv(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))refund_quiet End)as(w&Cond&Push).
pose proof(YfRO s u ev rec(YfP(strlit "ev")64)(Op Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr I A)as Iu.
pose proof(YfRO u v ev rec(YfP(strlit "ev")72)(Op Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YfRP v w ev rec Mv Fr Iv Cond)as Iw.
exact(Ytd YLr w t ev rec 2 _ reject_push_effect(YI _ _ _ _ Cond Mv)Fr Iw Push eq_refl).
Qed.
End QbID.
Module QbIE.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ Qap Qa2 Qpy Qa7 QsU QJ Qlk Qos Qtj QaM QcA Qaj Qa5 Qt9.
Import alignment.
Import Qos QJ.
Import SourceSemantics Parameters.
Import QHb.
Import MessageFields.
Local Opaque evaluate Yi.
Import QbEL QSe Ql4 QBF Qf2 QbEM Qji Qs6 QIo.
Lemma YfeX {F}(s t:state 64 F)ev rec err:mapped s ->YH ev ->YjK s ev rec ->evaluate(snd YxW,s)=(Some(Exception evm_tag err),t) ->YjK t ev rec.
Proof.
intros M Fr I Run.
destruct(YDG _ _ _ QHb.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)as[Early|(v&last&Path&Here&Bind)].
{ exact(Yt5 s t ev rec(YgH _(@Yd3s F)_ child_prefix_is_read_only s t _(proj1 M)Early)I). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(w&Prefix&Data).
pose proof(YgH _(@Yd3s F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep.
pose proof(Yt5 s v ev rec(eq_trans(eq_sym Data)Keep)I)as Iv.
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,Ybn in Bind,Here;rewrite YapS in Bind,Here.
assert(Avoid:@YbOI F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YI3 x vs p ls rt Look)as(-> &_).
exact(YjH(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yd6k true _ _ _ _(strlit "cm")One(strlit "child_message")YapR launch_tail err Cv Avoid Here Bind)as(vs&b&ls&rt&val&mid&fin&Args&Look&R&Body&Launch&Tail&End).
rewrite Cv in Look;destruct(YI3(dec_clock v)vs b ls rt Look)as(-> &gas&bank&Typed).
destruct(YfRW(set_locals ls(dec_clock v))mid ev rec gas bank val Cv Fr(YQq v(set_locals ls(dec_clock v))ev rec eq_refl Iv)Typed Body)as([m ->] &Im).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in*end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(YlT _ _ _ _ Launch);exact(proj1 M)).
pose proof(YfRY site fin m err Cs Cm Tail)as Same.
apply(YQq fin t ev rec(eq_trans Exit End)).
exact(Yt5 site fin ev rec Same(YQq mid site ev rec eq_refl Im)).
Qed.
End QbIE.
Module QbIF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qbk Qac.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Q7k Qbk Qlk QbEH QbEK QbID QbIE Qf2 Qs6 QIo.
Theorem YfeY {F}(s t:state 64 F)ev rec err:mapped s ->YH ev ->YjK s ev rec ->evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->YjK t ev rec.
Proof.
intros M Fr I Run;pose proof(proj1 I)as(Ev&Cur& (empty&Empty) &Placed).
destruct(YfRV s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YjK u ev rec).
{ apply(YfRN s u ev rec Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbk.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in*;tauto. }
apply(YQq last t ev rec End).
destruct Cases as[->| ->].
- exact(YfeW u last ev rec err Mu Fr Iu Branch).
- exact(YfeX u last ev rec err Mu Fr Iu Branch).
Qed.
End QbIF.
Module QbIG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qoa QdE Qft QjM QaM QQ QQR QK4 QSo QCO QbG5 QbD QeU QbHn Qs6 QIo.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem YfeZ {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev -> (Yad s ev/\Yff s bs pl rows count bo arr tx log builder msg fence first) ->Ygl s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s -> (bound=true ->Ya s operand_name(ev+n2w 240)%w) ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ret),t) ->YjK t ev rec \/exists u last,reached root start tail u/\evaluate(tail,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yj t=Yj last/\ (Yad u ev/\Yff u bs pl rows count bo arr tx log builder msg fence first) /\Ygl u ev rec bs pl rows count bo arr tx log builder msg fence first a b/\Yp3 s u ev/\globals u=globals s/\(scanned_to operand_name fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac Y0L Scan s t:=right;injection Scan as<- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- Y0L Scan s t.
- destruct p;try solve[Y0L Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(Ytk f)as[cost|]eqn:Price;[|Y0L Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Yfdy _ _ _ _ _ _ _ _ _ _ _ Price(proj1 M)Site Run)as[Same|(mid&last&Bind&At&Body&End)].
{ left;exact(Yt5 s t ev rec Same(conj(proj1 Live)(proj1 Buf))). }
destruct(Y1I s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New&Hi&Gl).
assert(Mid:mapped mid)by(destruct Bind as(vs&body&ls&rt&val&z&_&_&Call& ->);exact(YI _ _ _ _ Call M)).
pose proof(YdEU operand_name s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
pose proof(YfaB s mid _ f _ ev cost Price M Fr(proj1(proj1 Live))Bind(proj1 Buf))as Bmid.
pose proof(Y3L s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr(proj1(proj1 Live))Bind(proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr(conj Bmid Hmid)New At NextTo Body)as[Early|(u&fin&Reach&Eval&Data&Bu&Group&High&Gend&To)].
{ left;exact(YQq last t ev rec End Early). }
right.
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.
End BufferedTracking.
Theorem Yfea {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b: (op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YH ev ->(Yad s ev/\Yff s bs pl rows n bo arr tx log builder msg fence first) ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Yh(Yax op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->YjK t ev rec \/exists u last,reached(Yh(Yax op))s(YpE op)u/\ evaluate(YpE op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yj t=Yj last/\ (Yad u ev/\Yff u bs pl rows n bo arr tx log builder msg fence first) /\Ygl u ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yp3 s u ev/\globals u=globals s/\Ya u(YhS op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold YpE,YcNI.
destruct(scan_message_operands 8(Yh(Yax op)))as[q price]eqn:Cut;cbn.
destruct(YfeZ(YhS op)8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live(reached_root _ s)ltac:(discriminate)Run)as[Early|(u&last&R&E&Frame&Bu&G&Hi&Gl&Key)];[left;exact Early|right].
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End QbIG.
Module QbIH.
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
Import QT.
Open Scope N_scope.
Import QU QQ Qap Qa2 Qpy Qa7 QJ QaM QmC Qbr.
Import alignment.
Import Qar QJ.
Import SourceSemantics Parameters.
Import Qct QHG QdJ Qb2 ProtectedGlobal Qat Qa9.
Import Qoa Qab QMs QjM Qft QCO QbG6 QbD QeU QbG7 QbIG Qs6.
Theorem Yfeb {F} op(s t:state 64 F)ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b: (op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YZ s ->child_arena s rec ->Ykn ev rec tail ->YH root -> (root=ev \/w2n ev+280<=w2n root) ->Ya9 s ev rec ->(Yad s ev/\Yff s bs pl rows n bo arr tx log builder msg fence first) ->Ybi s ev msg ->Ydk s bs pl rows n bo arr tx log builder msg fence first root a b ->evaluate(Yh(Yax op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->YjK t ev rec \/exists u last,reached(Yh(Yax op))s(YpE op)u/\ evaluate(YpE op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yj t=Yj last/\ Ya u(YhS op)(ev+n2w 240)%w/\(Yad u ev/\Yff u bs pl rows n bo arr tx log builder msg fence first) /\YZ u/\child_arena u rec/\Ya9 u ev rec/\Ybi u ev msg/\ Ydk u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(YdDb s bs pl rows n bo arr tx log builder msg fence first root ev a b G(proj1 Geo)Links)as Child.
destruct(Yfea op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M(proj1 Geo)Buf(conj Stack Child)Run)as[Done|(u&last&R&Body&Eq&Bu& (St&New) &High&Gl&Key)];[left;exact Done|right].
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h&f&top&Ptr&Ord);exists h,f,top;split;[unfold YaH in*;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in*;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(YdE1 s u ev root High Fr Above)as(KeepA&KeepB).
assert(Share:Ybi u root msg).
{ destruct G as(_& (floor&A&B&_) &_);destruct New as(_& (hp&Pa&Pb&_) & (At&Bt));unfold Ybi;split;congruence. }
exact(YdDb u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End QbIH.
Module QbII.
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
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qdc.
Import QU ProtectedGlobal.
Import QG QQ QY QgW QaX Qac Qah QaT Qan QhI QbY Qab Qat QfS Qa9 Qc7 Qkt Qba QO5 QBM Qap Qbr Qa2 Qpy Qa7 QMs QjM Qft Qqq QKr QCO Q1c QbD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QjM QaM Qqq QKr.
Import Qa7 Q1c QbD.
Import QeU.
Import QaH FrameIterationWork.
Import QaP Qa3 Qbp QY QbF QK4 QCO Qft QbHr QbHi QbI4 Qs6 QIo QbIF QbIH.
Lemma Yfec input ctxt s0 k sys head(op:word 8)lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx -> (w2n op=244 \/w2n op=250) ->Ykn ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached driver head(YpE(w2n op))en ->Ya en(YhS(w2n op))(ev+n2w 240)%w ->Ygs en ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yad en ev ->Yff en bs pl rows n bo arr tx log builder msg fence first ->evaluate(YpE(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->YjK last ev rec.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Key Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd Site)))as Me.
destruct(Yfe3(w2n op)en last exn Call Me Body)as[Early|(pre&g&mid&Prefix&Data&Reach&Quiet&Throw&End)].
- destruct(YfeJ input ctxt s0 k sys head(w2n op)en last exn lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Early)as(((_&_&S&_) &I) &Bt).
exact(conj S Bt).
- destruct(Yfdt input ctxt s0 k sys head(w2n op)en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Prefix)as((Pre&Ipre) &Bpre).
destruct Pre as(_&_&Stack&_).
apply(YQq mid last ev rec End).
exact(YfeY g mid ev rec exn(path_mapped _ _ _ _ Me Reach) (proj1 Geo) (Yt5 pre g ev rec(eq_sym Data) (conj Stack Bpre))Throw).
Qed.
Theorem Yfed input ctxt s0 k sys head(op:word 8)lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx -> (w2n op=244 \/w2n op=250) ->Ykn ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached driver head(Yh(Yax(w2n op)))en ->Ygs en ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yad en ev ->Yff en bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh(Yax(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->YjK last ev rec.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars&Ar&Stack&Links&ac&sk&G).
destruct(Yfeb(w2n op)en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk ltac:(tauto)Me Ars Ar Geo Fr Place Stack(conj Buf Ix)Links G Body)as[(S&I)|(u&z&Reach&Eval&End&Key& (Bu&Iu) &Au&Cu&Su&Lu&Gu)].
- exact(conj S I).
- apply(YQq z last ev rec End).
exact(Yfec input ctxt s0 k sys head op lower ev rec tail root u z exn bs pl rows n bo arr tx log builder msg fence first D Sys Hd U P Cut Floor Order Call Geo Fr Place(reached_trans _ _ _ _ _ _ Site Reach)Key(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu))))))Bu Iu Eval).
Qed.
End QbII.
Module QbIJ.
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
Open Scope N_scope.
Import Parameters.
Import QJ QT QN QQ Qab QaF FrameIterationWork.
Local Opaque evaluate Yi.
Import QFX QgH.
  Import QJA QIo.
Lemma Yfee {F}(s z t:state 64 F)exn:mapped z ->YIh z ->evaluate(Yxl,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->YIh t.
Proof.
intros M(ev&rec&Fr&Gap&L)Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in*.
destruct(Yiv caught t exn(proj1 M)eq_refl Catch)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YQq z entry ev rec eq_refl L)as((Ev&Cur&Empty&Placed) &G).
pose proof(YYP entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(Ydcs entry u ev rec err v M Empty Ev Cur Fr Gap Arg Body G)as Mem.
apply(Ydcw u t End).
exists ev,rec;exact(conj Fr(conj Gap(conj St Mem))).
Qed.
End QbIJ.
Module QbIK.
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
Import SourceSemantics Parameters.
Import Qai QN QT QJ QaM Qdc.
Import ProtectedGlobal.
Import QG QQ Qaj QY QgW QaX Qac Qah QaT Qaw Qan QhI QbY Qab Qat QfS Qa9 Qba Qap Qao Qay Qbr Qa2 Qpy Qa7 QMs Qqq QKr QCO Q1c QdU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QaM Qqq QKr.
Import Qa7 Q1c.
Import QeU.
Import QaH Qay Qao QTa Qgz QaF FrameIterationWork QdU.
Import QaP Qa3 Qbp QbFR QY QbF QK4 QCO Qqi Qaw QkN QbI5 QbAR QaG QbIB QbIC QbII QbIJ QIo QJA.
Theorem quiet_dispatch_buffer input ctxt s0 k sys head a b(op:word 8)lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YPs start ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->(w2n op=244 \/w2n op=250) ->Yff a bs pl rows n bo arr tx log builder msg fence first ->Yf6o bs pl rows n bo arr tx log builder msg fence first a ->YfeT start bs pl rows n bo arr tx log builder msg fence first ->YIh b.
Proof.
intros D start Banks main Sys Hd U P Cut Floor Order At Fetch Step Bound Call Ix((ev&rec&acc&store&Fr&Lo&Gap&Stack&Memory) &v&r&_&_& (V&_) &Buf)Launch.
pose proof(proj1 Stack)as Ev;unfold YF in V,Ev;rewrite Ev in V;injection V as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hd At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(N.le_trans _ _ _ Bound(evaluate_clock _ _ _ _ Step))as Time.
pose proof(Yvk start a lower M(Qaw.Yaa _ _ _ D)U P Site Time)as Arena.
destruct(YfeK start a lower ev rec(proj1 M)Banks U P Site Time Stack)as(top&Top&Below).
assert(Ready:Ygs a ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct Arena as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
rewrite Sp in Top;injection Top as<-;exists fp,sp;auto.
- split;[exact Stack|split;[exact(proj2(proj2 Memory))|exists acc,store;exact Memory]]. }
assert(Sep:Ykn ev rec[])by(split;[exact Fr|split;[exact Gap|intros f I;inversion I]]).
destruct(YfeV input ctxt s0 k sys head(w2n op)a b lower ev rec[]ev bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr(or_introl eq_refl)Fetch Ix Ready Buf Step Launch)as[Done|[exn[z Fail]]];[exact Done|].
pose proof(Yjn Yz a a b(n2w(w2n op)) (proj1 Ma) (reached_root _ _)Fetch Step)as Ds.
destruct(YfXy Yz a(Ya2 a(n2w(w2n op)))z(w2n op)exn Call(proj1 Ma)eq_refl Ds Fail)as(en&last&Hen&Entry&Body&End).
pose proof(f_equal(@Yx _)Entry:Yx en=Yx a)as Data.
pose proof(Yfed input ctxt s0 k sys head op lower ev rec[]ev en last exn bs pl rows n bo arr tx log builder msg fence first D Sys Hd U P Cut Floor Order Call Sep Fr(or_introl eq_refl) (reached_trans _ _ _ _ _ _ At Hen) (Ype a en ev rec ev bs pl rows n bo arr tx log builder msg fence first Data(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Ready) (Yem a en ev Data Buf) (YNW a en bs pl rows n bo arr tx log builder msg fence first Entry Ix)Body)as Thrown.
destruct(Yaz YA Yz a)as(j&W).
destruct(YhL a b(n2w(w2n op))j(proj1 Ma)Fetch Step W)as(z' &cost&Price& [(val&Run' &_)|(err&h&Run' &Catch&_)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as<- <-.
refine(Yfee a z b exn(YI _(Ya2 a(n2w(w2n op)))_ _ Fail Ma)_ Catch).
exists ev,rec;exact(conj Fr(conj Gap(YQq last z ev rec End Thrown))).
Qed.
End QbIK.
Module Qkc.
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
Import QT QN QU Qbc QaQ Qap Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal Qad.
Import QZ Qaa QaV Qac.
Import Qkh QEx Qkz QPT Qj5 QaP Qa3 QR7 Qa7 QwK.
Import Qbe Qb1.
Import FrameIterationWork.
Import QBh Qbu Qgp Qa2 Qvj Qbp Qai QG QY Qah QQ.
Import SourceSemantics.
Import Qab QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qad Qbe QU Qap QZ Qa7 Qaa QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QE1.
Import Qbu QaV.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh.
Import Qad Qmv Qe0 Qjy SiteTracker Qvj Qqb.
Import Ql5 QwK Qb1 Qgp Qab QT QN QU QQ QZ Qap Qa2 Qpy Qa7 QaM Qac QY Qah Qaa QG QJ.
Import SourceSemantics Parameters.
Import Qa9 Qwz QiK Qil QjF.
Import Q1E QfW Ql5 QXc.
Import QaQ Qa7.
Import QbF.
Import QE1 Q4b.
Import QmD QQi.
Import SiteTracker.
Import MessageFields QrX.
Import QaM Qe0 Q0m.
Import QbFQ QtB.
Import QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3.
Import Qkz.
Import Qa9G Qa2 QF7 Qa3C.
Import Qkq QmZ QkO Qbe Qadc Qdx QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qb1 Qbu QQ QG QN QT Qah QJ Qad.
Import QZ Qap Qaa Qac QY Qab QU ProtectedGlobal FrameIterationWork QaV Qbc Qat.
Import QBh.
Import ffi.
Import QAw QU Qbc QeG Qww Qa7.
Import ProtectedGlobal.
Import QfF Qg2 Qil QiK Qar5 QZ QG Qai QJ QT QN Qah Qap QaH QY Qab QiB Qaa QQ Qac QaV QbF Qdx QjF QBh Qb1.
Import Qj5 Qbp Qa3 QaP FrameIterationWork.
Import Qa2 Qf8.
Import alignment.
Import Qai Qaa QN QT QJ Qdc.
Import QU ProtectedGlobal.
Import QG QQ Qhy QaX Qad Qac Qah QaT QZ Qan QhI QbY Qat QfS Qa9 Qap Qa2 Qpy.
Import Qf8.
Import Qab QMs QaM QKr.
Import Qa7 Q1c.
Import QaH Qbc FrameIterationWork.
Import QaP Qa3 Qbp QrX QY QbF QK4 QCO QyM.
Import words alignment.
Import Ast HostMemory.
Import Qan Qah QY Qby.
Import QN QT QJ QG QQ QaT Qad Qab QU Qaa QZ QiP QhA QaX Qac QbX Qbe Qhl Qat.
Import Qa9 Qas.
Import Base.
Import panSem.
Import Qai.
Import QaM Qdc ProtectedGlobal.
Import QY Qhy QaX Qah QG QhI Qan QbY QfS.
Import QKr Qae2.
Import QU QQ Qac QJ Qab Qhl.
Import Qap.
Import Qf8 QN QT QnC Qaa QZ Qat Qa9 QaT Qad Qby.
Import extra.
Import QaQ Qaa QiF Qef Qnj Qai Qha QgV QY Qkb QiP QaT QZ Qan Qac.
Import Qby.
Import QN QT Qad QG QQ QJ QaM Qab QU QbF.
Import option.
Import ProtectedGlobal QaH.
Import Qad QN QU QQ QT QJ.
Import alist.
Import panProps.
Import QgM QaM Qwt QG.
Import Qan Qdc Qlc QV0 Qby Qad Qmv Qe0 Ql5 QY Qqb.
Import QBh QtB.
Import Qah QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT QU Qaa QZ Qap QQ Qa7 Qgp Qvj Qb1 Qbe Qa2 Qarr QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QG QZ Qgk QaH QY Qa3 QaP Qab.
Import Qac FrameIterationWork Qbc.
Import Qbp QaX Qcs Qef Qai.
Import Q1E Qah QbCq QbCu QbCt QfW QaV QbCW QbCl.
Import ProtectedGlobal.
Import QT QN QJ Qap Qaa QU QQ QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb QBh Qbu Qbe.
Import list.
Import QbDp QXc Qb1.
Import QBh QdH QoT.
Import Qf0.
Import Q4G.
Import ProtectedGlobal.
Import QP5 QnC.
Import Qbu QiN Qac Qa9 QE1.
Import QtL FrameIterationWork.
Import QaV Qby QiF Qbe QgI QaQ QU QkO QbX Qbc QtK QmZ Qap.
Import MessageFields Qaa.
Import QIY.
Import QZ Qab Qat QaT Qf8.
Import Qah QG QoG Qa7 Qan Qai QyM QT QaM QbM QQ QSF QN QJ.
Import Qjr QrX QVo QtB Qkq QbF Qbp Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
      Import QyM.
  Lemma Yft {F}(s:state 64 F)ev rec:YaE s ev rec ->exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n rec.
Proof.
intros((_&_&_&base&height&cap&fp&top&_&_&_&_&_&_&_&T&_&Low&Gap&_) & (b&c&top' &_&_&T' &Below&_) &_).
rewrite T in T';injection T' as<-.
exists top;split;[exact T|lia].
Qed.
  Theorem Yfef input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first cm target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_op_selfbalance)h ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->rj_inv h ev rec tail l bs tx msg fence first h ->YeN h ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en ->Yet en bs tx target) ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Root N Lim Ptr Target Live IS Sponge U P TK Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof Run as Run0.
rewrite balance_shape in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YrS,h))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;apply(YuY h mid h root stack ev rec tail l bs tx msg fence first YrS 2 _ eq_refl Ms N Live Fee);destruct o;exact Good||contradiction. }
pose proof(YuY h mid h root stack ev rec tail l bs tx msg fence first YrS 2 _ eq_refl Ms N Live Fee Logic.I)as Lmid.
pose proof(Ysa YrS h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first eq_refl Ms Fr IS Fee Logic.I)as ISm.
assert(Mm:=YI _ _ _ _ Fee Ms).
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
pose proof(proj1(proj1(proj1(proj1 Lmid))))as Em.
assert(PtrM:Yl mid ev 112=Word cm).
{ unfold Yl;rewrite(YfZh h mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yl mid cm 32=Word target).
{ unfold Yl;rewrite(YfZh h mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;change(w2n cm+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YF3]balance_tail)in*.
assert(At:reached(Yh guestFn_op_selfbalance)h q mid)by(rewrite balance_shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YF3])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(YfZi mid ev cm target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(panSem.code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YF3](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(YkO mid en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl ISm)as ISe.
pose proof(Ykm mid en h root stack ev rec tail l bs tx msg fence first N eq_refl Lmid)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Key:Yet en bs tx target).
{ destruct TK as[Lo|[(Hi&Fit)|Gen]].
- exact(Yddw en bs pl rows n bo arr tx log builder msg fence first target(proj1(proj2 ISe))Lo).
- left;exact(conj Hi Fit).
- exact(Gen en GetAt). }
destruct(Ygo en bs tx target(proj2(proj2(proj1(proj2 ISe))))Key)as(Kp&Kb).
assert(Ka:Ya en(strlit "addr")target)by(unfold Ya,en;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Ya7 _ _ _ _ _ _ _ _ GetAt Run0 Body)as Tz.
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root GetAt)U P Body ltac:(lia)N Ien(proj1(proj1(proj2 ISe)))Sponge target Kp Kb Ka Spen SpLo SpRec)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tl in Run;injection Run as<- <-.
refine(Ykm fin _ h root stack ev rec tail l bs tx msg fence first N _ _);[reflexivity|].
apply(YuY last fin h root stack ev rec tail l bs tx msg fence first balance_tail 3 o eq_refl(YI _ _ _ _ Body Mm)N(Ykm z last h root stack ev rec tail l bs tx msg fence first N eq_refl Lz)Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yip(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
    End Qkc.
Module QbIL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QU Qau Qaa QZ QiP QhA.
Import lemmas.
Import Qbj QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qau QbX Qbe QgY QaJ Qhl Qat QDU.
Import Qa9 Qy6 QcU QaD QsA Q1u Qas.
Import Base.
Import words alignment.
Import panSem.
Import QaD QaJ Qau Qat QaT Qae Qad.
Import SourceSemantics Parameters.
Import QQ QJ QaJ QN Qae Qad Qau.
Import SourceSemantics.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QQ Qhy QaX Qae Qad QaT QZ QU Qaa QhI QaB QbY Qab Qat QfS Qa9 QaD Qau QaJ Qby.
Import Ast HostMemory.
Import QaB QT QU QQ QgY Qab QJ QaJ QN Qae Qby Qad.
Import asm.
Import Qjf Qc9 Qa2 Qpy Qa7 QaZ Qbr Qco.
Import ProtectedGlobal.
Import QMs QaM QKr Qae2 Qy6.
Import QZ Qaa Qat Qae QcU Q1u QaB QT QU QQ QJ Qab QN QaT Qad Qa9 Qau Qhl.
Import Qbv QaD Qbj Qap QaJ QgY Qec QsA.
Import Parameters SourceSemantics.
Import QN QT QaR QaD QnC Qaa QZ QaJ Qat Qa9 QaT Qau Qae Qad QcU Q1u QgY Qby QYW.
Import extra.
Import QaQ Qaa QiF Qef Qnj Qha QgV Qkb QiP Qbj QaT QZ.
Import QYW Qby.
Import Qau QaJ QgY Qec QsA QN QT Qad Qae QaB QQ QJ QaM Qab QU QbF.
Import option.
Import ProtectedGlobal QaH.
Import Qad QN QU QQ QT QJ.
Import alist.
Import panProps.
Import QgM QaM Qwt.
Import ProtectedGlobal.
Import Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qae Qad Qbe QU Qap Qau QZ Qa7 Qaa QN QT QnC QaZ QQ Qab Q4b QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import QaD QaJ QV0.
Import Qg2 Qmv Qjy Qqb.
Import QEx Qj5 QaP QR7 QX4.
Import Qmi Qau Qbp.
Import Qwz QiK Qil QjF.
Import QoL.
Import QbCW QaR Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qgb Qae Qs7.
Import QaQ.
Import MessageFields.
Import QbF QfB.
Import QE1 Q4b Qad Qbu Qey QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ QaB.
Import QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import Qa9G QF7 Qa3C.
Import Qkq QBh QtB QFc.
Import QaZ QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx QVS Qkh Qfp QwK QN QT QU Qaa QZ Qap QQ Qbv Qa7 Qgp Qvj Qbe Qa2 Qarr QJ Qco Qbr Qjf Qc9.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QZ Qgk QaH Qa3 QaP Qab QaB.
Import FrameIterationWork.
Import Qbp QaX Qcs Qef.
Import Q1E QbCq QbCu QbCt QfW QbCW QbCl.
Import ProtectedGlobal.
Import QT QN QJ Qap Qaa QU QQ QbD0 Qqf QbD6 Qjy QaZ Qbr Qc9 Qco Qjf Qarr Qbv Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb QVS QBh QX4 Qs7 QfB Qmi Qgb Qey Qbu QaJ QaD Qbe Qau QaR.
Import list.
Import QbDp QXc Qey QaR Qbu Qgb QBh QX4 Qs7 QfB QaZ QdH QoT.
Import QmZ.
Import Qjf QkO Qf0.
Import QIY.
Import Q4G QT QN QU QZ QQ Qa7 Qap Qaa.
Import ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw QeG Qww.
Import QP5 QnC.
Import QiN.
Import QE1 QtL.
Import Qby QiF QgI.
Import QaQ QFc QYL Qhl Qbe Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh QaR Qbu QVS QX4 Qs7 Qmi Q9Y.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx QfB Qgb QjF QBh Qj5 Qey Qdc.
Import ProtectedGlobal.
Import Qhy QaX QhI QaB QbY QfS Qa9 QgY Qjf Qc9 Qa2 Qpy QaZ Qbv Qco QMs.
Import QKr.
Import Qbj Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QU QkO QbX QtK QmZ Qap.
Import MessageFields Qaa.
Import QIY.
Import QaD QZ Qab QaJ Qau Qat QaT Qae QcU Qec.
Import Qbr Qa7 QT QaM QbM QQ QSF QN QJ.
Import QtB Qkq QbF Qbp Qad QoL.
Open Scope N_scope.
Import QDU QsA QYW Qkc.
Local Opaque Yi guestAst evaluate.
  Theorem Yfeg {F}(en z o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first owner row r hp key value ret:nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->Yak en bs pl rows n bo arr tx log builder msg fence first ->mapped en ->List.In row(owner_rows owner) ->Yl en(owner_record owner bs tx msg)(record_offset row)=Word(Yo r) ->YaT en hp r ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YMH(Yo r)(array_order(table_arrays_at r))(Yde(table_arrays_at r))key hp(Yaw r) ->Ya en(strlit "t")(Yo r) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),z) ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros N(Lx& (owns&Rt&Res) &Ox)RM Men Member Field Row Hp Al Lim Sup T K V Run.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(YrV en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(Yf4I en z bs pl rows n bo arr tx log builder msg fence first O owner row r hp key value ret RO BsR TxR MsgR Member Field Row Hp Al Lim Sup Men T K V Run)as(stop&target&Hs&Span&_&_&_&ROz&KeepO).
pose proof(YOh en z hp r key value ret(proj1 Row)Hp Lim Men T K V Run)as HighL.
change(w2n Yy)with scratchStart in HighL.
destruct(YqA en z hp ret Men Hp Al Lim Run)as(Gl&_).
pose proof Lx as(Sx&Px&_).
destruct(Yft en ev rec Sx)as(sp&Sp&SpLo&SpRec).
assert(High:forall a,w2n sp<=w2n a ->memory z a=memory en a)by(intros a A;apply HighL;lia).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->YD b len a ->memory z a=memory en a)by(intros b len a Ob _ Cw;exact(KeepO b len a(or_introl Ob)Cw)).
pose proof Px as(Act&Tl&_).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->YH p/\w2n sp<=w2n r0/\YEa en p r0).
{ intros p r0[E|I].
- injection E as<- <-;exact(conj Fe(conj SpRec(YfC en ev rec Act))).
- destruct(Ymh _ _ _ _ _ N p r0 I)as(Hr&Fp);split;[exact Fp|split;[lia|exact(YfC en p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,Yl en p 136=panSem.Word tab ->w2n sp<=w2n tab/\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp&Sr& (tab' &keys&nodes&ord&cap&size&stride&P136&D1&Order&W1&Rb&L1)).
rewrite Tb in P136;injection P136 as<-;pose proof Order as(O1&O2&O3&O4&O5);lia. }
destruct(YUC en ev rec tail Px)as(hp0&Hp0).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;apply Gl;cbn[frame_keys Yx7 List.map List.In]in Ik|-*;tauto. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
split.
- apply(YfYl en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+intros low(h1&H1&L1);exists stop;split;[exact Hs|unfold Yn in Hp,H1;rewrite Hp in H1;injection H1 as<-;lia].
+intros a A;destruct(YAd en ev rec hp0 a(YfC en ev rec Act)Fe Hp0 A)as[Below|[Mid|[E|E]]].
*destruct(YLi en ev rec hp0 a(YfC en ev rec Act)Fe Hp0 A Below)as(b&len&Rs&Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
*apply High;lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
- split.
+exists O;split;[exact ROz|].
intros p r0 I b len Rsz.
destruct(Frames p r0 I)as(Fp&Sr&Pp).
pose proof Fp as(Lp&Rp&_);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab&keys&nodes&ord&cap&T136&_).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' &k1&n1&o1&c1&z1&t1&P136x&D1&Order&W1&Rb&L1);pose proof Order as(O1&O2&O3&O4&O5);lia. }
assert(P136:Yl en p 136=panSem.Word tab)by(unfold Yl in*;rewrite<-K136;exact T136).
destruct(Hdr p r0 I tab P136)as(Ht&Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(YDb en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r0 I b len Rse)as(Ob&Mb);exact(conj(or_introl Ob)Mb).
+intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off&Off& ->)|Hh] &_);[rewrite Yq by(pose proof Fe as(_&Ro&_);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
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
Import QT QN QU QQ QZ Qjf Qc9 Qap Qa2 Qpy Qa7 QaZ QJ QaM Qbr.
Import alignment.
Import Qbv Qco Qaa QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal Qa9 QcU.
Import Qab QMs QaM QKr QaD QaT Qat Qau Qbj QaB QCk QgY Qec Qhl.
  Import QkZ.
  Import Q1u QR6.
  Theorem Yfeh {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r hp addr ret:nested_frames root stack((ev,rec)::tail) ->YH ev ->rj_inv o ev rec tail l bs tx msg fence first s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yo r) ->Yl s msg 152=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yaw r=20 ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Yb0 s bs tx ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->rj_inv o ev rec tail l bs tx msg fence first t/\Yak t bs pl rows n bo arr tx log builder msg fence first/\Yb0 t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx Run.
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
assert(Ien:rj_inv o ev rec tail l bs tx msg fence first en)by exact(Ykm s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix).
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Sup:YMH tab(array_order(table_arrays_at r))(Yde(table_arrays_at r))addr hp(Yaw r))by(right;rewrite Bytes;exact(conj Hi Fit)).
pose proof(Yfeg en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv N Ien RMen Men(or_introl eq_refl)S152(Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup eq_refl eq_refl eq_refl SetCall)as Ifin.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
destruct(YdF2 en fin bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv RMen(or_introl eq_refl)S152(Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup Men eq_refl eq_refl eq_refl SetCall)as(stop&target&_&_&_&_&_&RMfin&_).
pose proof(YddJ en fin bs pl rows n bo arr tx log builder msg fence first(Yo r)addr(n2w 1)rv RMen(Yek s en _ _ eq_refl Idx)S152 Men eq_refl eq_refl eq_refl SetCall)as Ifn.
split;[exact(Ykm fin t o root stack ev rec tail l bs tx msg fence first N FrT Ifin)|split].
- exact(Ycu fin t _ _ _ _ _ _ _ _ _ _ _ _ FrT RMfin).
- exact(Yek fin t _ _ FrT Ifn).
Qed.
  Theorem Yfei {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r hp addr c ret:nested_frames root stack((ev,rec)::tail) ->YH ev ->rj_inv o ev rec tail l bs tx msg fence first s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yo r) ->Yl s msg 152=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yaw r=20 ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->Yb0 s bs tx ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->rj_inv o ev rec tail l bs tx msg fence first t/\Yak t bs pl rows n bo arr tx log builder msg fence first/\Yb0 t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr C Idx Run.
change(evaluate(Seq(If YJB YZN panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaG(If YJB YZN panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
enough(G:rj_inv o ev rec tail l bs tx msg fence first u/\Yak u bs pl rows n bo arr tx log builder msg fence first/\Yb0 u bs tx).
{ destruct G as(G1&G2&G3);split;[exact(Ykm u t o root stack ev rec tail l bs tx msg fence first N EndFrame G1)|split]; [exact(Ycu u t _ _ _ _ _ _ _ _ _ _ _ _ EndFrame G2)|exact(Yek u t _ _ EndFrame G3)]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YJB eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydh s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yfeh en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first r hp addr rv N Fr(Ykm s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix) (Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Ev S168 S152(Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl(Yek s en _ _ eq_refl Idx)WCall)as(I1&I2&I3).
split;[exact(Ykm fin u o root stack ev rec tail l bs tx msg fence first N Inner I1)|split]; [exact(Ycu fin u _ _ _ _ _ _ _ _ _ _ _ _ Inner I2)|exact(Yek fin u _ _ Inner I3)].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact(conj Ix(conj RM Idx)).
Qed.
End QbIL.
Module QiD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qad Qab QU Qaa QZ QiP QhA.
Import lemmas.
Import Qbj.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qak Qbf Qaj Qac QbX Qbe QgY QaJ Qhl Qat.
Import Qa9 QcU Qas.
Import Base.
Import words alignment.
Import panSem.
Import QaJ Qat QaT Qad.
Import SourceSemantics Parameters.
Import Qan Qah QQ Qai QJ QaJ QN QG Qad.
Import SourceSemantics.
Import Qai.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QaY QQ QY QaX Qad Qah QaT QG QZ QU Qaa Qac Qak Qaj QhI Qan QbY Qab Qat QfS Qa9 QaJ Qby.
Import Ast HostMemory.
Import QT QU Qan Qah QQ Qac QgY Qab Qaj QJ QY QaJ QN QG Qby Qad Qak.
Import asm.
Import QaY Qa2 Qpy Qa7 Qak QY Qco Qah QG.
Import ProtectedGlobal.
Import QdE Qaj QMs QaM QKr Qae2.
Import QZ Qaa Qat QcU QT QU QQ Qac QJ Qab QN QaT Qad Qa9 Qhl.
Import Qbj Qap QaJ QgY Qec Qf8.
Import Parameters SourceSemantics.
Import QN QT QnC Qaa QZ QaJ Qat Qa9 QaT Qad QcU QgY Qby.
Import extra.
Import Qaj QaQ Qaa QiF Qef Qnj Qai Qha QgV QY Qkb QiP Qbj QaT QZ Qan Qac QaYQ.
Import Qby.
Import QaJ QgY Qec QN QT Qad Qak QG QQ QJ QaM Qab QU QbF.
Import option.
Import ProtectedGlobal QaH Qaj.
Import Qad QN QU QQ QT QJ.
Import alist.
Import panProps.
Import QaY Qaj.
Import QgM QaM Qwt QG Qah.
Import ProtectedGlobal.
Import QY Qan Qak Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qad Qbe QU Qap QZ Qa7 Qaa QN QT QnC QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QaH.
Import Qfa.
Import Qby.
Import QaJ QV0.
Import Qg2 Qmv Qjy Qqb.
Import Q4p.
Import Qg0.
Import QrX.
Import QEx Qj5 QaP QR7.
Import Qbp Qai.
Import QdE QeU Qwz QiK Qil QjF.
Import QoL.
Import QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import QaQ.
Import QaY MessageFields.
Import QbF.
Import QE1 Q4b Qad Qbu QmD QQi.
Import QaM Qf2 Qe0 Q0m.
Import QbFQ.
Import QPP QG QQh Qow Quj QbX Qak QCu Qcs QtL QVW QY Qa3 Qab.
Import QaV Qkz.
Import Qbo Qa9G QF7 Qa3C Qaj.
Import Qkq QAB QBh QtB.
Import Qah Qbf Qon QPT Qfx Qgu.
Import ProtectedGlobal.
Import Qmx.
Import FrameIterationWork QeG.
Import QO8 Qdx Qkh Qfp QwK QN QT QU Qaa QZ Qap QQ Qa7 Qkr Qgp Qvj Qbe Qa2 Qarr QJ Qac Qco.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN Qot.
Import QG QZ Qgk QaH QY Qa3 QaP Qab Qak.
Import Qfx Qac FrameIterationWork Qaj Qfa.
Import Qbp QaX Qcs Qef Qai.
Import Q1E Qah QbCq QbCu QbCt QfW QaV QbCW QbCl.
Import Qbf ProtectedGlobal.
Import QT QN QJ Qap Qaa QU QdE QQ QbD0 Qqf QbD6 Qjy Qco Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb Qkr QBh Qbu QaJ Qbe.
Import list.
Import QbDp QXc Qbu QBh QaY QdH QoT.
Import QmZ.
Import QkO Qf0.
Import QIY.
Import Q4G QT QN QU QZ QQ Qa7 Qap Qaa.
Import ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw QeG Qww.
Import QP5 QnC.
Import QiN.
Import QE1 QtL.
Import Qby QiF QgI.
Import QaQ QYL Qbe Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu Qgu Qfx Qfa QkM.
Import QfF Qg2 Qil QiK Qar5.
Import QiB QaV Qdx Qbo QjF QBh Qj5 Qdc.
Import ProtectedGlobal.
Import Qak QaY Qaj QaX Qac QhI QbY QfS Qa9 Qa2 Qpy Qco QMs.
Import QKr Qbf.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QY QK4 QCO.
Import QU QkO QbX QtK QmZ Qap.
Import MessageFields Qaa.
Import QIY.
Import QZ Qab QaJ QcU.
Import Qah QG Qa7 Qan Qai QT QaM QbM QQ QSF QN QJ.
Import Qjr Qkq QbF Qbp Qad QbAR QoL QaT Qat QgY Qf8 Qec Qhl QR6 QbIL Qkc QtB QSo QeU QWN QdE QrX QQR Qon QkB Qbj Qc0 Qf2 Qmx QoG Qkr Qg0 QAB QyM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition Yka:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "c")].
Definition YxC:prog 64:=panLang.Call(Some(None,None))(strlit "warm_after_charge")[panLang.Var Local(strlit "addr");panLang.Var Local(strlit "c")].
Definition YBD:prog 64:=match site[nested;nested;nested;right_seq;right_seq](Yh guestFn_op_balance)with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example op_balance_shape:Yh guestFn_op_balance=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq Yka(panLang.Seq YxC(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]YBD))))).
Proof. reflexivity. Qed.
  Lemma Yir {F} root(start s t:state 64 F)key sh f es q r:reached root start(DecCall key sh f es q)s ->evaluate(DecCall key sh f es q,s)=(r,t) ->Yah r ->exists b ls rt r0 z,QJ.entry_call s f es b ls rt/\reached root start b(set_locals ls(dec_clock s)) /\ evaluate(b,set_locals ls(dec_clock s))=(r0,z) /\Yah r0/\ ((exists val,r0=Some(panSem.Return val) /\reached root start q(set_var key val(set_locals(locals s)z)) /\ exists last,evaluate(q,set_var key val(set_locals(locals s)z))=(r,last) /\Yj t=Yj last) \/ (exists tag ex,r0=Some(Exception tag ex) /\r=r0/\Yj t=Yj z)).
Proof.
intros Site E Fl;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s f es b ls rt)by(exists vs;auto).
assert(In:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact Site|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]).
destruct(evaluate(b,_))as[[res|]z]eqn:Call;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction].
apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
exists b,ls,rt,(Some(panSem.Return v)),z;split;[exact Entry|split;[exact In|split;[exact Call|split;[exact Logic.I|left]]]].
exists v;split;[reflexivity|split;[eapply reached_child;[exact Site|eapply continuation_run;eassumption]|]].
destruct(evaluate(q,_))as[r1 last]eqn:Tail;injection E as<- <-;exists last;split;reflexivity.
- injection E as<- <-.
exists b,ls,rt,(Some(Exception tag ex)),z;split;[exact Entry|split;[exact In|split;[exact Call|split;[exact Fl|right]]]].
exists tag,ex;split;[reflexivity|split;reflexivity].
Qed.
Lemma YlH {F} root(start s t:state 64 F)p q r:reached root start(Seq p q)s ->evaluate(Seq p q,s)=(r,t) -> (exists o,evaluate(p,s)=(Some o,t) /\r=Some o) \/(exists u,evaluate(p,s)=(None,u) /\reached root start q u/\evaluate(q,u)=(r,t)).
Proof.
intros Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u]eqn:P in E.
- left;injection E as<- <-;exists o;split;[exact P|reflexivity].
- right;exists u;split;[exact P|split;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ P)]|exact E]].
Qed.
Lemma standalone_no_return {F}(s t:state 64 F)f es v:evaluate(panLang.Call(Some(None,None))f es,s)=(Some(panSem.Return v),t) ->False.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try discriminate E;repeat match type of E with context[if ?c then _ else _]=>destruct c end;try discriminate E.
Qed.
  Definition Yco {F}(o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(x:state 64 F):=nested_frames root stack((ev,rec)::tail) /\rj_inv o ev rec tail l bs tx msg fence first x/\ Ygl x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yff x bs pl rows n bo arr tx log builder msg fence first.
Lemma Yfej {F}(s z:state 64 F)k v:Ya(set_var k(ValWord v)(set_locals(locals s)z))k v.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k))as[_|Ne];[reflexivity|congruence]. Qed.
Lemma Yfek {F}(s z:state 64 F)k k' v w:k<>k' ->Ya s k' w ->Ya(set_var k v(set_locals(locals s)z))k' w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k'))as[E|_];[congruence|tauto]. Qed.
Lemma Yfel {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yah r ->rj_inv o ev rec tail l bs tx msg fence first t \/exists u last,reached body start q u/\mapped u/\Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yir body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Se:YcN(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx&Cx&Ox).
destruct(YfHY body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz&Cz).
destruct(Yli body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;exact(Ykm z t o root stack ev rec tail l bs tx msg fence first N Ft Iz)].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:Yzo s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Ytk(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(Y1I s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y3L s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YVk _ _ _ _ _ Ms Bind)|split;[|exact(conj Tail Ft)]]].
exact(conj N(conj(Ykm z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma Yfem {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yah r ->exists u last,reached body start q u/\mapped u/\Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yir body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(Yn9 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdES(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
pose proof(Ykm s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx&Cx&Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YfXJ(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia])Lx Cx Ox)as(Lz&Cz&Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:Yzo s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Ytk(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(Y1I s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y3L s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YVk _ _ _ _ _ Ms Bind)|split;[|split;[exact(Yfej s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]].
exact(conj N(conj(Ykm z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma Y61 {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros E D B(N&Ix&LF&LH);split;[exact N|split;[exact(YXN o x y root stack ev rec tail l bs tx msg fence first N E D B Ix)|split]].
- exact(YdC3 x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E D B LF).
- exact(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first LH E D B).
Qed.
Lemma Ygj {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:Yj y=Yj x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Eq;assert(G:globals y=globals x)by exact(f_equal(@globals 64 F)Eq);assert(Mm:memory y=memory x)by exact(f_equal(@memory 64 F)Eq).
apply Y61;[unfold Yx;now rewrite G,Mm|exact(f_equal(@memaddrs 64 F)Eq)|exact(f_equal(@be 64 F)Eq)].
Qed.
Lemma Yfen {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yah r ->rj_inv o ev rec tail l bs tx msg fence first t \/exists u last w,reached body start q u/\mapped u/\Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yir body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx;exact(Y61 o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;exact(proj1(proj2(Ygj o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(Yaf8 _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
assert(Mu:mapped u).
{ assert(Bind:Yzo s u key(strlit "access_gas_cost")es)by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YVk _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(Ygj o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[reflexivity|exact(conj Tail Ft)]]]].
Qed.
  Lemma Yfeo {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c:mapped s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(YxC,s)=(None,t) ->rj_inv o ev rec tail l bs tx msg fence first t/\Yak t bs pl rows n bo arr tx log builder msg fence first/\ Yb0 t bs tx/\locals t=locals s.
Proof.
intros M(N&Ix&LF&LH)Addr C E.
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyC s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydh s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yfei en z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv N Fr(Ykm s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix) (Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152(Yh6 s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl(Yek s en _ _ eq_refl Idx)Body)as(I1&I2&I3).
split;[exact(Ykm z t o root stack ev rec tail l bs tx msg fence first N Ft I1)|split;[exact(Ycu z t _ _ _ _ _ _ _ _ _ _ _ _ Ft I2)|split;[exact(Yek z t _ _ Ft I3)|exact Loc]]].
Qed.
Lemma YWK {F}(s t:state 64 F)o:mapped s ->evaluate(YxC,s)=(Some o,t) ->Yah(Some o) ->False.
Proof.
intros M E Fl;destruct o as[| | | |v|tag ex|evt];try solve[cbn in Fl;contradiction].
- exact(standalone_no_return s t _ _ v E).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Q:evm_free YeU YxC=true)by(vm_compute;reflexivity).
exact(YjH(YxC,s)(proj1 M)Q _ _ E ex eq_refl).
Qed.
  Theorem Yfep input ctxt s0 k fb T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq Yka(panLang.Seq YxC(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true ->reached QG.entry_call start fb h ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Shape Ct Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yfel _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&R1&F1)];[exact Done|apply(Ykm l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(Yfem _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&A2&_&R2&F2);apply(Ykm l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(Yfen _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&Loc3&R3&F3)];[exact Done|apply(Ykm l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
assert(Ch:Yeo(effect_function YcN 2)Yka=true/\ keeps_local(strlit "addr")Yka=true/\keeps_local(strlit "c")Yka=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YuY u3 l3 h root stack ev rec tail l bs tx msg fence first Yka 2 _ Cc M3 N I3 E Lf). }
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first Yka 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa Yka u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG Yka u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(Yka,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(Yka,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
destruct(Yfeo u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Ykm last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(Ykm u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yet en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YuY u6 last h root stack ev rec tail l bs tx msg fence first T 3 r Ct(path_mapped _ _ _ _ Ms Next)N(Ykm z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.
Definition hash_tail:prog 64:=match site[nested;nested;nested;right_seq;right_seq](Yh guestFn_op_extcodehash)with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example op_extcodehash_shape:Yh guestFn_op_extcodehash=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq Yka(panLang.Seq YxC(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]hash_tail))))).
Proof. reflexivity. Qed.
Example account_tails_checked:Yeo(effect_function YcN 3)YBD=true/\Yeo(effect_function YcN 3)hash_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem Yfeq input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_op_extcodehash)h ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_op_extcodehash,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start.
exact(Yfep input ctxt s0 k _ hash_tail h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)).
Qed.
  Theorem Yfer input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_op_balance)h ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_op_balance,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
rewrite op_balance_shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yfel _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&R1&F1)];[exact Done|apply(Ykm l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(Yfem _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&A2&_&R2&F2);apply(Ykm l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(Yfen _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&Loc3&R3&F3)];[exact Done|apply(Ykm l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
assert(Ch:Yeo(effect_function YcN 2)Yka=true/\Yeo(effect_function YcN 3)YBD=true/\ keeps_local(strlit "addr")Yka=true/\keeps_local(strlit "c")Yka=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc&Ct&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YuY u3 l3 h root stack ev rec tail l bs tx msg fence first Yka 2 _ Cc M3 N I3 E Lf). }
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first Yka 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa Yka u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG Yka u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(Yka,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(Yka,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
destruct(Yfeo u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Ykm last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(Ykm u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yet en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YuY u6 last h root stack ev rec tail l bs tx msg fence first YBD 3 r Ct(path_mapped _ _ _ _ Ms Next)N(Ykm z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.
        End QiD.
Module QM7.
Import Qaj QaG QaV Qbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaF Qap QQ Qct QJ.
Open Scope N_scope.
Import Qao Qay QgH QaF.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb56 Qf4 Qb4r QQR QZL.
Import panLang.
Import Qak QfP QdX Qfh Qmy Qg0 QJU Qmx.
Import ListNotations.
Definition YO2(ev a:word 64):=a<>(ev+n2w 16)%w/\w2n a+8<=w2n ev+240.
Lemma Y5W {F}(s:state 64 F)ev f args cost p ls rt r z:Ytk f=Some cost ->mapped s ->YH ev ->YF s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->globals z=globals s/\forall a,YO2 ev a ->memory z a=memory s a.
Proof.
intros Price M Fr Ev Entry Run Flow;pose proof Entry as(vs&_&Look&_).
set(en:=set_locals ls(dec_clock s))in*.
unfold Ytk in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)QJU.YHu Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
+destruct(YEV en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YGT en z ev sp rv Ev Read Run)as(G&_&W).
split;[exact G|intros a(Ne&_);exact(W a Ne)].
+pose proof(YR8 en z tag ex(proj1 M)Run)as Eq.
split;[exact(f_equal snd Eq)|intros a _;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst;exfalso;rewrite(proj1 M)in Look.
exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Run). }
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy en z ev v(proj1 M)Ev ltac:(lia)Run)as(G&W).
split;[exact G|intros a(_&Lo);apply W;now left].
Qed.
Import Qb4 Qb4i Qb4h QAx QIo Qb1 QmM QbD Qab.
Lemma Yfes {F}(s z:state 64 F)(op:word 8)r:Ytg s op ->mapped s ->evaluate(dispatcher,Ya2 s(w2w op))=(r,z) ->Yah r ->Yj z=Yj s.
Proof.
intros[(Pop&Zero)|(Byte&owner&message&flag&Static)]M Run Good.
- exact(Yer5(Ya2 s(w2w op))z(w2w op)r Pop eq_refl(proj1 M)Zero Run).
- exact(proj2(Yeqx(w2n op)(Ya2 s(w2w op))z owner message flag r Byte eq_refl(proj1 M)Static Run Good)).
Qed.
Lemma Yfet {F}(s t:state 64 F)ev rec(op:word 8):Ytg s op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec.
Proof.
intros Early Fetch M Fr Gap L Call;apply(Y7D s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;pose proof(Yfes s z op r Early M Run Good)as Eq.
split;[exact(YeG s z ev rec(f_equal(@Yx F)Eq)L)|].
intros a _;now rewrite(f_equal(@memory 64 F)Eq:memory z=memory s).
Qed.
Lemma Yfeu {F}(s t:state 64 F)ev rec(op:word 8):Ytg s op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->evaluate(Yz,s)=(None,t) ->Yad t ev.
Proof.
intros Early Fetch M Fr Gap L Buf Call.
refine(proj2(Ydct s t ev rec _ Fetch M Fr Gap(conj(proj1 L)Buf)_ Call)).
intros z r Run Good;exact(YQq s z ev rec(Yfes s z op r Early M Run Good)(conj(proj1 L)Buf)).
Qed.
Theorem Yfev {F}(s t:state 64 F)ev rec(op:word 8): (Ytg s op \/Ys1 s op) ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->evaluate(Yz,s)=(None,t) -> (forall key,List.In key Qb56.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,YO2 ev a ->Yfq ev rec a ->memory t a=memory s a.
Proof.
intros Case Fetch M Fr Gap St Call.
set(en:=Ya2 s(w2w op))in*.
set(Q:=fun x:state 64 F=>YTD s x ev rec/\globals x=globals s/\ forall a,YO2 ev a ->memory x a=memory s a).
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
destruct Case as[Early|(e&Active&Short)].
{ pose proof(Yfes s z op r Early M Run Good)as Eq.
assert(G:globals z=globals s)by exact(f_equal(@globals 64 F)Eq).
assert(W:memory z=memory s)by exact(f_equal(@memory 64 F)Eq).
split;[apply(Ye1r s s z ev rec(f_equal(@Yx F)Eq));exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))|].
split;[exact G|intros a _;now rewrite W]. }
unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
refine(YerP ev rec Q(fun x H=>proj1(proj1 H))_ _ en z(w2w op)r Short eq_refl M Fr(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(conj eq_refl(fun _ _=>eq_refl)))Run Good).
- intros x y E(C&G&W);split;[exact(Ye1r s x y ev rec E C)|].
split;[exact(eq_trans(f_equal snd E)G)|intros a A;rewrite(f_equal fst E:memory y=memory x);exact(W a A)].
- intros site x f args cost Price Mx Frame Here p ls rt res y(C&G&W)Entry Body End;split.
+exact(YerQ s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+destruct(Y5W x ev f args cost p ls rt res y Price Mx Fr(proj1(proj1 C))Entry Body End)as(K&Keep).
split;[now rewrite K|intros a A;rewrite Keep by exact A;exact(W a A)]. }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(_&G&Keep).
split;[intros key _;change(FLOOKUP(globals z)key=FLOOKUP(globals s)key);now rewrite G|intros a A _;exact(Keep a A)].
- destruct(Act z _ Run eq_refl)as(((Ev&Cur&Empty&_) &_) &G&Keep).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ypr entry u ev rec err v Qb56.rollback_counter_keys ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fr Gap Arg Body)as(K&Keep2).
split.
+intros key I;rewrite(f_equal(@globals 64 _)End:globals t=globals u),(K key I).
change(FLOOKUP(globals z)key=FLOOKUP(globals s)key);now rewrite G.
+intros a A Hand;rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact(Keep a A).
Qed.
End QM7.
Module QFa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QlK Qfa Qgu Qa4 QUy QzU Qvo Qap QaE Qbo QQ Qfx Qct Qaf QJ Qab Qaj Qb5m QN QMy Qae Qby.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.
Lemma Yfew {F} stmt(s t:state 64 F)fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaX r ->forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Static M Run Flow key In.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)key=FLOOKUP(globals s)key).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ H;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact H. }
refine(YvW stmt s P Transport _(Yqm stmt s P Transport YcN _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
- intros site f args Checked Here x p ls rt o z At P0(vs&_&L&_)Call End;pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in L.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Keys.
pose proof((proj1(forallb_forall _ _))Keys f(YCc f Checked))as K.
exact(eq_trans(YbM key 7 f K vs p ls rt L(set_locals ls(dec_clock x))z o C Call)P0).
Qed.
Lemma YxN {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->table_heap_frame x y hp stop -> (forall key,List.In key rollback_counter_keys ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbN y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior& (rn&State) &Fl)Frame Keys Before After.
assert(R0:YsC x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior)by(exists rn,L;exact State).
destruct(Yes1 x y hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R0 Frame(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl))) (Keys _(or_intror(or_intror(or_introl eq_refl))))Before After)as(ry&Ly&N&Cap&Dir&Hist&Ry&Oy&_).
destruct State as(_&_&_&_&R&_&E&Cv).
destruct Frame as[H Pt Al Span Bs Ts Dom Byt Keep].
destruct(YeYP x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(_&Ey).
exists prior;split;[exists ry;exact(conj N(conj Cap(conj Dir(conj Hist(conj Ry(conj Oy(conj Ey Cv)))))))|exact Fl].
Qed.
Lemma Yc2 {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj y=Yj x ->YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YbN y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After Fr Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
assert(G:globals y=globals x)by exact(f_equal(@globals 64 _)Fr).
refine(YxN x y hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact H|unfold Yn;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact(f_equal(@memaddrs 64 _)Fr)|exact(f_equal(@be 64 _)Fr)|].
intros a End;exact(f_equal(fun z=>memory z a)Fr).
- intros;now rewrite G.
Qed.
Lemma Yfex {F} stmt(s t:state 64 F)ev rec fuel r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->Ya9 s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Static M Fr St Run Flow Before After Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
destruct(Yt0 stmt s t ev rec fuel r Static M Fr St Run Flow)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YxN s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _(Yfew stmt s t fuel r Static M Run Flow)Before After).
constructor;[exact H|unfold Yn;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.
End QFa.
Module QMm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf QM7 QFa Qvo Qaa Qap QaG QaE QaV QQ QQR Qe0 QJ Qab QN Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Definition YlR {F}(s t:state 64 F):=globals t=globals s/\memaddrs t=memaddrs s/\be t=be s/\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Lemma Yfey {F}(s t u:state 64 F):Yj u=Yj t ->YlR s t ->YlR s u.
Proof.
intros Eq(G&D&B&W).
split;[exact(eq_trans(f_equal(@globals 64 _)Eq)G)|].
split;[exact(eq_trans(f_equal(@memaddrs 64 _)Eq)D)|].
split;[exact(eq_trans(f_equal(@be 64 _)Eq)B)|].
intros a I;exact(eq_trans(f_equal(fun x=>memory x a)Eq)(W a I)).
Qed.
Lemma YSx {F}(s:state 64 F)ev f args cost p ls rt r z:Ytk f=Some cost ->mapped s ->YH ev ->YF s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->YlR s z.
Proof.
intros Price M Fr Ev Entry Run Flow.
destruct(Y5W s ev f args cost p ls rt r z Price M Fr Ev Entry Run Flow)as(G&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj G(conj D(conj B _))).
destruct Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
intros a Hi;apply W;split;[|lia].
intro E;subst a;rewrite Yq in Hi by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yfez {F}(s:state 64 F)f args p ls rt r z:arithmetic_reader 5 f=true ->mapped s ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->YlR s z.
Proof.
intros Ar M Entry Run.
destruct(YAW s z _ _ p ls rt _ Ar(proj1 M)Entry Run)as(Mz&Gz).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj Gz(conj D(conj B _)));intros a _;now rewrite Mz.
Qed.
Lemma YzW {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YlR s t ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After(G&D&B&W)Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YxN s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact H|unfold Yn;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
- intros;now rewrite G.
Qed.
End QMm.
Module QZW.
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
Import QM7 QZ Qaa Qap Qbc QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import alignment.
Definition meter_cells {F}(s t:state 64 F)ev:=forall i,i=32 \/i=64 \/i=192 ->Yl t ev i=Yl s ev i.
Lemma Yff0 {F}(s t:state 64 F)ev:YH ev ->(forall a,YO2 ev a ->memory t a=memory s a) ->meter_cells s t ev.
Proof.
intros Fr W i I;apply W.
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia|rewrite Off by lia;lia].
Qed.
End QZW.
Module QXh.
Import QMm.
Import asm.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ.
Import SourceSemantics.
Import Qbu QtB Qkq QaV Qap QeU Qac QZ.
Local Opaque evaluate guestAst Yi.
Import QiD QiZ Qab.
Import extra.
Import QSo QQR Qkr Qfa Q4p QAB Qon QO8 Qak Qmy QJU Qbf QeU.
Import QbD QbG5 QdU Qe0 Qmx QWN Qg0 QZW QM7.
Lemma Yff1 {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yah r ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(meter_cells s t ev/\YlR s t) /\(Yad s ev ->Yad t ev) \/exists u last v,reached body start q u/\mapped u/\Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ (meter_cells s u ev/\YlR s u) /\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,v) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yir body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Se:YcN(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx&Cx&Ox).
destruct(YfHY body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz&Cz).
destruct(Yli body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
pose proof(YSx s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)as Heap.
assert(Cells:meter_cells s z ev).
{ apply(Yff0 s z ev Fr);exact(proj2(Y5W s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left].
2:{
destruct Entry as(vs&A&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)YHu Look)as Eb;subst bd.
pose proof(YR8(set_locals ls(dec_clock s))z tag ex(proj1 Ms)Body)as Mem.
split;[|split;[split;[intros i I;unfold Yl;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(Yfey s z t Ft Heap)]|]].
2:{ exact(Yem s t ev(eq_trans(f_equal(@Yx _)Ft)Mem)). }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
apply(Ygj o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft).
exact(Y61 o s z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Mem D B(conj N(conj Ix(conj LF LH)))). }
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:Yzo s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Ytk(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(Y1I s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y3L s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YVk _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|exact(conj(YfaB s u key _[]ev 1 Price Ms Fr(proj1(proj1 LF))Bind) (conj eq_refl(conj Tail Ft)))]]]].
exact(conj N(conj(Ykm z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma Yff2 {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yah r ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(meter_cells s t ev/\YlR s t) /\(Yad s ev ->Yad t ev) \/exists u last w,reached body start q u/\mapped u/\Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ (meter_cells s u ev/\YlR s u) /\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yir body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx;exact(Y61 o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(Yfez s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start(fun u=>meter_cells s u ev)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;unfold Yl;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Ygj o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;unfold Yl;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(Yfey s z t Ft Heap)]|]]].
2:{ destruct(YAW s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
apply(Yem s t ev);rewrite(f_equal(@Yx _)Ft:Yx t=Yx z).
unfold Yx;now rewrite Mz,Gz. }
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(Yaf8 _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
destruct(YAW s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
assert(Buf:Yad s ev ->Yad u ev).
{ apply(Yem s z ev);unfold Yx;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:Yzo s u key(strlit "access_gas_cost")es)by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YVk _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(Ygj o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.
Lemma Yff3 {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh f es q r:arithmetic_reader 5 f=true ->mapped start ->reached body start(panLang.DecCall key sh f es q)s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->Yah r ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(meter_cells s t ev/\YlR s t) /\(Yad s ev ->Yad t ev) \/exists u last w,reached body start q u/\mapped u/\Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ (meter_cells s u ev/\YlR s u) /\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,w) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yir body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx;exact(Y61 o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(Yfez s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start(fun u=>meter_cells s u ev)f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;unfold Yl;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Ygj o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;unfold Yl;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(Yfey s z t Ft Heap)]|]]].
2:{ destruct(YAW s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
apply(Yem s t ev);rewrite(f_equal(@Yx _)Ft:Yx t=Yx z).
unfold Yx;now rewrite Mz,Gz. }
set(u:=set_var key v(set_locals(locals s)z))in*.
destruct(YAW s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
assert(Buf:Yad s ev ->Yad u ev).
{ apply(Yem s z ev);unfold Yx;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:Yzo s u key f es)by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YVk _ _ _ _ _ Ms Bind). }
exists u,last,v;split;[exact Next|split;[exact Mu|split;[exact(Ygj o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.
Lemma Yff4 {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yah r ->exists u last,reached body start q u/\mapped u/\Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ (meter_cells s u ev/\YlR s u) /\(Yad s ev ->Yad u ev) /\Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yir body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
pose proof(YSx s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)as Heap.
assert(Cells:meter_cells s z ev).
{ apply(Yff0 s z ev Fr);exact(proj2(Y5W s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(Yn9 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdES(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
pose proof(Ykm s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx&Cx&Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YfXJ(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia])Lx Cx Ox)as(Lz&Cz&Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:Yzo s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Ytk(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(Y1I s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y3L s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YVk _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|split;[exact(YfaB s u key _ es ev 0 Price Ms Fr(proj1(proj1 LF))Bind)|];split;[exact(Yfej s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(Ykm z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
End QXh.
Module QbIM.
Import asm.
Import QaB Qad Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QG.
Import SourceSemantics.
Import Qkc Qbu Qkq Qap QdE QeU QZ QyM.
Local Opaque evaluate guestAst Yi.
Import QiD QiZ Qcc Qar QaeB QbFz Qak9 Qqq QkZ Qbj Qab.
Import extra.
Definition Yff5(p:prog 64):bool:=match p with panLang.Call _ f _=>bool_decide(f=strlit "warm_after_charge")|_=>false end.
Definition Yyb(ck:mlstring):prog 64:=panLang.Call(Some(None,None))(strlit "warm_after_charge")[panLang.Var Local(strlit "addr");panLang.Var Local ck].
Lemma YIX {F}(s u:state 64 F)lower ck:mapped s ->base_addr s=n2w sourceBase ->YC QG.entry_call s lower ->YB QG.entry_call s lower ->reached QG.entry_call s(Yyb ck)u ->lower<=clock u ->YZ u.
Proof.
intros M Base U P Site Time.
refine(Yld Yff5 s u(Yyb ck)lower _ _ eq_refl eq_refl _ _ _ M Base U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
Qed.
Import QbD Qajw QdU Qajv.
Lemma Yff6 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first addr c ret:YH ev ->mapped s ->Ygs s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yff s bs pl rows n bo arr tx log builder msg fence first ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Ygs t ev rec ev bs pl rows n bo arr tx log builder msg fence first/\ (forall w,w2n Yy<=w2n w ->memory t w=memory s w) /\(Yad s ev ->Yad t ev) /\Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr M Setup Ix Hi Fit Addr Cw Run.
set(P:=fun x:state 64 F=>Ygs x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\ (forall w,w2n Yy<=w2n w ->memory x w=memory s w) /\(Yad s ev ->Yad x ev) /\Yff x bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall x y,Yj y=Yj x ->P x ->P y).
{ intros x y Eq(A&High&Buf&B).
pose proof(f_equal(@Yx _)Eq)as G;pose proof(f_equal(@memaddrs 64 _)Eq)as D;pose proof(f_equal(@be 64 _)Eq)as E.
exact(conj(Ype x y ev rec ev bs pl rows n bo arr tx log builder msg fence first G D E A) (conj(fun w L=>eq_trans(f_equal(fun z=>memory z w)Eq)(High w L))(conj(fun b=>Yem x y ev G(Buf b))(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first B G D E)))). }
change(evaluate(panLang.Seq(panLang.If YJB YZN panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaG(panLang.If YJB YZN panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(Move u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YJB eval]in Guard;unfold Ya in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydh s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Move s en eq_refl(conj Setup(conj(fun _ _=>eq_refl)(conj(fun b=>b)Ix))))as(Live&_&Buf&Ready&Order).
assert(S:YdF8 en ev).
{ right;right;exists addr;split;[reflexivity|].
destruct Ready as((hp&_&_&_&Hp&_) &_);exists hp;split;[exact Hp|right;auto]. }
apply(Move fin u Inner).
split;[exact(YdF9 en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall)|].
split;[exact(Ydcm en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall)|].
split;[exact(fun b=>Ydcn en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall(Buf b))|].
split;[exact(proj1(YddK en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first addr rv Fr Fr M Live Ready(or_introl(conj Hi Fit))eq_refl S WCall))|].
exact(Yfa3 en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first addr rv Fr Fr M Live Order eq_refl S WCall).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact(conj Setup(conj(fun _ _=>eq_refl)(conj(fun b=>b)Ix))).
Qed.
Import Qec QkB QgY QcU Qco QbIL Qat.
Lemma YK0 {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:YZ s ->mapped s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(Yyb ck,s)=(None,t) ->locals t=locals s/\YZ t/\(forall i,i<280 ->Yl t ev i=Yl s ev i) /\(Yad s ev ->Yad t ev) /\exists aa ak,Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros Arena M Live Addr C E.
destruct Live as(N&Ix&LF&LH).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
assert(Setup:Ygs s ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(Yft s ev rec(proj1(proj1 Ix)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp&top&_&_&_&_&_&_&_&T&Fp&_&Le&_).
rewrite T in Top;injection Top as<-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydh s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyC s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(Yfei en z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv N Fr(Ykm s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix) (Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152(Yh6 s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl(Yek s en _ _ eq_refl Idx)Body)as(I1&I2&I3).
split;[exact Loc|].
pose proof(Ykm z t o root stack ev rec tail l bs tx msg fence first N Ft I1)as Jt.
pose proof(Ype s en ev rec ev bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Setup)as Se.
destruct(Yff6 en z ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w c rv Fr M Se(lookup_handles_data s en bs pl rows n bo arr tx log builder msg fence first LH eq_refl eq_refl eq_refl)Hi Fit eq_refl eq_refl Body)as(Sz&High&Buf&Hz).
split;[exact(proj1(Ype z t ev rec ev bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)Sz))|].
split.
{ intros i Small;unfold Yl;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;lia. }
split;[intros b0;exact(Yem z t ev(f_equal(@Yx _)Ft)(Buf b0))|].
destruct Sz as(_&_&St&_&aa&ak&Lz).
exists aa,ak;split;[exact N|split;[exact Jt|split]].
- exact(YgQ z t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak Ft(conj St Lz)).
- exact(lookup_handles_data z t bs pl rows n bo arr tx log builder msg fence first Hz(f_equal(@Yx _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)).
Qed.
End QbIM.
Module QbIN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qae Qad Qab QaL QU Qau Qaa QZ QiP QhA.
Import lemmas.
Import QaB Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0 Qau Qbg Qak Q7M Qbf Qaj Qac Qeu QcZ QbX QQJ Qbe Qy0 Qac6 Qio Qaz QgY QaJ Qhl Qat QbE Qbh.
Import Qa9 Qy6 QcU QaD Qaj5 Qul Qbm Qas.
Import Base.
Import words alignment.
Import panSem.
Import QaD Qbm Qdq Qbh QaJ Qau Qat QaT Qae QbE Qa0 Qad.
Import SourceSemantics Parameters.
Import QQ QJ QaJ QN Qae Qad Qau.
Import SourceSemantics.
Import Qdq.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QQ QaX Qae Qad Qbm QaT QaL QZ QU Qax Qaa Qac Qak Qaj QhI QaB QbY Qab Qaz Qat QfS Qa0 Qa9 QbE QaD Qau QaJ Qby.
Import Ast HostMemory.
Import QaB QT QU QQ Qac QgY Qab Qaj QJ Qbh QaJ QN Qae Qby Qad Qak.
Import asm.
Import Qa2 Qpy Qa7 QaZ QcZ Qak.
Import Qbk ProtectedGlobal.
Import Qaj QMs QaM QKr Qae2 Qy6.
Import Qbm QZ Qaa QaL Qax Qat Qae Qa0 QcU QaB QT QU QQ Qac QJ Qab QN QaT Qad Qa9 Qau QeO Qdq Qhl QbE.
Import QaD Qio Qap QaJ Qbh Qaz Qul QgY Q4V.
Import Parameters SourceSemantics.
Import QN QT QaR QaD Qa0 Qbm QnC Qaa QaL QZ QaJ Qat Qa9 QaT Qau Qae Qad QcU QgY Qbh Qby.
Import extra.
Import Qaj QaQ Qaa QiF Qef Qnj Qha QgV Qkb QiP QaL QaT Qdq Qbm QZ Qac.
Import Qbh Qby.
Import Qau QaJ Qul QgY QN QT Qad Qae Qbg Qak QaB Qy0 QQ QJ QaM Qax Qab QU QbF.
Import option.
Import ProtectedGlobal QaH Qaj.
Import Qad Qax QN QU QQ QT QJ.
Import alist.
Import panProps.
Import Qaj.
Import QgM QaM Qwt.
Import ProtectedGlobal.
Import Qak Qdc Qlc Qax QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qae Qad Qbe QU Qap Qeu QaL Qau QZ Qa7 Qaa QN QT QnC QaZ Qbg QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import Qbm Qa0 QaD QaJ Qbh QV0.
Import Qg2 Qmv Qjy Qqb.
Import QEx Qj5 QaP QR7 QX4.
Import Qmi Qau Qbp.
Import Qwz QiK Qil QjF.
Import QoL.
Import QbCW QaR Q1E Qaz QfW Ql5 QXc.
Import SiteTracker.
Import Qgb Qae Qs7 Quw.
Import QaQ.
Import MessageFields.
Import QbF QfB.
Import QE1 Q4b QaL Qad Qbu Qey QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ QaB Qbk.
Import QPP QQh Qow Quj QbX Qak QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import Qa9G QF7 Qa3C Qaj.
Import Qkq QBh QtB QFc.
Import Qbf QaZ QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qax Qdx QVS Qkh Qfp QwK QN QT QU Qaa QZ Qap QQ Qa7 Qgp Qvj Qbe Qa2 Qarr QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN Qot.
Import QZ Qgk QaH Qa3 QaP Qab QaB Qak.
Import Qac FrameIterationWork Qaj.
Import Qbp QaX Qcs Qef Qbk.
Import Q1E QbCq QbCu QbCt QfW QbCW QbCl.
Import Qbf ProtectedGlobal.
Import QT QN QJ Qap Qaa QU QQ QbD0 Qqf QbD6 Qjy QaZ Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 Qeu QbDl Qqb QVS QBh QX4 Qs7 QfB Qmi Qgb Qey Qbu QbE QaJ QaD Qbh Qio Qaz Qbe Qau Qdq QaR.
Import list.
Import QbDp QXc Qey QaR Qbu Qgb QBh QX4 Qs7 QfB QaZ QdH QoT.
Import QmZ.
Import QkO Qf0.
Import QIY.
Import Q4G QT QN QU QZ Qax QQ Qa7 Qap Qaa.
Import ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw QeG Qww.
Import QP5 QnC.
Import QiN.
Import QE1 QtL.
Import Quw Qby QiF QgI.
Import Qeu.
Import QaQ QFc QYL Qbe Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh QaR Qbu QVS QX4 Qs7 Qmi Q9Y.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx QfB Qgb QjF QBh Qj5 Qey Qdc.
Import ProtectedGlobal.
Import Qak Qaj QaX Qac QhI QbY QfS Qa9 QeO Qdq Qio Q4V Qa2 Qpy QaZ QcZ Qbk QMs.
Import QKr Qbf.
Import Qbg Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QU Qax QkO QbX QtK QmZ Qap.
Import MessageFields Qaa.
Import QIY.
Import Qbm QZ Qab Qae QbE Qa0 QcU.
Import Qa7 QT QaM QbM QQ QSF QN QJ.
Import QtB Qkq QbF Qbp Qad QbAR QoL Qkc QaD QaT Qat Qau QaB QaL Qaz Qhl QR6 Qbh Qaj5 QgY QaJ Qul.
Open Scope N_scope.
Import QbIL Qaj5.
Local Opaque Yi guestAst evaluate.
  Lemma Yff7 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop):let buf:=YE bs in Y7 s bs tx msg fence first owns ->owns buf 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n buf)52 ->Y7 t bs tx msg fence first owns.
Proof.
intros buf(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Key Lo End Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold Yn;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(YlZ s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
specialize(Away buf 64 b len Key Seg);unfold YU in Away;apply W;lia.
Qed.
  Theorem Yff8 {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:let buf:=YE bs in nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n buf)52 ->rj_inv o ev rec tail l bs tx msg fence first t/\Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf N(Lx& (owns&Rt&Res) &Ox)RM Lo End Gl D B W.
split;[|exact(YdaF s t bs pl rows n bo arr tx log builder msg fence first RM Lo End Gl D B W)].
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&BsFit&TxFit&Fence&MsgFit&First&_).
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YrV s bs tx msg fence first owns _ Rt RM).
assert(Key:O buf 64)by(right;left;apply active_key_region).
pose proof(Yff7 s t bs tx msg fence first O RO Key Lo End Gl D B W)as ROt.
assert(Above:forall a,w2n msg+176<=w2n a ->memory t a=memory s a)by(intros a A;apply W;right;lia).
pose proof Lx as(Sx&Px&_).
destruct(Yft s ev rec Sx)as(sp&Sp&SpLo&SpRec).
assert(HpLim:w2n hp<=scratchStart)by(change scratchStart with(w2n Yy);exact Lim).
assert(High:forall a,w2n sp<=w2n a ->memory t a=memory s a)by(intros a A;apply Above;lia).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->YD b len a ->memory t a=memory s a)by(intros b len a _ Mb(Cw&_);apply Above;lia).
pose proof Px as(Act&Tl&_).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->YH p/\w2n sp<=w2n r0/\YEa s p r0).
{ intros p r0[E|I].
- injection E as<- <-;exact(conj Fe(conj SpRec(YfC s ev rec Act))).
- destruct(Ymh _ _ _ _ _ N p r0 I)as(Hr&Fp);split;[exact Fp|split;[lia|exact(YfC s p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,Yl s p 136=panSem.Word tab ->w2n sp<=w2n tab/\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp&Sr& (tab' &keys&nodes&ord&cap&size&stride&P136&D1&Order&W1&Rb&L1)).
rewrite Tb in P136;injection P136 as<-;pose proof Order as(O1&O2&O3&O4&O5);lia. }
destruct(YUC s ev rec tail Px)as(hp0&Hp0).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals t)k0=FLOOKUP(globals s)k0)by(intros k0 _;now rewrite Gl).
split.
- apply(YfYl s t root stack ev rec tail l sp N D Gk);[|exact SpRec|exact High| | |exact Lx].
+intros low(h1&H1&L1);exists h1;split;[unfold Yn in*;now rewrite Gl|lia].
+intros a A;destruct(YAd s ev rec hp0 a(YfC s ev rec Act)Fe Hp0 A)as[Below|[Mid|[E|E]]].
*destruct(YLi s ev rec hp0 a(YfC s ev rec Act)Fe Hp0 A Below)as(b&len&Rs&Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
*apply High;lia.
*subst a;apply High;pose proof Fe as(Lo' &Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*subst a;apply High;pose proof Fe as(Lo' &Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
- split.
+exists O;split;[exact ROt|].
intros p r0 I b len Rsz.
destruct(Frames p r0 I)as(Fp&Sr&Pp).
pose proof Fp as(Lp&Rp&_);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab&keys&nodes&ord&cap&T136&_).
assert(K136:memory t(p+n2w 136)%w=memory s(p+n2w 136)%w).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' &k1&n1&o1&c1&z1&t1&P136x&D1&Order&W1&Rb&L1);pose proof Order as(O1&O2&O3&O4&O5);lia. }
assert(P136:Yl s p 136=panSem.Word tab)by(unfold Yl in*;rewrite<-K136;exact T136).
destruct(Hdr p r0 I tab P136)as(Ht&Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(YDb s t p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r0 I b len Rse)as(Ob&Mb);exact(conj(or_introl Ob)Mb).
+intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off&Off& ->)|Hh] &_);[rewrite Yq by(pose proof Fe as(_&Ro&_);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
Local Opaque Yi guestAst evaluate.
  Theorem Yff9 {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first row name key item hp:nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->Yan s tx(record_offset row)(Yo item) ->Yn s hp ->YaT s hp item ->YMH(Yo item)(array_order(table_arrays_at item))(Yde(table_arrays_at item))key hp(Yaw item) ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N Ix Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Ymj s t _ name tx(Yo item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
pose proof(Yfeg en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key(n2w 1)ret N(Ykm s en o root stack ev rec tail l bs tx msg fence first N Entry Ix)(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Me Member Field(YiZ s en hp item Entry Row)Pe Al Limit Rel T Key V Body)as Ifin.
exact(Ykm fin t o root stack ev rec tail l bs tx msg fence first N Exit Ifin).
Qed.
  Theorem YffA {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first buf:nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->mapped s ->Ya s(strlit "k")buf ->evaluate(Yep 40 "k",s)=(None,t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N Ix Tables(hp&item&Ptr&Slot&Row&Size&Older)M Key Run.
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
exact(Yff9 s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(Build_record_table 40 52 56 8)"k" buf item hp N Ix Tables Member Slot Ptr Row ltac:(left;left;rewrite Size;lia)M Key Run).
Qed.
  Theorem YffB {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first ret:let buf:=YE bs in nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros buf N Ix Tables Cache Lo Floor M Buf Run.
set(R:=fun u:state 64 F=>Yak u bs pl rows n bo arr tx log builder msg fence first).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YXN o s t root stack ev rec tail l bs tx msg fence first N Data D B Ix).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Re:R en)by exact(YTt s en _ _ _ _ _ _ _ _ _ _ _ _ Tables Before De Be).
pose proof(YXN o s en root stack ev rec tail l bs tx msg fence first N Before De Be Ix)as Ie.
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
assert(Rentry:R entry)by(eapply(Ycu en entry);[reflexivity|exact Re]).
destruct(Yff8 entry z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first N(Ykm en entry o root stack ev rec tail l bs tx msg fence first N eq_refl Ie)Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as(Iz&Rz).
assert(Centry:Ygz entry tx buf)by(exact(Yx2 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdaG entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Ru:R u)by(eapply(Ycu z u);[unfold u;reflexivity|exact Rz]).
assert(Cu:Ygz u tx buf)by(exact(Yx2 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YffA u mid o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first buf N(Ykm z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Ru Cu Mu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YXN o mid t root stack ev rec tail l bs tx msg fence first N All D B Imid).
Qed.
End QbIN.
Module QbIO.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QY Qhy QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import Qaw QU Qac QhI Qan Qcw QaB Qag QbY Qab Qaz Qat QfS Qa9.
Import alignment.
Import QeO QhX QmK QhB Qaq Qci Qex Qcw Qc7 QSv QajV QajW Qkt QhW Qh9 QajU Qba Qbj Qap QaJ Qbh Qaz Q8X Qx1 Qul QgY QUw QO5 Qgo Q4W Qec.
Import Base.
Import Qc7 QT Qag Qaf QJ QN QG.
Import words alignment.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qaw Qan Qah QY Qby.
Import QN QT QJ QG QQ QeO QaT Qae Qad Qab QU QiP QhA Qbj QaB Qag QaX Qc7 Qaf Qac QbX Qbe Qaz QgY QaJ Qhl Qat Qbh.
Import Qa9 Qul Qgo QUw Qas.
Import panSem.
Import Qbh Qat QaT Qc7 Qci Qag Qaw Qan Qah Qex QhB QQ Qai Qaf Qaq QJ Qcw QSv QN QG Qae QhX QmK QhW Qad Qh9 Qaz QaJ Qby.
Import asm.
Import Qa2 Qpy Qa7 Qaf QY Qah QG.
Import Qag ProtectedGlobal.
Import QMs QaM QKr Qaq Qa9 Qae2 Qx1.
Import Qat Qae QeO QaB Qc7 QT QU Qgo QQ QO5 Qac QgY Qkt QJ Qab QN QaT Q4W Qad Qhl Qbh QaJ Qap QUw.
Import Parameters SourceSemantics.
Import QN QT QnC QaJ Qat Qa9 QaT Qae Qad QUw Qgo Q4W QgY Qbh Qby.
Import extra.
Import QaQ QiF Qef Qnj Qai Qha QgV QY Qkb QiP Qbj QaT Qan Qac.
Import QSv Qbh Qby QgY Qgo Q4W.
Import QN QT Qad Qae QaB Qag Qaf QG Qaw QQ QJ QaM Qab QU QS3 QbF.
Import option.
Import ProtectedGlobal QaH.
Import Qad QN QU QQ QT QJ.
Import alist.
Import panProps.
Import QgM QaM Qwt QG Qah Qaw.
Import QhB.
Import Qaf ProtectedGlobal.
Import Qag Qci Qaq QY Qan Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qae Qad Qbe QU Qap Qa7 QN QT QnC QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QaH.
Import Qba.
Import Qby.
Import QaJ Qbh QV0.
Import Qg2 Qmv Qjy Qqb.
Import QEx Qj5 QaP QR7.
Import Qbp Qai.
Import Qwz QiK Qil QjF.
Import QbCW Q1E Qaz QfW Ql5 QXc.
Import SiteTracker.
Import Qae.
Import QaQ.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qad Qbu QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ QaB.
Import Qex Qci QPP QG QQh Qow Qaq Quj QbX QCu Qcs QtL QVW QY Qa3 Qab.
Import Qag Qkz.
Import Qa9G QF7 Qa3C.
Import QBh Qcw.
Import Qaw Qah QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT QU Qap QQ Qa7 Qgp Qvj Qbe Qa2 Qarr QJ Qaf Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN Qot.
Import QG Qgk QaH Qaf QY Qa3 QaP Qab QaB.
Import Qac FrameIterationWork.
Import Qbp QaX Qcs Qef Qag Qai.
Import Q1E Qah Qaw QbCq QbCu QbCt QfW Qaq QbCW QbCl.
Import ProtectedGlobal.
Import QT QN QJ Qap QU QQ QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb QBh Qbu QaJ Qbh Qaz Qbe.
Import list.
Import QbDp QXc Qbu QBh QdH QoT.
Import QmZ.
Import QkO Qf0.
Import QIY.
Import Q4G QT QN QU QQ Qa7 Qap.
Import ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw QeG Qww Qa2 Qa3.
Import ProtectedGlobal.
Import QaH Qaf QG Qah Qaq QP5 QnC.
Import Qbu QiN Qac QgY Qbh Qa9 QE1.
Import QtL FrameIterationWork.
Import QJ Qag Qby QiF Qbe QgI QaQ QT QN QU QkO QbX QtK QmZ Qap Qa7.
Import MessageFields.
Import QIY QQ Qad Qex QUw Qgo Qab QaJ Qat QaT Qae Qec.
Open Scope N_scope.
Import QS3 Qjr QbF.
Local Opaque Yi guestAst evaluate.
  Theorem YffC input ctxt s0 k en last lower bs pl rows n bo arr tx log builder msg fence first buf rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yak en bs pl rows n bo arr tx log builder msg fence first ->Yb0 en bs tx ->Ygz en tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yak last bs pl rows n bo arr tx log builder msg fence first/\Ygz last tx buf/\Yb0 last bs tx.
Proof.
intros D start At U P G Idx Cache Bbuf Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(indexed_witness_nibble_order input ctxt s0 k en D At)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yie after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgZ en).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y6N en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yao _ _ OK(_,en)C Check _ _ Run). }
split.
- apply(Y6y en last bs pl rows n bo arr tx log builder msg fence first hp next G Hp H Align Span);try assumption;apply Gl;unfold Yys;cbn[List.map List.In];tauto.
- split;[exact(Ydc0 en last hp next bs tx buf Cache Hp H(proj1 Span)ltac:(lia)Bbuf ltac:(lia)Dom Byte Old)|exact(Ydc2 en last bs pl rows n bo arr tx log builder msg fence first hp next G Idx Hp H(proj1 Span)Dom Byte Old)].
Qed.
  Theorem YffD input ctxt s0 k st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R st ->Yb0 st bs tx ->Ygz st tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->R last/\Ygz last tx buf/\Yb0 last bs tx.
Proof.
intros D start At0 U P R Tables Idx Cache Low Floor Addr High Fit Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At0)as Ms.
destruct(YqK _ _ st last target rv(reached_root block_lookup_tail st)(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[eapply Ycu;[exact Eq|exact Tables]|exact(conj(Yj5 st last _ _ Eq Cache)(Yek st last _ _ Eq Idx))].
- pose proof(Ycu st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(YdaK en fin bs pl rows n bo arr tx log builder msg fence first target v Re(Yov st en bs Entry(proj2 Idx))High Fit Me Key Mark)as(Rf&Bf).
pose proof(Ydbz en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y6S st en tx Entry(proj1 Idx))Me Mark)as Af.
pose proof(YdaJ en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(Yj5 st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as End.
destruct(YffC input ctxt s0 k before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D(QY.reached_trans _ _ _ _ _ _ At0 AtW)U P(Ycu fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(Yek fin before _ _ Next(conj Af Bf))(Yj5 fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw&Cw&Iw).
split;[eapply Ycu;[exact Exit|exact Rw]|exact(conj(Yj5 done_ last _ _ Exit Cw)(Yek done_ last _ _ Exit Iw))].
Qed.
Import QeO QO5.
  Theorem YffE input ctxt s0 k ex result rv target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account_optional)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock result ->w2n YG<=w2n bs ->let buf:=YE bs in Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx buf ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_get_account_optional,ex)=(Some(panSem.Return rv),result) ->Yak result bs pl rows n bo arr tx log builder msg fence first/\Ygz result tx buf/\Yb0 result bs tx.
Proof.
intros D start At U P Time Floor buf Tables C(A&B)Order Addr High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Run as Run1;rewrite(proj1 installed_account_marks)in Run1.
destruct(YaG(Yep 8 "addr")_ ex result rv eq_refl Run1)as(after&Mark&Tail).
assert(AtA:reached QG.entry_call start(Yoe(Yh guestFn_get_account_optional))after).
{ eapply reached_child;[exact At|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
assert(After:reached(Yh guestFn_get_account_optional)ex(Yoe(Yh guestFn_get_account_optional))after).
{ eapply reached_child;[exact(reached_root _ _)|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
set(mark:=ex).
assert(Entry:Yj mark=Yj ex)by reflexivity.
assert(Ca:Ygz after tx buf).
{ exact(Y6R mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32)"addr" target Tables C(or_introl eq_refl)eq_refl Me Addr Mark). }
assert(Ex:mapped ex)by exact Me.
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
destruct(YdaL mark after bs pl rows n bo arr tx log builder msg fence first target(Ycu ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y6S ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra&Aa).
pose proof(Ydar mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycu ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Yov ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycu;[exact Hit|exact Ra]|exact(conj(Yj5 after result _ _ Hit Ca)(Yek after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycu after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(YdaL m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y6S after m tx Fm Aa)High Fit M2 K2 Write)as(Rz&Az).
pose proof(Y6R m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yj5 after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ydar m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(Yov after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
pose proof(Ya7 _ _ _ _ _ _ _ _ Where Run Read)as Ck.
assert(TimeIn:lower<=clock last)by lia.
destruct(YffD input ctxt s0 k z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D(QY.reached_trans _ _ _ _ _ _ At Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read TimeIn)as(Rf&Cf&Ifin).
split;[eapply Ycu;[exact Final|exact Rf]|exact(conj(Yj5 last result _ _ Final Cf)(Yek last result _ _ Final Ifin))].
Qed.
Import Qby Qbh Q8X QajW.
  Theorem YffF input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->w2n YG<=w2n bs ->let buf:=YE bs in Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->Yb0 s bs tx ->Yaj bs tx ->Ya s(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->Yak t bs pl rows n bo arr tx log builder msg fence first/\Ygz t tx buf/\Yb0 t bs tx.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr High Fit Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Ygz u tx buf/\Yb0 u bs tx).
change(R t).
refine(YMw input ctxt s0 k(Yh guestFn_get_account)s s t ret R D At(reached_root _ _)(conj Tables(conj C Idx))_ _ _ _ Run).
- intros u v E(Ru&Cu&Iu);split;[exact(Ycu u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)|split;[exact(Yj5 u v _ _ E Cu)|exact(Yek u v _ _ E Iu)]].
- intros u(Ru&_&_).
pose proof Ru as(hp&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru&Cu&Iu)HF.
pose proof Ru as(h0&old&fresh&warm&H0&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold Yn in H0,Hb;rewrite Hb in H0;injection H0 as<-.
split;[exact(YIP u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+exact(YdaN u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia) (table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+exact(Ydc2 u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF)) (table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha)).
- intros en last v Reach _ AddrP(Re&Ce&Ie)OptRun.
pose proof(Ya7 _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
exact(YffE input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At Reach)U P ltac:(lia)Sponge Re Ce Ie Order(AddrP target Addr)High Fit OptRun).
Qed.
End QbIO.
Module QbIP.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT Qag QaW Qa6 Qbd Qeh Qaf QJ QN QG QnI.
Import Base Classical.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QN QT QaQ QiF Qef QJ Qaf Qnj QG Qha QgV QY Qkb Qab.
Import alignment.
Import QiP.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal.
Import Qa6 QY QaX QaT QG Qdf Qbd QaW Qcd.
Open Scope N_scope.
Local Fixpoint preceding_calls(p:prog 64):list funname:=if Yeg p then[]else match p with|panLang.Seq a b|panLang.If _ a b=>preceding_calls a++preceding_calls b|panLang.While _ b|panLang.Dec _ _ _ b=>preceding_calls b|panLang.DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b|panLang.Call _ f _=>[f] |_=>[]end.
Local Fixpoint preceding_functions fuel seen pending:=match fuel,pending with|S k,f::tail=>if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail else preceding_functions k(f::seen)(preceding_calls(body_named f)++tail) |_,_=>seen end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000[](preceding_calls QG.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition YffG(p:prog 64):bool:=match p with panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "get_account")|_=>false end.
Local Example ext_after_initialization:forallb(cut_entry Yeg YffG before_name)(functions guestAst)=true/\ YfA Yeg YffG before_name QG.entry_call=true/\ YfA Yeg YffG before_name(Yh guestFn_ext_code_of)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque functions keeps_key Qag.entry_ok forallb.
Local Opaque evaluate guestAst Yi.
  Theorem YON input ctxt s0 k s p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)s ->reached(Yh guestFn_ext_code_of)s p u ->installed_key_address u.
Proof.
intros D start Site Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ext_after_initialization as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs&B&P).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
exists bs;split;[rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|rewrite(proj2(Yaf _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End QbIP.
Module QV9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qad Qab QU Qaa QZ QiP QhA.
Import lemmas.
Import Qbj QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qak Qac QbX Qbe Qaz QgY QaJ Qhl Qat.
Import Qa9 Qul Qas.
Import Base.
Import words alignment.
Import panSem.
Import QaJ Qat QaT Qad.
Import SourceSemantics Parameters.
Import Qan Qah QQ Qai QJ QaJ QN QG Qad.
Import SourceSemantics.
Import Qai.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QQ QY Qhy QaX Qad Qah QaT QG QZ QU Qaa Qac Qak QhI Qan QaB QbY Qab Qaz Qat QfS Qa9 QaJ Qby.
Import Ast HostMemory.
Import QaB QT QU Qan Qah QQ Qac QgY Qab QJ QY QaJ QN QG Qby Qad Qak.
Import asm.
Import Qjf Qc9 Qa2 Qpy Qa7 Qbr Qak QY Qco Qah QG.
Import ProtectedGlobal.
Import QdE QMs QaM QKr Qae2.
Import QZ Qaa Qat QaB QT QU QQ Qac QJ Qab QN QaT Qad Qa9 Qhl.
Import Qbv Qba Qbj Qap QaJ Qaz Qx1 Qul QgY Qec Qf8.
Import Parameters SourceSemantics.
Import QN QT QnC Qaa QZ QaJ Qat Qa9 QaT Qad QgY Qby.
Import extra.
Import QaQ Qaa QiF Qef Qnj Qai Qha QgV QY Qkb QiP Qbj QaT QZ Qan Qac QaYQ.
Import Qby.
Import QaJ Qx1 Qul QgY Qec QN QT Qad Qak QaB QG QQ QJ QaM Qab QU QbF.
Import option.
Import ProtectedGlobal QaH.
Import Qad QN QU QQ QT QJ.
Import alist.
Import panProps.
Import QgM QaM Qwt QG Qah.
Import ProtectedGlobal.
Import QY Qan Qak Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qad Qbe QU Qap QZ Qa7 Qaa QN QT QnC QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QaH.
Import Qba.
Import Qfa.
Import Qby.
Import QaJ QV0.
Import Qg2 Qmv Qjy Qqb.
Import QrX.
Import QEx Qj5 QaP QR7.
Import Qbp Qai.
Import QdE Qwz QiK Qil QjF.
Import QoL.
Import QbCW Q1E Qaz QfW Ql5 QXc.
Import SiteTracker.
Import QaQ.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qad Qbu QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ QaB.
Import QPP QG QQh Qow Quj QbX Qak QCu Qcs QtL QVW QY Qa3 Qab.
Import QaV Qkz.
Import Qbo Qa9G QF7 Qa3C.
Import Qkq QBh QtB.
Import Qah QPT Qfx Qgu.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT QU Qaa QZ Qap QQ Qbv Qa7 Qgp Qvj Qbe Qa2 Qarr QJ Qac Qco Qbr Qjf Qc9.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN Qot.
Import QG QZ Qgk QaH QY Qa3 QaP Qab QaB Qak.
Import Qfx Qac FrameIterationWork Qfa.
Import Qbp QaX Qcs Qef Qai.
Import Q1E Qah QbCq QbCu QbCt QfW QaV QbCW QbCl.
Import ProtectedGlobal.
Import QT QN QJ Qap Qaa QU QdE QQ QbD0 Qqf QbD6 Qjy Qbr Qc9 Qco Qjf Qarr Qbv Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb QBh Qbu QaJ Qaz Qbe.
Import list.
Import QbDp QXc Qbu QBh QdH QoT.
Import QmZ.
Import Qjf QkO Qf0.
Import QIY.
Import Q4G QT QN QU QZ QQ Qa7 Qap Qaa.
Import ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw QeG Qww.
Import QP5 QnC.
Import QiN.
Import QE1 QtL.
Import QiF QgI.
Import QaQ QYL Qbe Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu Qgu Qfx Qfa.
Import QfF Qg2 Qil QiK Qar5.
Import QiB QaV Qdx Qbo QjF QBh Qj5 Qdc.
Import ProtectedGlobal.
Import Qak Qhy QaX Qac QhI QbY QfS Qa9 Qba Qx1 Qjf Qc9 Qa2 Qpy Qbv Qco QMs.
Import QKr.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QY QK4 QCO.
Import QU QkO QbX QtK QmZ Qap.
Import MessageFields Qaa.
Import QIY.
Import QZ Qab.
Import Qah QG Qbr Qa7 Qan Qai QT QaM QbM QQ QSF QN QJ.
Import Qkq Qbp Qad QoL QaT Qat QCk Qaz Qf8 QRH Qhl QkZ QR6 Qkc QtB QdE QrX QkB Qbj Qc0 QoG QgY.
Import QaJ Qul Qec Qjr QbF Qby QaB.
Import QiD QbIN QbIO QbIP.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem YffH input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first ex ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->rj_inv o ev rec tail l bs tx msg fence first ef.
Proof.
intros D start At U P Time Sponge N Ix RM C Idx Order Addr High Fit Run.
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
pose proof(Ykm ex en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:Yb0 en bs tx)by exact(Yek ex en _ _ eq_refl Idx).
assert(Key:Yet en bs tx target)by(left;exact(conj High Fit)).
destruct(Ygo en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YQF input ctxt s0 k en z v1 lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)N Ien RMen Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
destruct(YffF input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yj5 ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(Ykm z u1 o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)as I1.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Ygz u1 tx(YE bs))by exact(Yj5 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Ykm last1 ef o root stack ev rec tail l bs tx msg fence first N Ft1).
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
pose proof(Ykm u1 en2 o root stack ev rec tail l bs tx msg fence first N eq_refl I1)as Ien2.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Ygz en2 tx(YE bs))by exact(Yj5 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YffB en2 z2 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first v2 N Ien2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Iz2.
apply(Ykm last2 last1 o root stack ev rec tail l bs tx msg fence first N Ft2).
assert(Ck:Yeo(effect_function YcN 1)(panLang.Return(panLang.Var Local(strlit "c")))=true)by(vm_compute;reflexivity).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
exact(YuY u2 last2 o root stack ev rec tail l bs tx msg fence first _ 1 _ Ck(path_mapped _ _ _ _ Mx Next2)N(Ykm z2 u2 o root stack ev rec tail l bs tx msg fence first N eq_refl Iz2)Tail2 Logic.I).
Qed.
Import QRH QkZ.
Local Opaque Yi guestAst evaluate.
  Theorem YffI {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first buf r addr ret:YH ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yo r) ->Yl s msg 152=Word(Yo r) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Ygz t tx buf.
Proof.
intros Fr RM C M Ev S168 S152 Addr Run.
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
pose proof(YdaI en fin bs pl rows n bo arr tx log builder msg fence first buf warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(Yx2 s en _ _ C eq_refl eq_refl eq_refl eq_refl)(or_introl eq_refl)eq_refl S152 M eq_refl eq_refl eq_refl SetCall)as Cf.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
exact(Yj5 fin t _ _ FrT Cf).
Qed.
  Theorem YffJ {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first buf r addr c ret:YH ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yo r) ->Yl s msg 152=Word(Yo r) ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Ygz t tx buf.
Proof.
intros Fr RM C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If YJB YZN panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaG(panLang.If YJB YZN panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(Yj5 u t _ _ EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YJB eval]in Guard;unfold Ya in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydh s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YffI en fin ev bs pl rows n bo arr tx log builder msg fence first buf r addr rv Fr(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(Yx2 s en _ _ C eq_refl eq_refl eq_refl eq_refl)M Ev S168 S152 eq_refl WCall)as Cf.
exact(Yj5 fin u _ _ Inner Cf).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact C.
Qed.
  Lemma YffK {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c buf:mapped s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ygz s tx buf ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(YxC,s)=(None,t) ->Ygz t tx buf.
Proof.
intros M(N&Ix&LF&LH)C Addr Cw E.
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyC s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
destruct(Ydh s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,Cw;rewrite Addr,Cw in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YffJ en z ev bs pl rows n bo arr tx log builder msg fence first buf a(ev+n2w 240)%w c rv Fr(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(Yx2 s en _ _ C eq_refl eq_refl eq_refl eq_refl)M Act S168 S152 eq_refl eq_refl Body)as Cz.
exact(Yj5 z t _ _ Ft Cz).
Qed.
  Theorem YffL input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true ->Yeo(effect_function YcN 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->Yaj bs tx ->reached QG.entry_call start fb h ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yfel _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&R1&F1)];[exact Done|apply(Ykm l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(Yfem _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&A2&_&R2&F2);apply(Ykm l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(Yfen _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&Loc3&R3&F3)];[exact Done|apply(Ykm l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YuY u3 l3 h root stack ev rec tail l bs tx msg fence first chg 2 _ Cc M3 N I3 E Lf). }
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
destruct(Yfeo u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
pose proof(YffK u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(YE bs)M4(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Ykm last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(Ykm u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YffH input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D(QY.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5) (Yj5 u5 en _ _ eq_refl Cache5)(Yek u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YuY u6 last h root stack ev rec tail l bs tx msg fence first T 3 r Ct(path_mapped _ _ _ _ Ms Next)N(Ykm z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.
Definition size_tail:prog 64:=match site[nested;nested;nested;right_seq;right_seq](Yh guestFn_op_extcodesize)with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YAy:prog 64:=match site[nested;nested;nested](Yh guestFn_op_extcodesize)with panLang.Seq p _=>p|_=>panLang.Skip end.
Example op_extcodesize_shape:Yh guestFn_op_extcodesize=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq YAy(panLang.Seq YxC(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]size_tail))))).
Proof. reflexivity. Qed.
Example size_checks:Yeo(effect_function YcN 3)size_tail=true/\Yeo(effect_function YcN 2)YAy=true/\ keeps_local(strlit "addr")YAy=true/\keeps_local(strlit "c")YAy=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem YffM input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yaj bs tx ->reached QG.entry_call start(Yh guestFn_op_extcodesize)h ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_op_extcodesize,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Order.
destruct size_checks as(Ct&Cc&Ka&Kc).
exact(YffL input ctxt s0 k _ YAy size_tail h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape Ct Cc Ka Kc Order).
Qed.
    End QV9.
Module QbIQ.
Import asm.
Import Qad Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import QY QG.
Import SourceSemantics.
Import Qkc Qbu Qap Qba Qan QaU.
Local Opaque evaluate guestAst Yi.
Import QiD QiZ Qar Qqq Qab.
Import extra.
Import QbHT Qajf QV9 QbD.
Theorem YffN input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->YZ en ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->Ya en(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->YZ z/\(Yad en ev ->Yad z ev) /\exists aa ak,Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena(N&J&LF&Ix&Handles)Key Hi Fit Run.
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
assert(Setup:Ygs en ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(Yft en ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp&top&_&_&_&_&_&_&_&T&Fp&_&Le&_).
rewrite T in Top;injection Top as<-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Ix as(R&Cache&Ac&Bl).
pose proof(YaP _ _ _ _ Site)as Ck;rewrite Run in Ck.
pose proof(YffH input ctxt s0 k en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first target D(reached_trans _ _ _ _ _ _ Sys Site)U P(N.le_trans _ _ _ Time Ck)Sponge N J R Cache(conj Ac Bl)Order Key Hi Fit Run)as Jz.
pose proof(YdcD input ctxt s0 k sys en z lower target v bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Sponge R Bl Ac Cache Order Key Hi Fit Run)as Iz.
destruct(YfdY input ctxt s0 k sys en en z target v ev rec ev lower bs pl rows n bo arr tx log builder msg fence first D Sys Site(reached_root _ _)U P Time Sponge Ix Order Key(or_introl(conj Hi Fit))Fr Fr(N.le_refl _)Setup Handles Run)as((Az&_&St&_&aa&ak&Lz) &Hz&Buf).
split;[exact Az|split;[exact Buf|]].
exists aa,ak;exact(conj N(conj Jz(conj(conj St Lz)(conj Iz Hz)))).
Qed.
Theorem YffO input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->YZ en ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->Ya en(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->exists aa ak,Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Hi Fit Run.
exact(proj2(proj2(YffN input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run))).
Qed.
End QbIQ.
Module QbIR.
Import asm.
Import Qad Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import QQ QY QG.
Import SourceSemantics.
Import QbFs Qjr Qkc Qbu QtB Qkq QaV Qap QdE QrX Qf8 Qba Qan Qah Qac.
Local Opaque evaluate guestAst Yi.
Import QiD QiZ Qab.
Import extra.
Import Qfa.
Import QXh QbIM QbFs QoG Qbo Qc0 Qgu Qfx Qaw Qec QbF Qjr.
Lemma YffP {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first:Yj y=Yj x -> (exists a b,Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x) ->exists a b,Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Frame(a&b&B);exists a,b;exact(Ygj o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame B).
Qed.
Lemma YOx {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b stmt fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->evaluate(stmt,x)=(r,y) ->YaX r ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Check M(N&J&LF&LH)Run Good.
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
split;[exact N|split;[exact(YuY x y o root stack ev rec tail l bs tx msg fence first stmt fuel r Check M N J Run Good)|split]].
- exact(YtG stmt x y ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b Check M Fr LF Run Good).
- exact(proj2(Ysa stmt x y ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Check M Fr(conj(proj1 LF)LH)Run Good)).
Qed.
Import QbIQ.
Definition Yxh(ext:bool):=if ext then strlit "ext_code_of" else strlit "get_account".
Definition YCV(ext:bool):=Yh(if ext then guestFn_ext_code_of else guestFn_get_account).
Definition YRe(ext:bool):=if ext then Comb[One;One]else One.
Theorem YffQ input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YRe ext)(Yxh ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true -> (Yeo(effect_function YcN 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->exists aa ak,Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yff1 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Done&_)|(u1&l1&_&S1&M1&B1&_&_&_&R1&F1)];[exists a,b;exact Done|apply(YffP h l1 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F1)].
destruct(Yfem _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&A2&_&R2&F2);apply(YffP h l2 l1 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F2).
destruct(Yff2 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(Done&_)|(u3&l3&c&S3&M3&B3&_&_&Loc3&R3&F3)];[exists a,b;exact Done|apply(YffP h l3 l2 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exists a,b;exact(YOx h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b chg 2 _ Cc M3 B3 E Lf). }
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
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
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&_&aa&ak&B5).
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
apply(YffP h last l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first Ft).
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
assert(Post:exists a1 b1,Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 z).
{ destruct ext.
- exact(YffO input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body).
- assert(Key:Yet en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
destruct Ben as(_&_& (_&Len) &Hen).
destruct(YfZf input ctxt s0 k sys en z(ev+n2w 240)%w v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Site U P Time Sponge Order Hen Kaddr Key Fr Len Spen ltac:(pose proof(YaK _ _ _ N)as((_&Gap&_) &_);lia)Body)as(Hz&Lz).
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1 Len)Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exists aa,ak;exact(conj N(conj Iz(conj(conj(proj1(proj1(proj1 Iz)))Lz)Hz))). }
destruct Post as(a1&b1&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exists a1,b1;exact(YOx h u6 last root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 T 3 r Ct(path_mapped _ _ _ _ Ms Next)(Ygj h z u6 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl Bz)Tail Lf).
Qed.
End QbIR.
Module QbIS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import QQ.
Import SourceSemantics.
Import Qbu QaV Qap QZ.
Local Opaque evaluate guestAst Yi.
Import QiD QiZ Qab.
Import extra.
Import QXh QbF.
Import Qbf QbD.
Definition copy_bindings(q:prog 64):prog 64:= (panLang.DecCall(strlit "av") (Comb[One;One;One;One]) (strlit "stack_pop") [] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked") [(panLang.Var Local(strlit "av"))] (panLang.DecCall(strlit "mstart") (Comb[One;One;One;One]) (strlit "stack_pop") [] (panLang.DecCall(strlit "cstart") (Comb[One;One;One;One]) (strlit "stack_pop") [] (panLang.DecCall(strlit "size") (Comb[One;One;One;One]) (strlit "stack_pop") [] (panLang.DecCall(strlit "n")One(strlit "sat_word") [(panLang.Var Local(strlit "size"))] (panLang.DecCall(strlit "w")One(strlit "words_of") [(panLang.Var Local(strlit "n"))] (panLang.DecCall(strlit "x") (Comb[One;One]) (strlit "extend_memory_cost1") [(panLang.Var Local(strlit "mstart")); (panLang.Var Local(strlit "size"))] (panLang.DecCall(strlit "acc")One(strlit "access_gas_cost") [(panLang.Var Local(strlit "addr"))] (panLang.DecCall(strlit "cost")One(strlit "add_sat") [(Op asm.Add[(panLang.Var Local(strlit "acc")); (panLang.Const(n2w 100)); (Panop panLang.Mul[(panLang.Const(n2w 3)); (panLang.Var Local(strlit "w"))])]); (RField 0(panLang.Var Local(strlit "x")))]q)))))))))).
Import QZW.
Lemma YC7 {F}(x y z:state 64 F)ev:meter_cells x y ev ->meter_cells y z ev ->meter_cells x z ev.
Proof. intros A B i I;exact(eq_trans(B i I)(A i I)). Qed.
Import QMm.
Lemma YPy {F}(s t u:state 64 F):YlR s t ->YlR t u ->YlR s u.
Proof.
intros(G&D&B&W)(G' &D' &B' &W').
refine(conj(eq_trans G' G)(conj(eq_trans D' D)(conj(eq_trans B' B)_))).
intros a I;exact(eq_trans(W' a I)(W a I)).
Qed.
Theorem YffR {F}(h t:state 64 F)q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:mapped h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->evaluate(copy_bindings q,h)=(r,t) ->Yah r ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(meter_cells h t ev/\YlR h t) /\Yad t ev \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yad u ev/\Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\(meter_cells h u ev/\YlR h u) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Ms Buf0 Bh Run Good.
set(Post:=fun t:state 64 F=>Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(meter_cells h t ev/\YlR h t) /\Yad t ev \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yad u ev/\Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\(meter_cells h u ev/\YlR h u) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\ evaluate(q,u)=(r,last) /\Yj t=Yj last).
change(Post t).
assert(Back:forall x y,Yj y=Yj x ->Post x ->Post y).
{ intros x y Frame[(Fin& (K&H) &Bt)|(u&last&c&A&M&Buf&I&K&D&C&E&Eq)].
- left;split;[exact(Ygj h x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame Fin)|].
split;[|change(Yad(Yj y)ev);rewrite Frame;exact Bt].
split;[|exact(Yfey h x y Frame H)].
intros i Off;unfold Yl;rewrite(f_equal(@memory 64 _)Frame:memory y=memory x);exact(K i Off).
- right;exists u,last,c;exact(conj A(conj M(conj Buf(conj I(conj K(conj D(conj C(conj E(eq_trans Frame Eq))))))))). }
assert(P0:YlR h h)by(repeat split;intros;reflexivity).
assert(G0:meter_cells h h ev)by(intros i I;reflexivity).
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(Yff1 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Done& (K&H) &Bt)|(u1&l1&v1&S1&M1&B1& (K1&H1) &Keep1&L1&R1&F1)];[left;exact(conj Done(conj(conj(YC7 h h _ ev G0 K)(YPy h h _ P0 H))(Bt Buf0)))|].
apply(Back _ _ F1).
pose proof(YC7 h h u1 ev G0 K1)as G1.
pose proof(YPy h h u1 P0 H1)as P1.
pose proof(Keep1 Buf0)as Buf1.
destruct(Yff4 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (K2&H2) &Keep2&A2&_&R2&F2).
apply(Back _ _ F2).
pose proof(YC7 h u1 u2 ev G1 K2)as G2.
pose proof(YPy h u1 u2 P1 H2)as P2.
pose proof(Keep2 Buf1)as Buf2.
destruct(Yff1 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S2 B2 R2 Good)as[(Done& (K&H) &Bt)|(u3&l3&v3&S3&M3&B3& (K3&H3) &Keep3&L3&R3&F3)];[left;exact(conj Done(conj(conj(YC7 h u2 _ ev G2 K)(YPy h u2 _ P2 H))(Bt Buf2)))|].
apply(Back _ _ F3).
pose proof(YC7 h u2 u3 ev G2 K3)as G3.
pose proof(YPy h u2 u3 P2 H3)as P3.
pose proof(Keep3 Buf2)as Buf3.
destruct(Yff1 _ h u3 l3 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S3 B3 R3 Good)as[(Done& (K&H) &Bt)|(u4&l4&v4&S4&M4&B4& (K4&H4) &Keep4&L4&R4&F4)];[left;exact(conj Done(conj(conj(YC7 h u3 _ ev G3 K)(YPy h u3 _ P3 H))(Bt Buf3)))|].
apply(Back _ _ F4).
pose proof(YC7 h u3 u4 ev G3 K4)as G4.
pose proof(YPy h u3 u4 P3 H4)as P4.
pose proof(Keep4 Buf3)as Buf4.
destruct(Yff1 _ h u4 l4 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S4 B4 R4 Good)as[(Done& (K&H) &Bt)|(u5&l5&v5&S5&M5&B5& (K5&H5) &Keep5&L5&R5&F5)];[left;exact(conj Done(conj(conj(YC7 h u4 _ ev G4 K)(YPy h u4 _ P4 H))(Bt Buf4)))|].
apply(Back _ _ F5).
pose proof(YC7 h u4 u5 ev G4 K5)as G5.
pose proof(YPy h u4 u5 P4 H5)as P5.
pose proof(Keep5 Buf4)as Buf5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(Yff3 _ h u5 l5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "sat_word")_ _ r Ar6 Ms S5 B5 R5 Good)as[(Done& (K&H) &Bt)|(u6&l6&v6&S6&M6&B6& (K6&H6) &Keep6&L6&R6&F6)];[left;exact(conj Done(conj(conj(YC7 h u5 _ ev G5 K)(YPy h u5 _ P5 H))(Bt Buf5)))|].
apply(Back _ _ F6).
pose proof(YC7 h u5 u6 ev G5 K6)as G6.
pose proof(YPy h u5 u6 P5 H6)as P6.
pose proof(Keep6 Buf5)as Buf6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(Yff3 _ h u6 l6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "words_of")_ _ r Ar7 Ms S6 B6 R6 Good)as[(Done& (K&H) &Bt)|(u7&l7&v7&S7&M7&B7& (K7&H7) &Keep7&L7&R7&F7)];[left;exact(conj Done(conj(conj(YC7 h u6 _ ev G6 K)(YPy h u6 _ P6 H))(Bt Buf6)))|].
apply(Back _ _ F7).
pose proof(YC7 h u6 u7 ev G6 K7)as G7.
pose proof(YPy h u6 u7 P6 H7)as P7.
pose proof(Keep7 Buf6)as Buf7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(Yff3 _ h u7 l7 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "extend_memory_cost1")_ _ r Ar8 Ms S7 B7 R7 Good)as[(Done& (K&H) &Bt)|(u8&l8&v8&S8&M8&B8& (K8&H8) &Keep8&L8&R8&F8)];[left;exact(conj Done(conj(conj(YC7 h u7 _ ev G7 K)(YPy h u7 _ P7 H))(Bt Buf7)))|].
apply(Back _ _ F8).
pose proof(YC7 h u7 u8 ev G7 K8)as G8.
pose proof(YPy h u7 u8 P7 H8)as P8.
pose proof(Keep8 Buf7)as Buf8.
destruct(Yff2 _ h u8 l8 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S8 B8 R8 Good)as[(Done& (K&H) &Bt)|(u9&l9&v9&S9&M9&B9& (K9&H9) &Keep9&L9&R9&F9)];[left;exact(conj Done(conj(conj(YC7 h u8 _ ev G8 K)(YPy h u8 _ P8 H))(Bt Buf8)))|].
apply(Back _ _ F9).
pose proof(YC7 h u8 u9 ev G8 K9)as G9.
pose proof(YPy h u8 u9 P8 H9)as P9.
pose proof(Keep9 Buf8)as Buf9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(Yff3 _ h u9 l9 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "add_sat")_ _ r Ar10 Ms S9 B9 R9 Good)as[(Done& (K&H) &Bt)|(u10&l10&v10&S10&M10&B10& (K10&H10) &Keep10&L10&R10&F10)];[left;exact(conj Done(conj(conj(YC7 h u9 _ ev G9 K)(YPy h u9 _ P9 H))(Bt Buf9)))|].
apply(Back _ _ F10).
pose proof(YC7 h u9 u10 ev G9 K10)as G10.
pose proof(YPy h u9 u10 P9 H10)as P10.
pose proof(Keep10 Buf9)as Buf10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact Buf10|split;[exact B10|split;[exact(conj G10 P10)|]]]]].
split.
- unfold Ya in*.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold Ya;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End QbIS.
Module QbIT.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Qa1S.
Import backend_common.
Import Qax Qwf Qpy QvR.
Local Opaque Yi evaluate.
Import Qwx QZ QaG Qap Qaea Qss.
Local Opaque YVD.
Import QaeQ Qbf Qxj Qjy Qwy Qkr Qwx QdS QpM Qi9 Qaa.
Local Opaque Yi evaluate.
Import Qa2 QaV QbDX QbDY Qee Qarj.
  Theorem YffS {F}(s t:state 64 F)rv ev(base:word 64)a b c d h i j k:mapped s ->YH ev ->YF s ev ->FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->FLOOKUP(locals s)(strlit "start")=Some(YjS a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(YjS h i j k) ->YdU s ev ->evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->YdU t ev.
Proof.
intros M Fr Ev Bs Sa Sz(len&Len&Al)Run.
destruct(Yuu ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(YdI8 s t _ rv a b c d h i j k M Sa Sz Run)as(f&dl&mid&last&Mm&MG&Lmid&Tail&Mtl&Gtl&Bd&Ald&Cov).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
  destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&rt&val&z&u&Args&Look&Add&Tail2&Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as<-.
assert(FnA:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:Ya aen(strlit "a")base)by(unfold aen,Ya;cbn;reflexivity).
assert(Hb:Ya aen(strlit "b")f)by(unfold aen,Ya;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
  lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(YrT _ _ _ _ _ _ Tail2)as(vs2&pc2&ls2&sh2&v2&z2&Ar2&Lr2&Cr2&Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord Ykj))as[->|NE];[eexists;reflexivity|].
destruct(YdGo aen z base f val Ha Hb Add NE)as(sum& -> &_);eexists;reflexivity. }
destruct Vw as(tot& ->);injection Ar2 as<-.
assert(FnG:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=Yi)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_&&_)%bool in Lr2;[injection Lr2 as<- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(YdJ _(Yb3 5)_ add_read_only aen z _ ltac:(exact(proj1 Mm))Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
destruct(YKq gen z2 ev v2 EvG Cr2)as(Gz2&Mz2).
  destruct(YrT _ _ _ _ _ _ Tail3)as(vs3&pc3&ls3&sh3&v3&z3&Ar3&Lr3&Cr3&Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as<-.
assert(FnE:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_&&_)%bool in Lr3;[injection Lr3 as<- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(Ydm,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite<-Mgen;reflexivity| |];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(YI _ gen z2 _ Cr2(YI _ aen z _ Add Mm)).
assert(X:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn;reflexivity).
assert(E:YF een ev)by(unfold YF;now rewrite Ge).
destruct(YdI5 _ _ _ _ Tail4)as(Mt&Gt).
assert(L:Yl een ev 32=Word len)by(unfold Yl;rewrite Ne by auto;exact Len).
rewrite<-(n2w_w2n len)in L;rewrite<-(n2w_w2n dl)in X.
pose proof(expansion_result_length een z3 ev(w2n len)(w2n dl)v3 Me Fr E L X Cr3)as Result.
exists(n2w(w2n len+w2n dl));split.
- unfold Yl;rewrite Mtl,Elast;change(memory u(ev+n2w 32)%w=Word(n2w(w2n len+w2n dl)));rewrite Mt;exact Result.
- rewrite w2n_n2w;change(dimword 64)with 18446744073709551616.
pose proof(N.div_mod(w2n len+w2n dl)18446744073709551616 ltac:(discriminate))as Mod.
pose proof(N.div_mod(w2n len)32 ltac:(discriminate))as Ld;pose proof(N.div_mod(w2n dl)32 ltac:(discriminate))as Sd.
pose proof(N.div_mod((w2n len+w2n dl)mod 18446744073709551616)32 ltac:(discriminate))as Dm.
pose proof(N.mod_lt((w2n len+w2n dl)mod 18446744073709551616)32 ltac:(discriminate))as Range;lia.
Qed.
Lemma YffT {F}(s t:state 64 F)ev args p ls rt r:mapped s ->YH ev ->YF s ev ->YdU s ev ->QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yah r ->YdU t ev.
Proof.
intros M Fr Ev Len Enter Run Flow.
destruct(YfLY s args p ls rt M Enter)as(-> &base&a&b&c&d&h&i&j&k&Base&Start&Size).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YffS entry t rv ev base a b c d h i j k M Fr Ev Base Start Size Len Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
apply(Yty s t ev Len);rewrite(f_equal fst(YfLX entry t ex(proj1 M)Run):memory t=memory entry);reflexivity.
Qed.
End QbIT.
Module QbIU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfa Qgu QZ QT Qag QU Q28 Q20 QgH QeY Qb1 QwK QaF Qaa Qap QNX QNU QpL QL0 QNm Q1t QaV QaY Qbo QQ Qbe Qbc Qfx Qay QPk Qaj QN Qao Qkh QfP Qad.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YffU {F} stmt(s t:state 64 F)ev rec fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->Yl t ev 32=Yl s ev 32.
Proof.
intros Check M Fr Gap Live Run Flow.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:Yna ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:YvG s ev(ev+n2w 32)%w).
{ intros b c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base&h&cap&fp&top&B' &_&C' &_&_&_&L&_).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;right;lia. }
exact(Yf9U stmt s t ev rec fuel r _ Check M Fr Gap Live Apart Class Run Flow).
Qed.
Lemma YffV {F}(s t:state 64 F)ev rec op:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall z r,evaluate(dispatcher,Ya2 s op)=(r,z) ->Yah r ->YaE z ev rec/\Yl z ev 32=Yl s ev 32) ->evaluate(Yz,s)=(None,t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros Fetch M Fr Gap Action Call;set(en:=Ya2 s op)in*.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Before);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(proj1 Lz)as(E&C&Empty&_).
destruct(QfP.exception_table_frame entry u ev rec err v Mz Empty E C Fr Gap Arg Body)as(_&Keep).
rewrite<-Before;unfold Yl;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
apply Keep;split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;rewrite O in Eq.
+cbn in I;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
+rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YffW {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YaE s ev rec ->evaluate(YSY,s)=(r,t) ->Yah r ->Yl t ev 32=Yl s ev 32.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y7O,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBF s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\Yeh x u(w2n hp)(w2n nbytes) /\evaluate(YUk,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBE x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBG x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:YaE u ev rec).
{ apply(Ydzl s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yy)with scratchStart in Fit;lia]. }
assert(Flow:YaX r)by(destruct r;exact Good||exact Logic.I).
pose proof(YffU YUk u z ev rec 2 r immediate_tail_checked Mu Fr Gap Lu Tail Flow)as Keep.
unfold Yl in*;rewrite(f_equal fst(eq_trans End Last):memory t=memory z),Keep,Outside;[now rewrite Mem|right].
change(w2n Yy)with scratchStart in Fit.
destruct Fr as(Floor&Roof&_);change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YffX {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YaE s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->Yl t ev 32=Yl s ev 32.
Proof.
intros M Fr Low Gap Hp Hi Arg Size(Stack&Bank&Packet)Run Good;rewrite(YbVo s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YSY,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(YffU _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))E Good).
- pose proof(Y3a(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(YffU _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))E Logic.I)as Before.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yil s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yao _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(eq_trans(YffW u t ev rec hp nbytes r(YI _ _ _ _ E M)Fr Low Gap(eq_trans Ptr Hp)Hi A Size Lu Run Good)Before).
Qed.
Theorem YffY {F} b(s t:state 64 F)ev rec hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaE s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->Yl t ev 32=Yl s ev 32.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(YbuF b Range)as L.
unfold routed_leaf in L;destruct(Ygr _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yl2 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbuI b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybub b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
unfold Yl;rewrite(f_equal fst End:memory t=memory u).
exact(YffX en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G).
Qed.
End QbIU.
Module Qzk.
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
Import Qfa QbIT QbIU Qgu QZ QT QfQ QgH Qb1 QwK Qee QaF Qaa Qap QbD QaV Qx8 Qbo QQ QbDY Qmb QRJ QHV Qaeg Qbc Qfx Qay Qaq QbK Qaj QN Qao Qkh Qvx Qmc QfP QbD3 Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Definition Yiq {F}(x:state 64 F)ev rec:=YaE x ev rec/\YdU x ev.
Lemma YrJ {F}(x y:state 64 F)ev rec:Yx y=Yx x ->Yiq x ev rec ->Yiq y ev rec.
Proof.
intros D(W&L);split;[exact(YeG x y ev rec D W)|].
apply(Yty x y ev L);now rewrite(f_equal fst D:memory y=memory x).
Qed.
Lemma YffZ {F} stmt(origin:state 64 F)ev rec:mapped origin ->YH ev ->w2n rec+104<=w2n ev ->forall site f args,YcN f=true ->YJ site f args ->YcR stmt origin(fun z=>Yiq z ev rec)site f args.
Proof.
intros M Fr Gap site f args Check Here s p ls rt o u At(Live&L)Enter Body Good.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:Yna ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:YvG s ev(ev+n2w 32)%w).
{ intros b c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base&h&cap&fp&top&B' &_&C' &_&_&_&Side&_).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;right;lia. }
destruct(YD9 stmt origin ev rec _(memory s(ev+n2w 32)%w)M Fr Gap Class site f args Check Here s p ls rt o u At(conj Live(conj Apart eq_refl))Enter Body Good)as(Next&_&Keep).
exact(conj Next(Yty s u ev L Keep)).
Qed.
Lemma Yffa {F}(e y:state 64 F)ev rec o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->YZ e ->Yiq e ev rec ->evaluate(Yh guestFn_op_mload,e)=(o,y) ->YaX o ->Yiq y ev rec.
Proof.
intros M Fr Gap Buf Arena Live Run Flow.
refine(YfMC e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>YrJ x z ev rec E)_ _ _ Live Run Flow).
- intros root site Here;exact(YffZ root e ev rec M Fr Gap site(strlit "stack_pop")[]eq_refl Here).
- intros x args p ls rt o' u Mx(W&L)Bx Ax En Ru Fl.
split;[exact(proj1(YfLZ x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))|].
exact(YffT x u ev args p ls rt o' Mx Fr(proj1(proj1 W))L En Ru Fl).
- intros x o' z Mx(W&L)E Fl.
assert(Ch:Yeo(effect_function YcN 8)YfLc=true)by(vm_compute;reflexivity).
split;[exact(Y3a _ x z ev rec 8 _ Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(Yty x z ev L(YffU _ x z ev rec 8 _ Ch Mx Fr Gap W E Fl)).
Qed.
Theorem Yffb {F}(s t:state 64 F)ev rec(op:word 64)f body: (exists cost,Ygr op dispatcher=Some(cost,Some(Ykv f))) ->FLOOKUP Yi f=Some([],(body,One)) -> (forall o y,evaluate(body,set_locals FEMPTY(dec_clock(Ya2 s op)))=(o,y) ->YaX o ->Yiq y ev rec) ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->evaluate(Yz,s)=(None,t) ->Yiq t ev rec.
Proof.
intros(cost&R)Fn Keep Fetch M Fr Gap Live Call.
set(en:=Ya2 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Yiq z ev rec).
{ intros z r Run Good.
pose proof(Yx4 _ _ Fn)as Lookup.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(YAT en z _ _ _(fun x=>Yiq x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YrJ x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow||contradiction. }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Al);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(QfP.exception_table_frame entry u ev rec err v Mz Empty Ev Cur Fr Gap Arg Body)as(_&Kept).
apply(YrJ u t ev rec(f_equal(@Yx _)End));split.
+exact(YdzT entry u ev rec err v Mz Fr Gap Lz Arg Body).
+apply(Yty z u ev Al);apply Kept.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq.
*cbn in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
*rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yffc {F}(s t:state 64 F)ev rec:eval s Yar=Some(ValWord(n2w 81)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yad s ev ->YZ s ->Yiq s ev rec ->evaluate(Yz,s)=(None,t) ->Yiq t ev rec.
Proof.
intros Fetch M Fr Gap Buf Arena Live Call.
destruct YfMP as(Route&Fn).
apply(Yffb s t ev rec(n2w 81)_ _ Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(Yffa(set_locals FEMPTY(dec_clock(Ya2 s(n2w 81))))y ev rec o M Fr Gap Buf Arena Live Body Flow).
Qed.
Lemma Yffd {F}(e y:state 64 F)ev rec cur gas o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->Yiq e ev rec ->evaluate(YdIA,e)=(o,y) ->YaX o ->Yiq y ev rec.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfND e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>YrJ x z ev rec E)_ _ _ Live(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(YffZ root e ev rec M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx(W&Len)Bx Ax En Ru Fl.
split;[exact(proj1(YfLZ x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))|].
exact(YffT x u ev args p ls rt o' Mx Fr(proj1(proj1 W))Len En Ru Fl).
- intros x z Gl W Bx Sx Sz(_&Len).
exact(conj Sz(Yty x z ev Len(YfNH x z ev rec Fr Gap W Bx Sx 32 ltac:(lia)))).
Qed.
Theorem Yffe {F}(s t:state 64 F)ev rec cur gas:eval s Yar=Some(ValWord(n2w 83)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yad s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->Yiq s ev rec ->evaluate(Yz,s)=(None,t) ->Yiq t ev rec.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(Yffb s t ev rec(n2w 83)_ _(YfN7 false)(YfN8 false));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(Yffd(set_locals FEMPTY(dec_clock(Ya2 s(n2w 83))))y ev rec cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
Lemma Yfff {F}(e y:state 64 F)ev rec cur gas o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->Yiq e ev rec ->evaluate(wide_body,e)=(o,y) ->YaX o ->Yiq y ev rec.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfNU e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>YrJ x z ev rec E)_ _ _ Live(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(YffZ root e ev rec M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx(W&Len)Bx Ax En Ru Fl.
split;[exact(proj1(YfLZ x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))|].
exact(YffT x u ev args p ls rt o' Mx Fr(proj1(proj1 W))Len En Ru Fl).
- intros x z Gl W Bx Sx Sz(_&Len).
exact(conj Sz(Yty x z ev Len(YfNH x z ev rec Fr Gap W Bx Sx 32 ltac:(lia)))).
Qed.
Theorem Yffg {F}(s t:state 64 F)ev rec cur gas:eval s Yar=Some(ValWord(n2w 82)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yad s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->Yiq s ev rec ->evaluate(Yz,s)=(None,t) ->Yiq t ev rec.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(Yffb s t ev rec(n2w 82)_ _(YfN7 true)(YfN8 true));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(Yfff(set_locals FEMPTY(dec_clock(Ya2 s(n2w 82))))y ev rec cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
End Qzk.
Module QbIV.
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
Import Qzk QrV Q3J QOs QO8 QBV QT QU QfQ Qhh Qb1 Qi9 Qee QaF Qaa Qap QbD QbD7 QAb QaV Qbo QQ Qbc Qfx QdT QbD1 QbCw Qhq QfW Qac Qay QDZ Qaq QJ QbK Qaj Qgz QY QN QG Qao QdU QJU Qvx QHv Qak Qqb Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yffh {F}(start e y:state 64 F)(rev:bool)(ev rec:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,(f=strlit "stack_pop" \/f=strlit "charge_gas") ->YJ site f args ->YcR(output_body rev)e P site f args) -> (forall u z amount rv,reached QG.entry_call start Ydm u ->mapped u ->P u ->YaE u ev rec ->Yad u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydm,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,YfNd x z ev ->memory z(ev+n2w 64)%w=memory x(ev+n2w 64)%w ->P x ->P z) ->P e ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(output_body rev,e)=(o,y) ->YaX o ->P y.
Proof.
intros Cs Root M Fr Gap Same HS HE HK Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Ykx e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YFs e x z ev rec D Bx))).
assert(ObsOut:forall a,YPS ev rec a ->forall i,List.In i YT7 ->Ymy(w2n ev+i)8 a).
{ intros a([(off&L& ->)|Hi] &_)i I;unfold Ymy;cbn in I.
- left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
- right;repeat destruct I as[<-|I];try contradiction;lia. }
assert(KQ:forall x z,YfNd x z ev ->memory z(ev+n2w 64)%w=memory x(ev+n2w 64)%w ->Q x ->Q z).
{ intros x z K Gas(Px& (Bk&Bf&Ba)).
split;[exact(HK x z K Gas Px)|split;[split;[exact(YfNi x z ev rec Fr Gap K(proj1 Bk))|]|split;[exact(YfNj x z ev Fr K Bf)|exact(YfNk x z ev K Ba)]]].
intros a A;rewrite(proj2 K a(ObsOut a A));exact(proj2 Bk a A). }
refine(proj1(YCA(output_body rev)e Q T _(Yqm _ _ Q T YfNo _ M 5)M YfJC _(output_body rev)(out_bnd_checked rev)e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfNo in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfNp x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yli(output_body rev)e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YHu Look)as ->.
exact(Y8q(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(YfNp x z _ args p ls rt r(or_intror eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yli(output_body rev)e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YPi Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRb _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Ylq _(YkU 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px& (Bk&Bf&Ba))Body Fl.
destruct q;try discriminate Mark.
destruct(YfJF _ Mark)as(i&Off& ->).
destruct(YfJO e x z rev ev i _ r M Fr(proj1(proj1(proj1 Bk)))Off At Body)as(G&W).
apply(KQ x z);[| |exact(conj Px(conj Bk(conj Bf Ba)))].
2: { apply W;unfold Ymy;rewrite !Yq by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);destruct Off as[->|[->| ->]];lia. }
split;[exact G|intros a A;apply W].
assert(Ii:List.In i YT7)by(cbn;destruct Off as[->|[->| ->]];tauto).
rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);exact(A i Ii).
Qed.
Lemma Yffi {F}(start e y:state 64 F)(rev:bool)ev rec o:mapped start ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->YZ e ->Yiq e ev rec ->evaluate(output_body rev,e)=(o,y) ->YaX o ->Yiq y ev rec.
Proof.
intros Ms Root M Fr Gap Buf Arena Live Run Flow.
refine(Yffh start e y rev ev rec _ o(proj1 Ms)Root M Fr Gap(fun x z E=>YrJ x z ev rec E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Types Here;exact(YffZ _ e ev rec M Fr Gap site f args ltac:(destruct Types as[->| ->];reflexivity)Here).
- intros u z amount rv Hit Mu(W&L)Su Bu Au Arg Small Body.
split;[exact(proj1(YqL u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body))|].
exact(YfJp start u z ev rv Ms Hit Fr(proj1(proj1 W))L Body).
- intros x z K _(W&L);split;[exact(YfNi x z ev rec Fr Gap K W)|].
exact(Yty x z ev L(YfNe x z ev 32 Fr K ltac:(lia) (YfNg 32 ltac:(cbn;auto 8)))).
Qed.
Lemma Yffj {F}(start s t:state 64 F) (op:word 64)f body: (exists cost,Ygr op dispatcher=Some(cost,Some(Ykv f))) ->FLOOKUP Yi f=Some([],(body,One)) ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord op) ->mapped s ->evaluate(Yz,s)=(None,t) ->reached QG.entry_call start body(set_locals FEMPTY(dec_clock(Ya2 s op))).
Proof.
intros(cost&R)Fn Root Fetch M Call.
set(en:=Ya2 s op).
pose proof(Yjn _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ intros z r Run Good.
pose proof(YH3 _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yx4 _ _ Fn)as Lookup.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfLA en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
exact Inside. }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run&_)|(exn&h&Run&_)]).
- exact(Action z _ Run Logic.I).
- exact(Action z _ Run eq_refl).
Qed.
Theorem Yffk {F}(start s t:state 64 F)(rev:bool)ev rec:mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w(YN4 rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Yad s ev ->YZ s ->evaluate(Yz,s)=(None,t) ->YdU t ev.
Proof.
intros Ms Root Fetch M Fr Gap Live Buf Arena Call.
pose proof(Yffj start s t _ _ _(output_nullary rev) (output_code rev)Root Fetch M Call)as Hit.
refine(proj2(Yffb s t ev rec _ _ _(output_nullary rev)(output_code rev)_ Fetch M Fr Gap Live Call)).
intros o y Body Flow;exact(Yffi start _ y rev ev rec o Ms Hit M Fr Gap Buf Arena Live Body Flow).
Qed.
End QbIV.
Module QbIW.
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
Import Qbt Qfa QbIV QO8 QYF QZ QT Qb1 Qaa Qap QaG QbD QaV Qbo QQ Qzo Qbc QbCw Qhq Qac Q4e QJ QN QG Qa2 Qge Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yffl {F}(x z:state 64 F)ev args p ls rt o:mapped x ->YH ev ->YF x ev ->QJ.entry_call x(strlit "charge_gas")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->Yah o ->spendable z ev<=spendable x ev.
Proof.
intros M Fr V(vs&_&Found&_)Body Flow.
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Found.
destruct(Yed _ _ _ _ _ _ _ _ Fn Found)as(amount&_&A& ->).
set(en:=set_locals ls(dec_clock x))in*.
change(spendable z ev<=spendable en ev).
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YfKI en z ev amount rv M Fr V A Body);lia.
- unfold spendable,Ybw,Yl;rewrite(f_equal fst(YbNo en z tag ex(proj1 M)Body):memory z=memory en);lia.
Qed.
Lemma YP9 {F}(x z:state 64 F)ev:Yl z ev 64=Yl x ev 64 ->Yl z ev 192=Yl x ev 192 ->spendable z ev=spendable x ev.
Proof. unfold spendable,Ybw;intros G B;now rewrite G,B. Qed.
Theorem Yffm {F}(start e y:state 64 F)(rev:bool)ev rec o:mapped start ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->YZ e ->YaE e ev rec ->evaluate(output_body rev,e)=(o,y) ->YaX o ->spendable y ev<=spendable e ev.
Proof.
intros Ms Root M Fr Gap Buf Arena Live Run Flow.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
refine(proj2(Yffh start e y rev ev rec(fun x=>YaE x ev rec/\spendable x ev<=spendable e ev)o(proj1 Ms)Root M Fr Gap _ _ _ _(conj Live(N.le_refl _))Live Buf Arena Run Flow)).
- intros x z D(W&B);split;[exact(YeG x z ev rec D W)|].
unfold spendable,Ybw,Yl;rewrite(f_equal fst D:memory z=memory x);exact B.
- intros site f args Types Here x p ls rt r z At(W&B)Enter Body Good.
assert(Se:YcN f=true)by(destruct Types as[->| ->];reflexivity).
split.
+exact(proj1(Yli(output_body rev)e x ev rec site f args M Fr Gap Se Here x p ls rt r z At(conj W(fun _ _=>eq_refl))Enter Body Good)).
+destruct Types as[->| ->].
*pose proof(proj2(YfKK(output_body rev)e ev rec(spendable x ev)M Fr site(strlit "stack_pop")args eq_refl Here x p ls rt r z At(conj(proj1 W)eq_refl)Enter Body Good))as Eq.
now rewrite Eq.
*exact(N.le_trans _ _ _(Yffl x z ev args p ls rt r(path_mapped _ _ _ _ M At)Fr(proj1(proj1 W))Enter Body Good)B).
- intros u z amount rv Hit Mu(W&B)Su Bu Au Arg Small Body.
destruct(YqL u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
split;[exact Sz|].
assert(Kept:forall i,i=64 \/i=192 ->Yl z ev i=Yl u ev i).
{ intros i I;unfold Yl;apply Hz;[rewrite Off by(destruct I;lia);lia|..];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(destruct I;lia);lia. }
rewrite(YP9 u z ev(Kept 64(or_introl eq_refl))(Kept 192(or_intror eq_refl)));exact B.
- intros x z K Gas(W&B);split;[exact(YfNi x z ev rec Fr Gap K W)|].
assert(Bank:Yl z ev 192=Yl x ev 192).
{ apply(YfNe x z ev 192 Fr K ltac:(lia));intros i I;cbn in I;intuition lia. }
rewrite(YP9 x z ev Gas Bank);exact B.
Qed.
End QbIW.
Module QLt.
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
Import Qfa Qzk QbIW QZ QU Qb1 Qi9 Qaa Qap QbD QbD7 QQ Qzo Qbc Qhq Qac Qaq QJ QbK Qaj QN QG Qa2 Qge Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YiG {F}(origin x:state 64 F)ev rec:=Yiq x ev rec/\spendable x ev<=spendable origin ev.
Lemma Yoc {F}(origin x y:state 64 F)ev rec:Yx y=Yx x ->YiG origin x ev rec ->YiG origin y ev rec.
Proof.
intros D(W&B);split;[exact(YrJ x y ev rec D W)|].
unfold spendable,Ybw,Yl;rewrite(f_equal fst D:memory y=memory x);exact B.
Qed.
Lemma Yffn {F} stmt(e:state 64 F)ev rec:mapped e ->YH ev ->w2n rec+104<=w2n ev ->forall site f args,(YAS f=true \/f=strlit "charge_gas") ->YJ site f args ->YcR stmt e(fun x=>YiG e x ev rec)site f args.
Proof.
intros M Fr Gap site f args Types Here x p ls rt r z At(W&B)Enter Body Good.
assert(Se:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
split;[exact(YffZ stmt e ev rec M Fr Gap site f args Se Here x p ls rt r z At W Enter Body Good)|].
destruct Types as[T| ->].
- pose proof(proj2(YfKK stmt e ev rec(spendable x ev)M Fr site f args T Here x p ls rt r z At(conj(proj1(proj1 W))eq_refl)Enter Body Good))as Eq;now rewrite Eq.
- exact(N.le_trans _ _ _(Yffl x z ev args p ls rt r(path_mapped _ _ _ _ M At)Fr(proj1(proj1(proj1 W)))Enter Body Good)B).
Qed.
Lemma Y3H {F}(start e:state 64 F)ev rec:mapped start ->YH ev ->w2n rec+104<=w2n ev ->forall u z amount rv,reached QG.entry_call start Ydm u ->mapped u ->YiG e u ev rec ->YaE u ev rec ->Yad u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydm,u)=(Some(panSem.Return rv),z) ->YiG e z ev rec.
Proof.
intros M Fr Gap u z amount rv Hit Mu((W&L) &B)Su Bu Au Arg Small Body.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YqL u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
split;[exact(conj Sz(YfJp start u z ev rv M Hit Fr(proj1(proj1 W))L Body))|].
assert(Kept:forall i,i=64 \/i=192 ->Yl z ev i=Yl u ev i).
{ intros i I;unfold Yl;apply Hz;[rewrite Off by(destruct I;lia);lia|..];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(destruct I;lia);lia. }
rewrite(YP9 u z ev(Kept 64(or_introl eq_refl))(Kept 192(or_intror eq_refl)));exact B.
Qed.
End QLt.
Module Qtq.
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
Import QVo QLt Qzk QbIW Qgu QZ Qb1 Qee Qap Qbo QQ Qzo Qbc Qfx QJ Qaj QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Definition Yux f:=YAS f||bool_decide(f=strlit "charge_gas").
Theorem YFH {F} stmt(s t:state 64 F)ev rec fuel r:Yeo(effect_function Yux fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->YiG s t ev rec.
Proof.
intros Static M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>YiG s x ev rec).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _;exact(Yoc s x y ev rec Eq). }
refine(YvW stmt s P Transport _(Yqm stmt s P Transport Yux _ M fuel)M stmt Static s r t(reached_root _ _) (conj Live(N.le_refl _))Run Flow).
intros site f args Test Here;apply(Yffn stmt s ev rec M Fr Gap site f args);[|exact Here].
unfold Yux in Test;apply orb_true_iff in Test as[T|T];[now left|right;now apply bool_decide_spec in T].
Qed.
Lemma Yrh {F}(origin x y:state 64 F)ev rec:YiG origin x ev rec ->YaE y ev rec -> (forall i,i=32 \/i=64 \/i=192 ->Yl y ev i=Yl x ev i) ->YiG origin y ev rec.
Proof.
intros((_&L) &B)W Keep;split;[exact(conj W(Yty x y ev L(Keep 32(or_introl eq_refl))))|].
rewrite(YP9 x y ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact B.
Qed.
Lemma YIx {F}(x y z:state 64 F)ev rec:YiG x y ev rec ->YiG y z ev rec ->YiG x z ev rec.
Proof. intros(_&B)(L&C);exact(conj L(N.le_trans _ _ _ C B)). Qed.
Example selfbalance_fee_checked:Yeo(effect_function Yux 2)YrS=true.
Proof. vm_compute;reflexivity. Qed.
Example selfbalance_tail_checked:Yeo(effect_function Yux 3)balance_tail=true.
Proof. vm_compute;reflexivity. Qed.
End Qtq.
Module QXo.
Import asm.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qbu QtB QaV Qap QdE QrX Qah Qac QZ.
Local Opaque evaluate guestAst Yi.
Import QiD QiZ Qar Qbj Qab.
Import extra.
Import Qfa.
Import QbIM Qbo Qc0 Qgu Qfx Qaw QbF.
Import QbIR QbIS Qf2 Qs6 QbD Qaq.
Definition Ye7:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "cost")].
Definition YGx:=Yyb(strlit "acc").
Definition copy_prefix(q:prog 64):=copy_bindings(panLang.Seq Ye7(panLang.Seq YGx q)).
Lemma Yffo {F}(s t:state 64 F)o:mapped s ->evaluate(YGx,s)=(Some o,t) ->Yah(Some o) ->False.
Proof.
intros M E Fl;destruct o as[| | | |v|tag ex|evt];try solve[cbn in Fl;contradiction].
- exact(standalone_no_return s t _ _ v E).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Q:evm_free YeU YGx=true)by(vm_compute;reflexivity).
exact(YjH(YGx,s)(proj1 M)Q _ _ E ex eq_refl).
Qed.
Definition YA5 {F} main(h:state 64 F)ev f:Prop:=exists q s args p ls rt rv z,reached main h q s/\YJ q f args/\ QJ.entry_call s f args p ls rt/\evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\ forall i,i=16 \/i=24 \/i=32 \/i=40 \/i=64 ->Yl z ev i=Yl s ev i.
Import QLt Qtq Qee.
Theorem Yffp input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Yad t ev/\(YdU h ev ->YiG h t ev rec) \/YA5(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\(YdU h ev ->YiG h u ev rec) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start Root Buf Bh U P Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:YdU h ev ->YiG h h ev rec)by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(YffR h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&_) &Bt)|(u3&l3&c&S3&M3&Buf3&B3& (K3&_) &A3&C3&R3&F3)].
{ left;split;[exact Done|split;[exact Bt|]];intro Al;exact(Yrh h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K). }
assert(G3:YdU h ev ->YiG h u3 ev rec)by(intro Al;exact(Yrh h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yeo(effect_function Yux 2)Ye7=true)by(vm_compute;reflexivity).
assert(Ch:Yeo(effect_function YcN 2)Ye7=true/\ keeps_local(strlit "addr")Ye7=true/\keeps_local(strlit "acc")Ye7=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ change(Yad(Yj t)ev);rewrite F3.
exact(proj2(Ytd Ye7 u3 l3 ev rec 2 _ Cc M3 Fr(conj(proj1 LF3)Buf3)E Lf)). }
intro Al;apply(Yoc h l3 t ev rec(f_equal(@Yx _)F3)).
exact(YIx h u3 l3 ev rec(G3 Al)(YFH Ye7 u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Ygj h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOx h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye7 2 _ Cc M3 B3 E Lf). }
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
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(Yrh h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YIx h u3 u4 ev rec(G3 Al)(YFH Ye7 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
Definition YAi:prog 64:= (panLang.Seq(panLang.If(Cmp NotEqual(panLang.Var Local(strlit "n")) (panLang.Const(n2w 0))) (panLang.DecCall(strlit "ms")One(strlit "sat_word") [(panLang.Var Local(strlit "mstart"))] (panLang.DecCall(strlit "cs")One(strlit "sat_word") [(panLang.Var Local(strlit "cstart"))] (panLang.Call(Some(None, (None))) (strlit "buffer_read") [(RField 0(panLang.Var Local(strlit "code"))); (RField 1(panLang.Var Local(strlit "code"))); (panLang.Var Local(strlit "cs")); (panLang.Var Local(strlit "n")); (Op asm.Add[(panLang.Load One(Op asm.Add[(panLang.Var Global(strlit "ev")); (panLang.Const(n2w 24))])); (panLang.Var Local(strlit "ms"))])])))panLang.Skip) (panLang.Seq(panLang.Call(Some(None, (None))) (strlit "pc_add") [(panLang.Const(n2w 1))]) (panLang.Return(panLang.Const(n2w 0))))).
Definition Ytf:prog 64:=panLang.Seq(panLang.Call(Some(None,None))(strlit "extend_memory")[RField 1(panLang.Var Local(strlit "x"))]) (panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]YAi).
Lemma Yffq:Yh guestFn_op_extcodecopy=copy_prefix Ytf.
Proof. reflexivity. Qed.
End QXo.
Module QbIX.
Import asm.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ.
Open Scope N_scope.
Import Parameters.
Import QQ QG.
Import SourceSemantics.
Import Qbu Qap QdJ QZ.
Local Opaque evaluate guestAst Yi.
Import QiD QiZ Qar Qab.
Import extra.
Import QAB.
Import QbF.
Import QbD Qhq QAb Qi9 QeY Qgp Qdu Qj6.
Lemma Y1m {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydm ls rt ->evaluate(Ydm,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\ Yad t ev/\YZ t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
destruct(YfPI start x site root stack ev rec tail l bs tx msg fence first Cs Root M N site args(conj eq_refl eq_refl)x Ydm ls rt _ t(reached_root _ _) (conj(conj Xx Res)(conj Bf Ba))Enter Body Logic.I)as((Xt&Rt) &Bt&At).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
split;[|exact(conj Bt At)].
split;[exact N|split;[split;[exact Xt|split;[exact Rt|]]|]].
- intros addr A;rewrite(Hz addr);[exact(Ox addr A)|..].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(YcS x ev rec Sx);lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[split;[exact(proj1 Sz)|]|exact(YVZ x t bs pl rows n bo arr tx log builder msg fence first Handles K Dom Be Low)].
apply(YAQ x t bs pl rows n bo arr tx log builder msg fence first ev a b Links K Dom Be Low).
intros off Cases;unfold Yl;apply Hz;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);rewrite !Yq in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbIX.
Module QbIY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qad Qab Qau Qaa QZ QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qau QbX Qbe Qhl Qat.
Import Qa9 Qas.
Import Base.
Import words alignment.
Import panSem.
Import Qau Qat QaT Qae Qad.
Import SourceSemantics Parameters.
Import QJ QN Qae Qad Qau.
Import SourceSemantics.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QaX Qae Qad QaT QZ Qaa QhI QbY Qab Qat QfS Qa9 Qau Qby.
Import Ast HostMemory.
Import QT Qab QJ QN Qae Qby Qad.
Import asm.
Import Qa2 Qpy Qa7 QaZ.
Import ProtectedGlobal.
Import QMs QaM QKr Qae2.
Import QZ Qaa Qat Qae QT QJ Qab QN QaT Qad Qa9 Qau Qhl.
Import Qap.
Import Parameters SourceSemantics.
Import QN QT QnC Qaa QZ Qat Qa9 QaT Qau Qae Qad Qby.
Import extra.
Import QaQ Qaa QiF Qef Qnj Qha QgV Qkb QiP QaT QZ.
Import Qby.
Import Qau QN QT Qad Qae QJ QaM Qab QbF.
Import option.
Import ProtectedGlobal QaH.
Import Qad QN QT QJ.
Import alist.
Import panProps.
Import QgM QaM Qwt.
Import ProtectedGlobal.
Import Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qae Qad Qbe Qap Qau QZ Qa7 Qaa QN QT QnC QaZ Qab Q4b QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import QV0.
Import Qg2 Qmv Qjy Qqb.
Import QEx Qj5 QaP QR7 QX4.
Import Qau Qbp.
Import Qwz QiK Qil QjF.
Import QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qgb Qae Qs7.
Import QaQ.
Import MessageFields.
Import QbF QfB.
Import QE1 Q4b Qad Qbu QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import Qa9G QF7 Qa3C.
Import QBh QtB QFc.
Import QaZ QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx QVS Qkh Qfp QwK QN QT Qaa QZ Qap Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN Qot.
Import QZ Qgk QaH Qa3 QaP Qab.
Import FrameIterationWork.
Import Qbp QaX Qcs Qef.
Import Q1E QbCq QbCu QbCt QfW QbCW QbCl.
Import ProtectedGlobal.
Import QT QN QJ Qap Qaa QbD0 Qqf QbD6 Qjy QaZ Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb QVS QBh QX4 Qs7 QfB Qgb Qbu Qbe Qau.
Import list.
Import QbDp QXc Qbu Qgb QBh QX4 Qs7 QfB QaZ QdH QoT.
Import QmZ.
Import QkO Qf0.
Import QIY.
Import Q4G QT QN QZ Qa7 Qap Qaa.
Import ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw QeG Qww.
Import QP5 QnC.
Import QiN.
Import QE1 QtL.
Import QiF QgI.
Import QaQ QFc QYL Qbe Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu QVS QX4 Qs7.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx QfB Qgb QjF QBh Qj5 Qdc.
Import ProtectedGlobal.
Import QaX QhI QbY QfS Qa9 Qa2 Qpy QaZ QMs.
Import QKr.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QbX QtK QmZ Qap.
Import MessageFields Qaa.
Import QIY.
Import QZ Qab Qae.
Import Qa7 QT QaM QbM QSF QN QJ.
Import Qbp Qad QaT Qat Qhl.
Import QR6.
Import QbF Qby Qau Qqf QbD6 QfW Qqb.
Import QtB Ql5.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem Yffr {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N(Lx&Cx&Ox)Gl D B Low High.
pose proof Cx as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Lim&BsF&TxF&Fe0&Mg&Fi&Bs&Ts&Bl&Tx&Wa&Gr&Un&Bd).
change(w2n Yy)with scratchStart in Lim.
assert(Track:forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
{ intros b len a Ob(Cw1&Cw2);apply Low;destruct(Bd b len Ob)as(_&_&E);lia. }
pose proof Lx as(Sx&Px&_).
pose proof Px as(Act&Tl&_).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->YH p/\w2n rec<=w2n r0/\YEa s p r0).
{ intros p r0[E|I].
- injection E as<- <-;exact(conj Fe(conj(N.le_refl _)(YfC s ev rec Act))).
- destruct(Ymh _ _ _ _ _ N p r0 I)as(Hr&Fp);split;[exact Fp|split;[lia|exact(YfC s p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,Yl s p 136=panSem.Word tab ->w2n rec<=w2n tab/\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp&Sr& (tab' &keys&nodes&ord&cap&size&stride&P136&D1&Order&W1&Rb&L1)).
rewrite Tb in P136;injection P136 as<-;pose proof Order as(O1&O2&O3&O4&O5);lia. }
destruct(YUC s ev rec tail Px)as(hp0&Hp0).
assert(E0:hp0=hp)by(unfold Yn in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as ->;reflexivity).
subst hp0.
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals t)k0=FLOOKUP(globals s)k0)by(intros k0 _;now rewrite Gl).
split.
- apply(YfYl s t root stack ev rec tail l rec N D Gk);[|exact(N.le_refl _)|exact High| | |exact Lx].
+intros low(h1&H1&L1);exists h1;split;[unfold Yn in*;now rewrite Gl|lia].
+intros a A;destruct(YAd s ev rec hp a(YfC s ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
*apply Low;lia.
*apply High;lia.
*subst a;apply High;pose proof Fe as(Lo' &Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*subst a;apply High;pose proof Fe as(Lo' &Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob&_);exact(Track b len a Ob Cw).
- split.
+apply(YfXC s t root stack ev rec tail bs tx msg fence first N Px Gl D B Low);[|exact Cx].
intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp&Sr&_);destruct(Hdr p r0 I tab Tb)as(Ht&Hp2).
pose proof Fp as(Lp&Rp&_);change scratchEnd with 2965299200 in Rp.
split;[apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply High;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off&Off& ->)|Hh] &_);[rewrite Yq by(pose proof Fe as(_&Ro&_);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End QbIY.
Module Q7W.
Import asm.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QG.
Import SourceSemantics.
Import Qkc Qbu QaV Qap Qac.
Local Opaque evaluate guestAst Yi.
Import QiD QiZ Qab.
Import extra.
Import Qak.
Import Qbo Qgu QbF.
Import QbIR Qs6 QbD QXo QdU Qbv Ql5 QbDm QbIY Qaq QbK Qj6 QrV.
Definition copy_span {F}(x:state 64 F)ev args:=forall vs o sz,extra.OPT_MMAP(eval x)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->w2n(load_table(memory x)ev 24)<=w2n o/\w2n o+w2n sz<=w2n(load_table(memory x)ev 24)+w2n(load_table(memory x)ev 32).
Import QZW QLt Qtq.
Lemma Yffs {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:panSem.code x=Yi ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\meter_cells x z ev.
Proof.
intros Cy(N&J&LF&LH)Buf Span En Body Flow.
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
2:{ split;[exact Bz|intros i I;apply High].
pose proof Fr as(_&TopBound&_);change(w2n ev+280<=2965299200)in TopBound.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact N|split;[exact(Yffr x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YVZ x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Definition copy_guard:=match YAi with panLang.Seq p _=>p|_=>panLang.Skip end.
Definition copy_pc:=match YAi with panLang.Seq _ p=>p|_=>panLang.Skip end.
Lemma Yfft {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r:mapped x ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev -> (forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yad u ev ->copy_span u ev args) ->evaluate(YAi,x)=(r,z) ->Yah r ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\(YiG h x ev rec ->YiG h z ev rec).
Proof.
intros M B Buf Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\(YiG h x ev rec ->YiG h u ev rec)).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);exact(conj(Y61 h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yem s t ev E Fp)(fun A=>Yoc h s t ev rec E(G A)))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeo Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcR copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(Yffs u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy(fun A=>Yrh h u y ev rec(K A) (proj1(proj1(proj1(proj2 By))))Cells))). }
pose proof(YvW copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf(fun A=>A)))E Lf)as(I&Bz&K);exact(conj I(conj Bz K)).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf(fun A=>A)))E Logic.I)as(I&By&K).
split.
+exact(YOx h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ M S)I R Lf).
+split.
{ destruct(YaK _ _ _(proj1 B))as((Fr&_&_) &_).
exact(proj2(Ytd copy_pc y z ev rec 3 r ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M S)Fr(conj(proj1(proj1(proj2(proj2 I))))By)R Lf)). }
intro A;destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
exact(YIx h y z ev rec(K A)(YFH copy_pc y z ev rec 3 r ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M S)Fr Gap(proj1(K A))R Lf)).
Qed.
End Q7W.
Module QbIZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVX QarI QcT Qav QayW QaM QJ Qaf QaW Qaq Qak Qab QT QN QU QbX QWQ QavS QaN Qbs QbN.
Local Opaque evaluate Yi.
Definition YuV:=Yh guestFn_ws_get_storage.
Definition Yffu(p:prog 64):bool:=match p with|Dec tab One(panLang.Load One(Op Add[Var Global ws;Const off]))(DecCall result(Comb[One;One])f _ _)=>bool_decide(tab=strlit "t" /\ws=strlit "ws" /\off=n2w 32/\result=strlit "m" /\f=strlit "htab_get") |_=>false end.
Definition Yffv f:=bool_decide(f=strlit "ws_storage_trie").
Definition Yffw(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>Yffv f|_=>false end.
Definition Yffx:prog 64:=match YuV with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Definition Yffy:prog 64:=match YuV with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition Yffz:prog 64:=match Yffy with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition Yfg0:prog 64:=match Yffz with Seq g _=>g|_=>Skip end.
Definition Yfg1(p:prog 64):bool:=match p with Seq _ q=>Yffw q|_=>false end.
Local Example storage_cache_gate_shape:Yffz=Seq Yfg0 Yffx.
Proof. reflexivity. Qed.
Local Example root_reader_shape:YuV=DecCall(strlit "root")One(strlit "ws_storage_root_of")[Var Local(strlit "addr")]Yffy.
Proof. reflexivity. Qed.
Local Example incoming_witness_cache:forallb(Yrq Yffu Yffv)(functions guestAst)=true/\ forallb(YaD(Yiw Yffu(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yiw Yffu(fun _=>false))(fun _=>true)YuV=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_cache_call_sites:Ye1 Yffw YuV=[Yffx;Yffx].
Proof. vm_compute;reflexivity. Qed.
Definition Yfg2 f:=existsb(fun k=>bool_decide(f=k))Ydzt&&negb(bool_decide(f=strlit "ws_get_storage")).
Local Example storage_cache_root_prefix:forallb(YaD Yffw Yfg2)(functions guestAst)=true/\ forallb(YaD Yfg1 Yfg2)(functions guestAst)=true/\ excludes_before_gate Yfg1 Yffw Yfg2 YuV=true/\ checked_marked_prefix Yfg1 Yfg2 YuV=true/\ excludes_site Yffw Yfg2 Yfg0=true/\ QaN.framed(strlit "root")Yfg0=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_cache_gate_sites:Ye1 Yfg1 YuV=[Yffz;Yffz].
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yfg3 {F}(s t:state 64 F):forallb(YaD Yffw Yfg2)(functions guestAst)=true ->code s=Yi ->reached Yffx s Yffx t ->t=s.
Proof.
intros Closed C At.
destruct(Ya3 _ _ _ _ At)as[(_& <-)|(body&en&Step&Rest)];[reflexivity|].
exfalso.
pose proof(YfE _ _ _ _ C Step)as Ce.
assert(Safe:excludes_site Yffw Yfg2 body=true).
{ unfold Yffx,YuV in Step.
cbn[Yh guestFn_ws_get_storage panLang.body]in Step.
inversion Step;subst;[|reflexivity].
eapply YeI;[exact Closed|exact C|eassumption|reflexivity]. }
pose proof(YaR _ _ Closed _ _ _ _ Ce Safe Rest)as No.
change(true=false)in No;discriminate.
Qed.
Local Transparent Yi.
Local Example root_reader_lookup:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Y8Y,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Lemma Yfg4 {F} mark target(u s:state 64 F)k sh f args tail:mark(DecCall k sh f args tail)=false ->caller_path mark target u(DecCall k sh f args tail)s ->exists p ls rt rv done,entry_call s f args p ls rt/\ evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),done) /\ shape_of rv=sh/\caller_path mark target u tail(set_var k rv(set_locals(locals s)done)).
Proof.
intros Off Path;inversion Path;subst;[congruence|].
do 5 eexists;split;[eassumption|split;[eassumption|split;[first[eassumption|reflexivity]|eassumption]]].
Qed.
Local Lemma Yfg5(root:word 64):lookup_code Yi(strlit "ws_storage_trie")[ValWord root]=Some(Ywa,(FEMPTY|+ (strlit "root",ValWord root),One)).
Proof.
unfold lookup_code;rewrite cache_decl.
match goal with|- (if ?test then _ else _)=_=>assert(Check:test=true)by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);rewrite Check;reflexivity end.
Qed.
Theorem Yfg6 {F}(s cache:state 64 F):code s=Yi ->reached YuV s Ywa cache ->exists(entry done:state 64 F)root,Yj entry=Yj s/\ evaluate(Y8Y,entry)=(Some(panSem.Return(ValWord root)),done) /\ Ya cache(strlit "root")root.
Proof.
intros C E;destruct incoming_witness_cache as(D&Parents&Root).
destruct(Ygm Yffu(fun _=>false)Yffv D Parents YuV s cache Ywa C Root eq_refl E eq_refl)as(site&caller&Site&_& [Bad|(fn&args&ls&rt&Name&Here& (vals&Args&Lookup&_) & ->)]);[discriminate|].
assert(Mark:Yffw site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];exact Name).
pose proof(Yc7 _ _ _ _ _ C Site Mark)as Member.
rewrite storage_cache_call_sites in Member.
assert(SiteEq:site=Yffx)by(destruct Member as[<-|[<-|[]]];reflexivity).
subst site.
destruct storage_cache_root_prefix as(Closed&Gates&Before&Prefix&Guard&Slots).
destruct(YeDX Yfg1 Yffw Yfg2 Closed YuV s Yffx caller C Before Site Mark)as(gate&midpoint&Marked&At&GatePath).
pose proof(Yc7 _ _ _ _ _ C At Marked)as InGate.
rewrite storage_cache_gate_sites in InGate.
assert(G:gate=Yffz)by(destruct InGate as[<-|[<-|[]]];reflexivity).
subst gate.
pose proof(YeMb _ _ Gates _ s _ midpoint Prefix C At Marked)as Path.
rewrite root_reader_shape in Path.
destruct(Yfg4 _ _ _ _ _ _ _ _ _ eq_refl Path)as(body&root_locals&rshape&val&done& (avs&_&L&_) &Run&Typed&Tail).
pose proof(Yal _ _ _ _ _ _ _ _ _ C root_reader_lookup L)as ->.
destruct(YfI val Typed)as(root& ->).
pose proof(Yzk _ _ _ _ _(strlit "root")Tail eq_refl)as Saved.
assert(Keep:Ya midpoint(strlit "root")root)by(unfold Ya;rewrite Saved;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MidCode:code midpoint=Yi)by exact(YN _ _ C _ _ At).
rewrite storage_cache_gate_shape in GatePath.
destruct(Ya3 _ _ _ _ GatePath)as[(Eq&_)|(q&en&Step&Rest)];[discriminate Eq|].
pose proof(YfE _ _ _ _ MidCode Step)as EnCode.
inversion Step;subst.
- pose proof(YaR _ _ Closed _ _ _ _ MidCode Guard Rest)as No.
change(true=false)in No;discriminate.
- pose proof(Yfg3 _ _ Closed EnCode Rest)as Same;subst en.
lazymatch goal with E:evaluate(Yfg0,midpoint)=(None,caller) |- _=>pose proof(Ybg(strlit "root")Yfg0 Slots midpoint caller None E Logic.I)as Fin end.
assert(Arg:Ya caller(strlit "root")root)by(unfold Ya;now rewrite Fin).
change(strlit "ws_storage_trie"=fn/\[Var Local(strlit "root")]=args)in Here.
destruct Here as[<- <-].
cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as<-.
rewrite(YN _ _ C _ _ Site),Yfg5 in Lookup.
pose proof(f_equal(fun x=>match x with Some(_,(fields,_))=>FLOOKUP fields(strlit "root")|None=>None end)Lookup)as Key.
change(Some(ValWord root)=FLOOKUP ls(strlit "root"))in Key.
exists(set_locals root_locals(dec_clock s)),done,root.
exact(conj eq_refl(conj Run(eq_sym Key))).
Qed.
End QbIZ.
Module QbIa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbq QT QU QLr Qc6 QQ Qax QD5 QN Qa1 QaA Qlg.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Lemma Yfg7 {F}(s t:state 64 F)sp v:mapped s ->Ym8 sp(globals s) ->evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->Ym8 sp(globals t).
Proof.
intros M Ptr E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L Ptr Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e&y&_&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd&endst&_&T& ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(Yae8 _ _ _ _ _ _ _ _ _ _ _ T)as(vs&body0&ls0&sh&item&parsed&L0&Run&Tail).
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros a b w H;destruct(YbP _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(YdO _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbP _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YI _ _ _ _ Run M))in Look.
destruct(YaCq _ _ _ _ _ _ _ Look Ran)as[G Mem].
apply YOg in Finish;subst endst.
change(FLOOKUP(globals done0)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Definition storage_seed f:=bool_decide(f=strlit "_decode_witness_node") ||YdcX f||YdcT f.
Lemma Yfg8 {F} sp:@YtF(Ym8 sp)F storage_seed.
Proof.
intros f Q;unfold storage_seed in Q;apply orb_true_iff in Q as[Q|Q];[|exact(YdcU sp f Q)].
apply orb_true_iff in Q as[Q|Q];[|exact(YdcY sp f Q)].
apply bool_decide_spec in Q;subst f;intros vs pc ls sh L s t v M S E.
assert(Fn:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Yfg7(set_locals ls s)t sp v M S E).
Qed.
Definition Yfg9:=List.map strlit["ws_get_account_optional";"ws_storage_root_of";"decode_witness_to_mpt";"ws_storage_trie";"bswap64";"u256_from_be";"ws_get_storage";"stor_lookup"].
Definition YfgA:=Eval vm_compute in fold_left YrI Yfg9 storage_seed.
Example storage_check:arena_check YfgA(Yh guestFn_get_storage)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfgB {F}(s t:state 64 F)sp v:mapped s ->Ym8 sp(globals s) ->evaluate(Yh guestFn_get_storage,s)=(Some(panSem.Return v),t) ->Ym8 sp(globals t).
Proof.
intros M Sp Run.
pose proof(Yp4 YrI(@YtF(Ym8 sp)F) (@YE3(Ym8 sp)(YXT sp)F)Yfg9 storage_seed(Yfg8 sp))as Env.
exact(Yqo _(YXT sp)_ Env _ storage_check s t _ M Sp Run Logic.I).
Qed.
End QbIa.
Module QbIb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD Qbf QbFk Qbm QZ QT QEW QU Qjy FirstDirectRows Qb9v QCJ QwW Qaa QgJ QQ Qba Qac Qkm Qk2 Qaq QJ Qaj Qpl QDU Qs2 QjJ Qbh QaJ QN Qau Qat QsA QzW SiteTracker Qaz Qbz QaT Qae QgM QbE Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Definition YfgC {F}(s:state 64 F):=exists hp bs q,Yn s hp/\w2n hp<=w2n Yy/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ Yl s bs 72=Word(Yo q) /\table_stride q=24/\Ybl s hp q.
Lemma YfgD {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yl s tx 24=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YfgC t.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds)Slot M T K V Run.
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
destruct(Items q Q)as((Low&Width&Wide&Rep) &_).
destruct(YqA s t hp ret M H Al Lim Run)as(Keys&stop&P&_&Grow&Cap).
exists stop,bs,q;split;[exact P|split;[exact Cap|]].
split;[rewrite(Keys _(or_introl eq_refl:List.In(strlit "bs")Yx7));exact Bs|].
pose proof(Ylk s t hp r key value ret Ready H Lim M T K V Run)as Keep.
split.
- assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
destruct(Bounds _ _ Own)as(A&B&C).
unfold Yl in*;rewrite(Keep bs 80 _ A B C(proj1(YfV _ _)Apart bs 80 Own));[exact Field|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Str|split;[exact Low|split;[exact Width|split;[exact Wide|]]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Ymt s t hp stop _ _ _ 3 _ Rep Grow Width Str D B _).
intros base len cell Seg C.
destruct(YcE s hp _ _ _ _ Rep Low Wide base len Seg)as(L&Len&Top).
exact(Keep base len cell L Len Top(proj1(YfV _ _)(Pairs r q R Q Ne)base len Seg)C).
Qed.
Local Example mark_shapes:sget(Qk2.params(strlit "htab_set"))(strlit "key")=Some One/\ sget(Qk2.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfgE {F}(s t:state 64 F):YfgC s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YfgC t.
Proof.
intros(hp&bs&q&H&L&B&G&Str&Low&Width&Wide&Rep)Mem Gl D End.
exists hp,bs,q;unfold Yn,Yl in*;rewrite Mem,Gl.
split;[exact H|split;[exact L|split;[exact B|split;[exact G|split;[exact Str|]]]]].
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Ymt s t hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str D End _).
intros;now rewrite Mem.
Qed.
Lemma YfgF {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped x ->Yak x bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yf43,x)=(None,z) ->YfgC z.
Proof.
intros M R Run.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(call_none _ _ x z Run)as(b&ls&rt&v&y&En&Body& ->).
destruct(YeWC x _(strlit "ts")tx 24 _ b ls rt(proj1 M)(or_introl eq_refl)Ts En)as(tab&T&Slot).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QwW.YeXI)as ->.
pose proof(QzW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
pose proof(YgW x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
refine(YfgE y(set_locals(locals x)y) (YfgD(set_locals ls(dec_clock x))y bs pl rows n bo arr tx log builder msg fence first tab key value v R' Slot M T K V Body)eq_refl eq_refl eq_refl eq_refl).
Qed.
Lemma YfgG {F}(x z:state 64 F)v:mapped x ->YfgC x ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return v),z) ->forall a,scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros M(hp&bs&q&H&L&Bs&Cell&Str&Ready)Run.
cbn[Yh guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Mark&End).
rewrite(proj1(YeXJ _ _ _ _ End)).
destruct(call_none _ _ x mid Mark)as(b&ls&rt&rv&y&En&Body& ->).
destruct(YeWC x _(strlit "bs")bs 72 _ b ls rt(proj1 M)(or_introl eq_refl)Bs En)as(tab&T&Slot).
rewrite Cell in Slot;injection Slot as<-.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QwW.YeXI)as ->.
pose proof(QzW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
destruct Ready as(Low&Width&Wide&Rep).
assert(R:Ybl(set_locals ls(dec_clock x))hp q).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Ymt x(set_locals ls(dec_clock x))hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str eq_refl eq_refl _).
intros;reflexivity. }
exact(YOh(set_locals ls(dec_clock x))y hp q key value rv R H L M T K V Body).
Qed.
Lemma YfgH {F}(x y:state 64 F)p:code x=Yi ->YfgC x ->YmY(arithmetic_reader 8)p=true ->evaluate(p,x)=(None,y) ->code y=Yi/\YfgC y.
Proof.
intros C Ready Check Run.
pose proof(YgH _(Yb3 8)p Check x y None C Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
exact(YfgE x y Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.
Lemma YfgI {F}(x y:state 64 F)dst args:code x=Yi ->YfgC x ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "stor_lookup")args,x)=(None,y) ->code y=Yi/\YfgC y.
Proof.
intros C Ready Run.
destruct(YqI _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&A&L&E& ->).
rewrite C in L.
pose proof(Yb3 8(strlit "stor_lookup")ltac:(vm_compute;reflexivity)vs pc ls sh L(set_locals ls(dec_clock x))u _ C E)as Eq.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
exact(YfgE x(set_var dst v(set_locals(locals x)u))Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.
Lemma YfgJ {F}(s y:state 64 F)bs pl rows n bo arr tx log builder msg fence first p args:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->lreach Ygf s p y ->YJ p(strlit "record_pre_state_read")args ->YfgC y.
Proof.
intros M R Sk Order L Here.
cbn[Ygf Yh guestFn_get_storage body]in L.
apply Yfy in L;destruct L as[[E0 _]|(b&ls&rt&v&z&En&Body&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En YCn)as ->.
pose proof(YgW s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(YIL(set_locals ls(dec_clock s))z bs pl rows n bo arr tx log builder msg fence first v(proj1 M)Sk Order Rc Body)as Rz.
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in L.
pose proof(YgW z x _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl)as Rx.
assert(Mx:mapped x)by exact(YI _ _ _ _ Body M).
apply YdW in L;destruct L as[[E0 _]|[L|(u&Mark&L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply Yjh;[|exact L|exact Here];vm_compute;reflexivity. }
pose proof(YfgF x u bs pl rows n bo arr tx log builder msg fence first Mx Rx Mark)as U.
pose proof(proj1(YI _ _ _ _ Mark Mx))as Cu.
apply Yfy in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Body2&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
destruct(FirstDirectRows.reader_entry u z2(strlit "stor_lookup")_ _ _ _ _ Cu ltac:(vm_compute;reflexivity)En2 Body2)as(Me&Gl&D&B&C).
set(x2:=set_var(strlit "v")v2(set_locals(locals u)z2))in L.
pose proof(YfgE u x2 U Me Gl D B)as U2.
change(code x2=Yi)in C.
do 3(apply YdW in L;destruct L as[[E0 _]|[L|(next&Run&L)]]; [rewrite E0 in Here;contradiction|exfalso;eapply Yjh;[|exact L|exact Here];vm_compute;reflexivity|match type of Run with evaluate(panLang.Call _ _ _,_)=_=>destruct(YfgI _ _ _ _ C U2 Run)as(C' &U') |evaluate(?prog,_)=_=>destruct(YfgH _ _ prog C U2 ltac:(vm_compute;reflexivity)Run)as(C' &U')end;clear C U2 Run;rename C' into C,U' into U2;clear x2;rename next into x2]).
destruct(YeWE _ _ _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity))as(-> &_).
exact U2.
Qed.
Definition YfgK {F}(s:state 64 F)(floor:N):=forall site x args b ls rt z v,lreach Ygf s site x ->YJ site(strlit "ws_get_storage")args ->QJ.entry_call x(strlit "ws_get_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall a,floor<=w2n a ->memory z a=memory x a.
Theorem YfgL {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first floor:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->scratchStart<=floor ->YfgK s floor ->storage_read_frames s floor.
Proof.
intros M R Sk Order Low World site x f args b ls rt z v L Here[->| ->]En Body.
- pose proof(YfgJ s x bs pl rows n bo arr tx log builder msg fence first site args M R Sk Order L Here)as Q.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ L))as Mx.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Fn)as ->.
intros a A;exact(YfgG(set_locals ls(dec_clock x))z v Mx(YfgE x(set_locals ls(dec_clock x))Q eq_refl eq_refl eq_refl eq_refl)Body a(N.le_trans _ _ _ Low A)).
- exact(World site x args b ls rt z v L Here En Body).
Qed.
End QbIb.
Module QbIc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbq Qbf QbIa QbIb QbFk QbCY QT QaEj QaMv FirstDirectRows QwW Qc6 QgJ QQ Qf2 Qac QdF Qk2 Qaq QJ Qaj Qdx Qfz QD5 QN SiteTracker QFs Qar.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Definition storage_quiet f:=YfgA f&&YeU f.
Example storage_cursor_checks:Yfm Yqe storage_quiet(Yh guestFn_get_storage)=true/\ Yfm Yqe storage_quiet(Yh guestFn_ws_get_storage)=true/\ Yfm Yqe storage_quiet(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfgM {F}(s t:state 64 F)root sp q:mapped s ->Ym8 sp(globals s) ->Yfm Yqe storage_quiet root=true ->lreach root s q t ->Ym8 sp(globals t).
Proof.
intros M Ptr Test L.
refine(Ydgn root s(fun x=>Ym8 sp(globals x))_(proj1 M)storage_quiet _ q t Test Ptr L).
- intros x y Eq H;rewrite(f_equal snd Eq:globals y=globals x);exact H.
- intros site f args Ok Here x body ls rt r z At H En Run Flow.
apply andb_true_iff in Ok as[Good Quiet].
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct(YcD x z f args body ls rt r(proj1 Mx)Quiet En Run Flow)as(v& ->).
destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
pose proof(Yp4 YrI(@YtF(Ym8 sp)F) (@YE3(Ym8 sp)(YXT sp)F)Yfg9 storage_seed(Yfg8 sp))as Env.
exact(Env f Good vs body ls rt Lookup(dec_clock x)z v Mx H Run).
Qed.
Definition YLM:=Yh guestFn_ws_get_storage.
Definition YfgN f:=f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/f=strlit "keccak256" \/f=strlit "trie_lookup".
Definition YfgO f:=YeU f&& (arithmetic_reader 8 f||bool_decide(f=strlit "alloc" \/f=strlit "heap_release" \/f=strlit "rlp_decode_fully" \/YfgN f)).
Example world_checked:Yfm Yqe YfgO YLM=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfgP {F}(s t:state 64 F)args b ls rt v:code s=Yi ->QJ.entry_call s(strlit "heap_release")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->memory t=memory s.
Proof.
intros C En Run.
assert(Fn:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
cbn[Yh guestFn_heap_release body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval _ _)in Run;[|discriminate Run];destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
exact(proj1(YeXJ _ _ _ _ Run)).
Qed.
Definition world_leaves {F}(s:state 64 F)(floor:N):=forall site x f args b ls rt z v,lreach YLM s site x ->YJ site f args ->YfgN f ->QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Ywx x z floor.
Theorem YfgQ {F}(s t:state 64 F)floor sp ret:mapped s ->Ym8 sp(globals s) ->w2n sp<=floor -> (forall site x args,lreach YLM s site x ->YJ site(strlit "rlp_decode_fully")args ->YZ x) ->world_leaves s floor ->evaluate(YLM,s)=(Some(panSem.Return ret),t) ->Ywx s t floor.
Proof.
intros M Ptr Bound Arena Leaves Run.
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ywx s x floor ->Ywx s y floor).
{ intros x y D _ _ H a A;rewrite(f_equal fst D:memory y=memory x);exact(H a A). }
refine(YfIB YLM s(fun x=>Ywx s x floor)Same YfgO _ M world_checked _ t(fun _ _=>eq_refl)Run Logic.I).
intros site f args Check Here x b ls rt r z At H En Body Flow a High.
apply andb_true_iff in Check as[Quiet Check].
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct(YcD x z f args b ls rt r(proj1 Mx)Quiet En Body Flow)as(v& ->).
rewrite<-(H a High).
apply orb_true_iff in Check as[Read|Other].
- now rewrite(proj1(FirstDirectRows.reader_entry x z f args b ls rt _(proj1 Mx)Read En Body)).
- apply bool_decide_spec in Other as[->|[->|[->|Leaf]]].
+destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
rewrite(Ybnw vs b ls rt(dec_clock x)z v Lookup(proj1 Mx)Body);reflexivity.
+now rewrite(YfgP x z args b ls rt v(proj1 Mx)En Body).
+destruct(Arena site x args At Here)as(hp&fp&top&P&O).
pose proof(YfgM s x YLM sp site M Ptr(proj1(proj2 storage_cursor_checks))At)as K.
unfold Ym8,scratch_key in K;rewrite(proj2(proj2 P))in K;injection K as<-.
destruct(YcP6 x z(strlit "rlp_decode_fully")args b ls rt _ hp fp top(or_introl eq_refl)Mx P O En Body Logic.I)as(_&_&_&Keep).
exact(Keep a(N.le_trans _ _ _ Bound High)).
+exact(Leaves site x f args b ls rt z v At Here Leaf En Body a High).
Qed.
Theorem YfgR {F}(s:state 64 F)sp floor:mapped s ->Ym8 sp(globals s) ->w2n sp<=floor -> (forall x z v,reached Ygf s YLM x ->Ym8 sp(globals x) ->evaluate(YLM,x)=(Some(panSem.Return v),z) -> (forall site y args,lreach YLM x site y ->YJ site(strlit "rlp_decode_fully")args ->YZ y) /\ world_leaves x floor) ->YfgK s floor.
Proof.
intros M Ptr Bound Sites site x args b ls rt z v L Here En Body.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ L))as Mx.
assert(Fn:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YLM,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Fn)as ->.
pose proof(YfgM s x Ygf sp site M Ptr(proj1 storage_cursor_checks)L)as K.
destruct(Sites(set_locals ls(dec_clock x))z v(reached_child _ _ _ _ _ _(Y8 _ _ _ _ L)(Qk2.call_child _ _ _ _ _ _ _ Here En))K Body)as(A&W).
exact(YfgQ(set_locals ls(dec_clock x))z floor sp v Mx K Bound A W Body).
Qed.
End QbIc.
Module QbId.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qa6v Qa6z QT QU Qa1C Qa6w Qa1B Qa7H Qaa QQ Qax QaC QbC QN Qa1 QFs QaA Qar Qa0z Q53 Qlg Qa7K QgX Q5o Qa0Y Qa70 Qa1I Qa17 Qa71 Q7F Qa0X.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
  Inductive below_stack(hi:N)(m:word64->word_lab 64):word64->Prop:= |below_nil:below_stack hi m(n2w 0) |below_push:forall q prev,w2n q+88<=hi ->m q=Word prev ->below_stack hi m prev ->below_stack hi m q.
Lemma YfgS hi m q:q<>n2w 0 ->below_stack hi m q ->w2n q+88<=hi/\exists prev,m q=Word prev/\below_stack hi m prev.
Proof. intros NZ B;inversion B;subst;[contradiction|eauto]. Qed.
Lemma YfgT fs m m' lo top hi:witness_chain m lo scratchEnd top fs ->below_stack hi m top -> (forall a,lo<=w2n a ->m' a=m a) ->below_stack hi m' top.
Proof.
revert top lo;induction fs as[|f fs IH];intros top lo Ch B Keep.
- cbn[witness_chain]in Ch;subst;constructor.
- destruct Ch as(NZ&Low&_&_&prev&Link&Tail).
destruct(YfgS _ _ _ NZ B)as(End&p&L&Rest).
rewrite Link in L;injection L as<-.
apply(below_push _ _ _ prev End);[rewrite Keep by lia;exact Link|].
eapply IH;[exact Tail|exact Rest|intros;apply Keep;lia].
Qed.
Definition YfgU {F}(s:state 64 F)hi:= (exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=hi) /\ exists top,Ya s YbB top/\below_stack hi(memory s)top.
Lemma YfgV {F}(s t:state 64 F)hp fp sp root fs:Yro s hp fp sp root fs 1 ->evaluate(snd YhK,s)=(None,t) ->exists q,FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) /\w2n q<=w2n sp.
Proof.
intros(M&Ptr&O&Top&Mode&Chain&Owners&_)E.
rewrite(YaHY s Mode)in E.
destruct(Yhn _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(YaHX _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct Post as[(Val&Pt&_)|[(child&Val&_&Pt&_)|(f&New&_)]].
- rewrite Val in D;rewrite(YaHZ entry u _ D Tail);exists sp;exact(conj(proj2(proj2 Pt))(N.le_refl _)).
- rewrite Val in D;rewrite(YaHZ entry u _ D Tail);exists sp;exact(conj(proj2(proj2 Pt))(N.le_refl _)).
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in D.
pose proof(YaHa entry u q D Tail)as Install.
assert(T:Ya entry YbB root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAE entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(_&_&_&_&G&_).
exists q;split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G;exact(proj2(proj2 Pt))|lia].
Qed.
Lemma YfgW {F}(s t:state 64 F)hp fp sp root fs mode hi:Yro s hp fp sp root fs mode ->YfgU s hi ->evaluate(snd YhK,s)=(None,t) ->YfgU t hi/\ Ywx s t hi.
Proof.
intros Config((sp0&Ptr&Bound) &r0&T0&Stack)Run.
pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
rewrite(proj2(proj2 P))in Ptr;injection Ptr as<-.
pose proof(Yb8U s YbB root r0 Top T0)as<-.
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaH9 s t hp fp sp scratchEnd root f fs 0 M P O Top Md Cap Ch Run)as(next&m&_&Pt&_&NewTop&_&_&Other&_).
destruct Ch as(NZ&Lo&Size&_&prev&Link&Tail).
destruct(YfgS _ _ _ NZ Stack)as(End&p&Lk&Rest).
rewrite Link in Lk;injection Lk as<-.
assert(Offset:w2n(root+n2w 80)%w=w2n root+80)by(rewrite Yq by lia;lia).
assert(Outside:Ywx s t(w2n root+88))by(intros a H;apply Other;[lia|intros ->;lia]).
split;[|intros a H;apply Outside;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
exists root;split;[exact NewTop|].
apply(below_push _ _ _ prev End).
+rewrite Other;[exact Link|lia|intros E;apply(f_equal w2n)in E;lia].
+eapply YfgT;[exact Tail|exact Rest|exact Outside].
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaA7 s Md Top)in Run.
destruct(Yc5 _ _ _ _ Run)as(w&_& ->).
split;[|intros a H;reflexivity].
split;[exists sp;exact(conj(proj2(proj2 P))Bound)|].
exists(n2w 0);split;[|constructor].
unfold Ya,YbB;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top.
+pose proof Ch as(NZ&Lo&Size&_&prev&Link&Tail).
destruct(YfgS _ _ _ NZ Stack)as(End&p&Lk&Rest).
rewrite Link in Lk;injection Lk as<-.
destruct f as[|slot].
*destruct(Yb7a s t hp fp sp scratchEnd root child fs M P O Top Res Md ltac:(lia)Cap Ch Run)as(q&L&T&Keep).
rewrite Link in L;injection L as<-.
destruct(YaFy s t hp fp sp scratchEnd root child fs 0 M P O Top Res Md ltac:(lia)Cap Ch Run)as(_&_&_&_&Pt&_).
split;[|intros a H;apply Keep;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
exists prev;split;[exact T|].
eapply YfgT;[exact Tail|exact Rest|intros;apply Keep;lia].
*destruct(proj1 Own)as(br&Br&Fit).
destruct(YaFq s t hp fp sp scratchEnd br root child slot fs 0 M P O Top Res Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(_&_&_&_&_&Pt&_).
pose proof(Yb7Q s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as Keep.
pose proof(Yb7Z s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as L.
split;[|intros a H;apply Keep;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
pose proof(YfgT fs _(memory t)_ _ _ Tail Rest Keep)as Old.
unfold cursor_link in L;destruct(slot<? 15).
-- destruct L as[T K];exists root;split;[exact T|].
apply(below_push _ _ _ prev End);[rewrite K;exact Link|exact Old].
-- destruct L as(q&Eq&T);rewrite Link in Eq;injection Eq as<-;exists prev;auto.
- destruct(YfgV s t hp fp sp root fs Config Run)as(next&PtrNext&LE).
destruct(Yb7S s t hp fp sp root fs M P O Top Md Ch Own Run)as(High&Cases).
pose proof(YfgT fs _(memory t)_ _ _ Ch Stack High)as Old.
split;[|intros a H;apply High;lia].
split;[exists next;split;[exact PtrNext|lia]|].
destruct Cases as[(_&T)|(q&T&_&Link&Room&_)].
+exists root;auto.
+exists q;split;[exact T|eapply below_push;[lia|exact Link|exact Old]].
Qed.
Theorem YfgX {F}(entry last:state 64 F)rank hi:Y4O entry rank ->YfgU entry hi ->witness_prefix entry last ->Ywx entry last hi.
Proof.
intros Ranked Start Trace.
assert(Inv:(exists n,Y4O last n) /\ YfgU last hi/\ Ywx entry last hi).
{ induction Trace as[|s t v Path IH Guard Go Clock Run].
- split;[exists rank;exact Ranked|split;[exact Start|intros a H;reflexivity]].
- destruct IH as([n[(-> &Stop)|(h&fp&sp&root&fs&mode&C& ->)]] &Safe&Mem).
+change(eval s(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stop in Guard;injection Guard as<-;contradiction.
+destruct(YaHt(dec_clock s)t h fp sp root fs mode C Run)as(k&_&Next).
destruct(YfgW(dec_clock s)t h fp sp root fs mode hi C Safe Run)as(End&Keep).
split;[exists k;exact Next|split;[exact End|]].
intros a Fit;rewrite(Keep a Fit);exact(Mem a Fit). }
exact(proj2(proj2 Inv)).
Qed.
Theorem witness_decoder_high {F} (s:state 64 F)hp fp sp a:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->w2n sp<=w2n a ->Yb8d s(Yh guestFn__decode_witness_node_body)a(memory s a).
Proof.
intros M P O Fit;apply Yb8e.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold Yb8d.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Y4O entry(Yph(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yro;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbB(n2w 0) /\ Ya entry YeL(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros v t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry)by constructor.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:L.
- injection E as Eq _;subst res;destruct(Yb8c _ entry entry Rank Start _ _ L I)as[Bad _];discriminate Bad.
- destruct(Yb8c _ entry entry Rank Start _ _ L I)as[_ Path].
assert(Safe:YfgU entry(w2n sp)).
{ split;[exists sp;exact(conj(proj2(proj2 P))(N.le_refl _))|].
exists(n2w 0);split;[unfold entry,Ya,YbB;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|constructor]. }
pose proof(YfgX entry u _ _ Rank Safe Path a Fit)as Kept.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as _<-;exact Kept.
Qed.
Lemma YfgY {F} (s:state 64 F)hp fp sp a:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->w2n sp<=w2n a ->Yb8d s(Yh guestFn__decode_witness_node_mpt)a(memory s a).
Proof.
intros M P O Fit v t E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(e&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd&z&_&T& ->).
destruct(Yae8 _ _ _ _ _ _ _ _ _ _ _ T)as(vs&pc&ls&rt&rv&mid&L&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply YOg in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact(witness_decoder_high entry hp fp sp a M P O Fit _ _ Run)end.
Qed.
Lemma YfgZ {F} (s t:state 64 F)hp fp sp v a:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Ptr Ord E Fit.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e&y&_&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd&endst&_&T& ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(Yae8 _ _ _ _ _ _ _ _ _ _ _ T)as(vs&body0&ls0&sh&item&parsed&L0&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct(_&&_)%bool;[injection L0 as<- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>pose proof(YfgY entry hp fp sp a M Ptr Ord Fit _ _ Run)as Kept end.
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct(YbP _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(YdO _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbP _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YI _ _ _ _ Run M))in Look.
destruct(YaCq _ _ _ _ _ _ _ Look Ran)as[G Mem].
apply YOg in Finish;subst endst.
change(memory done0 a=memory s a);rewrite Mem;exact Kept.
Qed.
End QbId.
Module QbIe.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbId QT QU Qa1C Qa7M Qa7H Qaa QaK Qix QaN QQ Qax QaC QaZ QaNX QbC QtU QN Qa1 QaA Qar Qa0z Q53 Qlg Qa7K QgX QcL Qad Qa7D Qa0x Qa7N QaNV Qa1I Qsg Qa17 Qiw Qa71 Q7F Qa0X.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Definition Yfga {F} (s:state 64 F) :=Ya s go_key(n2w 0) /\ Ya s YeL(n2w 0) /\ exists c,Ya s(strlit "result")c/\ w2n c+32<=scratchStart.
Lemma Yfgb {F} (s t:state 64 F)hp fp sp root fs mode:Yro s hp fp sp root fs mode ->Ya s go_key(n2w 1) ->evaluate(snd YhK,s)=(None,t) ->Ya t go_key(n2w 1) \/Yfga t.
Proof.
intros C Go Run;pose proof C as(_&_&Ord&Top&Md&Ch&_&Cases).
destruct Cases as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- left;rewrite(YaH4 s Md)in Run;unfold Ya;rewrite(Ybg go_key YaH3 eq_refl s t None Run I);exact Go.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaA7 s Md Top)in Run.
destruct(Yc5 _ _ _ _ Run)as(w& [= <-] & ->);right.
unfold Yfga,Ya,YeL,go_key in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Md|exists child;split;[exact Res|destruct Ord as(_&Bound&_);lia]]].
+left;rewrite(YaFn s root Md Top(proj1 Ch))in Run;unfold Ya;rewrite(Ybg go_key YaFl eq_refl s t None Run I);exact Go.
- left;rewrite(YaHY s Md)in Run;unfold Ya;rewrite(Ybg go_key YRu eq_refl s t None Run I);exact Go.
Qed.
Theorem Yfgc {F} rank(s t:state 64 F)hp a:Y4O s rank ->heap_mark s hp ->Ya s go_key(n2w 1) ->scratchStart<=w2n a ->evaluate(witness_scan,s)=(None,t) ->exists child next,Ya t(strlit "result")child/\ a<>(child+n2w 24)%w/\ heap_mark t next/\ w2n hp<=w2n next.
Proof.
revert s t hp;induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s t hp Ranked Ptr Go Fit E.
destruct Ranked as[(-> &Stop)|(h&fp&sp&root&fs&mode&C& ->)].
- pose proof(Yb8U s _ _ _ Go Stop)as Eq;discriminate.
- assert(H:heap_mark s h)by exact(proj1(proj1(proj2 C)));unfold heap_mark in Ptr,H;rewrite Ptr in H;injection H as<-.
unfold witness_scan in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
change(eval s(fst YhK))with(eval s(Cmp NotEqual(Var Local go_key)(panLang.Const(n2w 0))))in E.
cbn[eval]in E;rewrite Go in E;cbn[word_cmp ValWord]in E.
destruct(clock s=?0)eqn:NoClock;[discriminate E|].
destruct(evaluate(snd YhK,dec_clock s))as[[res|]u]eqn:B.
+pose proof(YaUJ _ _ _ B)as Ok;destruct res;try contradiction;discriminate E.
+destruct(Yb88(dec_clock s)u hp fp sp root fs mode C B)as([next[U Rise]] &_).
destruct(Yfgb(dec_clock s)u hp fp sp root fs mode C Go B)as[On|(Off&Md&child&Res&Room)].
*destruct(YaHt(dec_clock s)u hp fp sp root fs mode C B)as(k&Lt&R).
destruct(IH k Lt u t next R U On Fit E)as(child&final&Result&Other&End&More).
exists child,final;repeat split;assumption||lia.
*change(evaluate(witness_scan,u)=(None,t))in E;rewrite(YaA8 u Off)in E;injection E as<-.
exists child,next;repeat split;[exact Res|intros Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(assert(scratchStart<=dimword 64)by(vm_compute;discriminate);lia);lia|exact U|exact Rise].
Qed.
Theorem Yfgd {F} (s:state 64 F)hp fp sp a:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->scratchStart<=w2n a ->Yb8j s(Yh guestFn__decode_witness_node_body)hp a.
Proof.
intros M P O Fit;apply Yb8k.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold Yb8j.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Y4O entry(Yph(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yro;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbB(n2w 0) /\ Ya entry YeL(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros v t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry)by constructor.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:L.
- injection E as Eq _;subst res;destruct(Yb8c _ entry entry Rank Start _ _ L I)as[Bad _];discriminate Bad.
- destruct(Yb8c _ entry entry Rank Start _ _ L I)as[_ Path].
assert(Go:Ya entry go_key(n2w 1))by(unfold entry,go_key,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yfgc _ entry u hp a Rank(proj1 P)Go Fit L)as(child&next&Res&Other&Ptr&Rise).
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Res in E;destruct(_<=?_)in E;[injection E as<- <-|discriminate].
exists child,next;repeat split;assumption||reflexivity.
Qed.
Lemma Yfge {F} (s:state 64 F)hp fp sp a:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->scratchStart<=w2n a ->Yb8j s(Yh guestFn__decode_witness_node_mpt)hp a.
Proof.
intros M P O Fit v t E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(e&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd&z&_&T& ->).
destruct(Yae8 _ _ _ _ _ _ _ _ _ _ _ T)as(vs&pc&ls&rt&rv&mid&L&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>destruct(Yfgd entry hp fp sp a M P O Fit _ _ Run)as(child&next&Val&Other&Ptr&Rise)end.
subst rv;lazymatch type of Tail with evaluate(_,?st)=_=>destruct(Yb8m st _(strlit "nd")child _ ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)as(-> & ->)end.
exists child,next;repeat split;assumption||reflexivity.
Qed.
Lemma Yfgf {F} (s t:state 64 F)hp fp sp v a:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->scratchStart<=w2n a ->exists child next,v=ValWord child/\ a<>(child+n2w 24)%w/\ heap_mark t next/\ w2n hp<=w2n next.
Proof.
intros M Ptr Ord E Fit.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e&y&_&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd&endst&_&T& ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(Yae8 _ _ _ _ _ _ _ _ _ _ _ T)as(vs&body0&ls0&sh&item&parsed&L0&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct(_&&_)%bool;[injection L0 as<- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>destruct(Yfge entry hp fp sp a M Ptr Ord Fit _ _ Run)as(child&next&Val&Other&Hp&Rise)end.
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct(YbP _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(YdO _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbP _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YI _ _ _ _ Run M))in Look.
destruct(YaCq _ _ _ _ _ _ _ Look Ran)as[G Mem].
subst item;lazymatch type of Finish with evaluate(_,?st)=_=>destruct(Yb8m st _(strlit "nd")child _ ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Finish)as(-> & ->)end.
exists child,next;repeat split;try assumption;try reflexivity.
change(heap_mark done0 next);unfold heap_mark;rewrite G,FLOOKUP_UPDATE;exact Hp.
Qed.
Lemma Yfgg {F} (s t:state 64 F)hp fp sp root a:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "nd")root ->scratchStart<=w2n a ->a<>(root+n2w 24)%w ->evaluate(YcRT,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M P O Nd Below Away E.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u& [= <-] &L&Run&Body& ->).
rewrite(proj1 M)in L.
destruct(YAE(n2w 32)pc ls rt(dec_clock s)z hp fp sp v(proj1 M)P O L Run)as(-> &Room&Pt&Ot&Mem).
destruct(Ya5 _ _ _ _ Body)as(mid&Copy&Store).
set(start:=set_var(strlit "h") (ValWord hp) (set_locals(locals s)z))in*.
assert(H:Ya start(strlit "h")hp)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:Ya start(strlit "nd")root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(C:code start=Yi)by exact(proj1(YI _ _ _ _ Run M)).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
destruct(copy_call_range start mid(Var Local(strlit "h")) (Var Local(strlit "root_hash")) (panLang.Const(n2w 32))hp 32 C H eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt(Yac hp(n2w 32)));lia)Copy)as(Loc&Preserve).
assert(R':Ya mid(strlit "nd")root)by(unfold Ya;rewrite Loc;exact R).
assert(H':Ya mid(strlit "h")hp)by(unfold Ya;rewrite Loc;exact H).
destruct(YbT mid u _(Var Local(strlit "h"))_ _(Ybj _ _ _ _ R')H' Store)as(_&_&Other).
change(memory u a=memory s a);rewrite Other by exact Away;rewrite Preserve by(right;destruct Ot as(_&Bound&_);lia).
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma Yfgh {F} (s t:state 64 F)hp fp sp root a v:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "nd")root ->scratchStart<=w2n a ->a<>(root+n2w 24)%w ->evaluate(Seq YcRX(panLang.Return(Var Local(strlit "nd"))),s)=(Some(panSem.Return v),t) ->memory t a=memory s a.
Proof.
intros M P O Nd Fit Away E.
assert(Fall:forall(u z:state 64 F)w,evaluate(YcRX,u)<>(Some(panSem.Return w),z)).
{ intros u z w R;exact(YiM YcRX eq_refl _ _ _ R). }
destruct(YdO _ _ _ _ _ Fall E)as(mid&Prefix&Ret).
apply YOg in Ret;subst t;change(memory mid a=memory s a).
unfold YcRX in Prefix;rewrite evaluate_eqn in Prefix;cbn[evaluate_body]in Prefix.
destruct(eval s _)as[[[w]| | ]|];try discriminate Prefix;destruct(negb _).
- exact(Yfgg s mid hp fp sp root a M P O Nd Fit Away Prefix).
- rewrite evaluate_eqn in Prefix;injection Prefix as<-;reflexivity.
Qed.
Theorem Yfgi {F} (s t:state 64 F)hp fp sp v a:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M P O E Fit.
assert(HighAddr:scratchStart<=w2n a)by(destruct O as(_&_&B&C&_);lia).
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&empty&z&u&Args&L&Run&Rest& ->).
rewrite(proj1 M)in L.
assert(Pre:QtU.framed s(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(YaFd _ _ _ _ L s _ z hp fp sp empty Pre Run)as Post.
destruct(Y8F _(panLang.Return(panLang.Const(n2w 0)))_ _ _ _ eq_refl Rest)as[Early|DB].
- rewrite evaluate_eqn in Early;cbn[evaluate_body eval]in Early;destruct(_<=?_)in Early;try discriminate Early;injection Early as _<-.
exact(proj2(proj2(proj2(proj2 Post)))a Fit).
- destruct(Ybd _ _ _ _ _ _ _ _ DB)as(vs1&pc1&ls1&rt1&r&looked&u1&A1&L1&R1&Next& ->).
cbn[set_var set_locals code]in L1;rewrite(proj1(proj1 Post))in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(YaFf _ _ _ _ L1 s entry looked hp fp sp r Post R1)as PostDB end.
destruct PostDB as(M1&O1&P1&Below&High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _(proj1 M1)Next)as Decode end.
destruct(Ybd _ _ _ _ _ _ _ _ Decode)as(vs2&pc2&ls2&rt2&nd&parsed&u2&A2&L2&R2&Cache& ->).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L2;cbn[set_var set_locals code]in L2;rewrite(proj1 M1),D in L2;destruct(_&&_)%bool;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(node_entry:=entry)in R2 end.
pose proof(YfgZ node_entry parsed hp fp sp nd a M1 P1 O1 R2 Fit)as Keep.
destruct(Yfgf node_entry parsed hp fp sp nd a M1 P1 O1 R2 HighAddr)as(root&next& -> &Other&H&Rise).
destruct(YaeA node_entry parsed hp fp sp _ M1 P1 O1 R2)as(h&Pt&Ot).
unfold heap_mark in H;rewrite(proj1 Pt)in H;injection H as<-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Nd:Ya start(strlit "nd")root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yfgh start u2 h fp sp root a v(YI _ _ _ _ R2 M1)Pt Ot Nd ltac:(lia)Other Cache)as End.
change(memory u2 a=memory s a);rewrite End;change(memory parsed a=memory s a);rewrite Keep;exact(High a Fit).
Qed.
End QbIe.
Module QbIf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbFc QayU Qcr QDU QcC QbIe Qat Qaj FirstDirectRows QQ Qar QKu Qann Qr8 QaB Qjy QFs QN QT Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem Yfgj {F}(e t:state 64 F)hp fp sp ws item v:mapped e ->YaH e hp fp sp ->YbD hp fp sp ->sourceBase<=w2n ws ->YbY e hp ws item ->evaluate(Yh guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->Ywx e t(w2n sp).
Proof.
intros M P O Ws Cache Run a High.
destruct trie_tables as(Tdec&Tset&Rget).
unfold guestFn_ws_storage_trie in Run;cbn[Yh]in Run.
destruct(YdMH _ _ _ _ e t _ Run ltac:(discriminate))as(val&u&Ev&_&Run1&Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as<-.
set(e1:=set_var(strlit "t")(ValWord(Yo item))e)in*.
destruct(YdrM _ _ _ _ _ e1 u v Run1)as(b1&ls1&rt1&mv&mid&last&En1&G1&Edge1&Tail1&Eu).
destruct(reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1&Gm1&Dm1&Bm1&Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in*end.
assert(Mn1:Yx n1=Yx e)by(unfold n1,Yx;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=Yi)by exact Cm1.
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(YgH(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
subst t u;change(memory u1 a=memory e a).
rewrite(f_equal fst Du:memory u1=memory n1);rewrite(f_equal fst Mn1:memory n1=memory e);reflexivity.
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _|-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as<-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(YdrM _ _ _ _ _ n1 last v Tail1)as(b2&ls2&rt2&nv&mid2&last2&En2&G2&Edge2&Tail2&Elast).
destruct(YdG n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)as(o2&Eb2&_&_);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in*.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:YaH e2 hp fp sp)by(unfold YaH in*;rewrite Ge2;exact P).
assert(Cache2:YbY e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(YeMV e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop&Pstop&Span&CacheM).
pose proof(YI _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in*end.
assert(Cn2:code n2=Yi)by exact(proj1 Mm2).
pose proof(fun Hf=>YaG _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3&Dc&Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3&ls3&rt3&v3&z3&En3&Run3&Eu3).
destruct(YdG n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)as(ot&Eb3&Eot&Hot);subst b3.
destruct(YdG n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)as(ok&_&Eok&Hok).
destruct(YdG n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)as(ov&_&_&Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(Yo item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
cbn[eval lookup_kvar]in Eot;rewrite Lt in Eot;injection Eot as<-.
set(e3:=set_locals ls3(dec_clock n2))in*.
assert(Me3:mapped e3)by exact Mm2.
destruct(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM)as(_&_&_&_&Ready).
assert(Bound:w2n Yy<=w2n a)by(change(scratchStart<=w2n a);destruct O as(_&_&Fp&Sp&_);lia).
pose proof(YOh e3 z3 stop item ok ov v3(YaQ e3 stop item Ready)Pstop(proj2 Span)Me3 Hot Hok Hov Run3 a Bound)as Keep.
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(YgH(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(YI _ e3 _ _ Run3 Me3)))Rt)as Dr end.
subst t u last u3.
change(memory last2 a=memory e a);rewrite(f_equal fst Dr:memory last2=memory(set_locals(locals n2)z3)).
change(memory z3 a=memory e a);rewrite Keep.
change(memory mid2 a=memory e a);rewrite(Yfgi e2 mid2 hp fp sp nv a Me2 P2 O G2 High).
exact(f_equal(fun m=>m a)(f_equal fst Mn1:memory n1=memory e)).
Qed.
End QbIf.
Module QbIg.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qax Qad QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaDd QbX Qap QaA Qbe.
Import Parameters.
Import QaDe QaDf.
Definition outside_header(frame:heap_assertion)(base:word 64)(size:N):=forall a,cells frame a ->w2n a<w2n base \/w2n base+size<=w2n a.
Definition Yfgk {F} (header:mlstring)size names p:=forall(s t:state 64 F)base hp ret frame,code s=Yi ->Ya s header base ->YAw names s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n base+size<=w2n hp ->w2n hp<=w2n Yy ->evaluate(p,s)=(Some(panSem.Return ret),t) ->outside_header frame base size ->holds frame(memory s) ->holds frame(memory t).
Lemma Yfgl {F} header size names key e p:key<>header ->@Yfgk F header size(key::names)p -> @Yfgk F header size names(Dec key One e p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(Ybja _ _ _ _ _ _ Run)as(w&u&Tail&Mem);rewrite Mem.
apply(Next(set_var key(ValWord w)s)u base hp ret frame C(YbjZ _ _ _ _ _ Diff Pointer) (YbjY _ _ _ _ Scalars)Hp Floor Limit Tail Below Saved).
Qed.
Lemma Yfgm {F} header size names key args p:key<>header ->@Yfgk F header size(key::names)p -> @Yfgk F header size names(DecCall key One(strlit "alloc")args p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(YbjT _ _ _ _ s t ret C Run)as(fresh&bytes&alloc&u&H&Fit&High&M&Ca&G&Arg&Tail& ->).
rewrite Hp in H;injection H as Eq;subst fresh;specialize(Fit Limit).
set(v:=set_locals(locals s)alloc)in*;set(entry:=set_var key(ValWord hp)v)in*.
change(holds frame(memory u)).
apply(Next entry u base(Yac hp bytes)ret frame Ca(YbjZ _ _ _ _ _ Diff Pointer) (YbjY _ _ _ _ Scalars));try assumption.
- change(FLOOKUP(globals alloc)(strlit "heap_ptr")=Some(ValWord(Yac hp bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- lia.
- unfold entry,v;change(holds frame(memory alloc));now rewrite M.
Qed.
Lemma Yfgn {F} header size names off e p:w2n off+8<=size ->scalar_field names e=true ->@Yfgk F header size names p -> @Yfgk F header size names(Seq(Store(Op Add[Var Local header;Const off])e)p).
Proof.
intros Offset Scalar Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
destruct(YaAH _ _ _ Scalar Names)as(v&V).
assert(A:eval s(Op Add[Var Local header;Const off])=Some(ValWord(base+off)%w))by exact(Ybj s header base off Ptr).
destruct(YdO _ _ _ _ _(YnG(Store(Op Add[Var Local header;Const off])e)eq_refl)Run)as(u&Store&Tail).
rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;rewrite A,V in Store.
cbn[ValWord flatten mem_stores]in Store;unfold mem_store in Store.
destruct(classical_dec _)in Store;[injection Store as<-|discriminate Store].
set(u:=set_memory(combin.UPDATE(base+off)%w v(memory s))s)in*.
refine(Next u t base hp ret frame C Ptr Names Heap Floor Hi Tail Below _).
eapply holds_local;[|exact Hold].
intros a T;unfold u;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Alias|];[|reflexivity].
exfalso;specialize(Below a T);subst a.
unfold word_add in Below;rewrite w2n_n2w,N.mod_small in Below;[lia|pose proof(w2n_lt Yy);lia].
Qed.
Lemma Yfgo {F} header size names e:@Yfgk F header size names(panLang.Return e).
Proof.
intros s t base hp ret frame C Ptr Fields Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e);[destruct(_<=?_)|];try discriminate Run.
injection Run as _<-;exact Hold.
Qed.
Lemma Yfgp {F} header size names key g(constant:word 64)p:key<>header ->@Yfgk F header size names p -> @Yfgk F header size names(Seq(If g(Assign Local key(Const constant))panLang.Skip)p).
Proof.
intros Diff Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|];try discriminate Run.
destruct(negb _)in Run.
- rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body eval]in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate].
assert(Scalars:YAw names(set_var key(ValWord constant)s)).
{ intros k In;apply(YbjY names key s constant Names k);right;exact In. }
exact(Next(set_var key(ValWord constant)s)t base hp ret frame C(YbjZ _ _ _ _ _ Diff Ptr)Scalars Heap Floor Hi Run Below Hold).
- rewrite(evaluate_eqn panLang.Skip)in Run;exact(Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold).
Qed.
Lemma Yfgq {F} header names bytes tail(s t:state 64 F)hp ret frame: @Yfgk F header(w2n bytes)names tail ->code s=Yi ->YAw names s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(DecCall header One(strlit "alloc")[Const bytes]tail,s)=(Some(panSem.Return ret),t) ->outside_header frame hp(w2n bytes) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Frame C Names Hp Limit Run Below Safe.
destruct(YbjT _ _ _ _ s t ret C Run)as(base&size&mid&fin&H&Fits&Hi&Mem&Code&G&Args&Tail& ->).
rewrite Hp in H;injection H as Eq;subst base.
change(Some[ValWord bytes]=Some[ValWord size])in Args;injection Args as Eq;subst size.
set(v:=set_locals(locals s)mid)in*;set(entry:=set_var header(ValWord hp)v)in*.
change(holds frame(memory fin)).
apply(Frame entry fin hp(Yac hp bytes)ret frame Code);try assumption.
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(header=header));congruence.
- intros k In;apply(YbjY names header v hp Names k);right;exact In.
- unfold entry,v;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Fits Limit).
- unfold entry,v;change(holds frame(memory mid));now rewrite Mem.
Qed.
Lemma Yfgr {F}: @Yfgk F(strlit "t") (w2n Ybjh)[strlit "key_len";strlit "cap"]Ybji.
Proof.
cbv[Ybji Yh guestFn_htab_new body].
repeat first[solve[apply Yfgo]|apply Yfgp;[discriminate|]|apply Yfgl;[discriminate|]|apply Yfgm;[discriminate|]|apply Yfgn;[vm_compute;discriminate||reflexivity|vm_compute;reflexivity|]].
Qed.
Theorem Yfgs {F} (s t:state 64 F)hp key_len cap ret frame:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "key_len")key_len ->Ya s(strlit "cap")cap ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->outside_header frame hp(w2n Ybjh) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Key Cap Run Below Safe;rewrite new_table_entry in Run.
apply(Yfgq(strlit "t") [strlit "key_len";strlit "cap"]Ybjh Ybji s t hp ret frame Yfgr C);try assumption.
intros k[<-|[<-|[]]];[exists(panSem.Word key_len);exact Key|exists(panSem.Word cap);exact Cap].
Qed.
End QbIg.
Module QbIh.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qae Qa0 Qdq QaT Qbm QQ QJ Qab QU QT QN QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC Qaws Qawu QVv QUI Qcq Qab.
Import Parameters SourceSemantics.
Import QaQ Qawx.
Import QfT Qde Qv1 QhU QgU Qqd QaA Qmv.
Import list.
Import extra.
Local Opaque evaluate Yi.
Definition Yfgt(e:exp 64):prog 64:=Call(Some(None,None))(strlit "htab_set") [Var Local(strlit "written");e;Const(n2w 1)].
Theorem Yfgu {F}(s t:state 64 F)tab stop e:mapped s ->Ya s(strlit "written")tab ->Yzs s tab stop 20 24 ->evaluate(Yfgt e,s)=(None,t) ->globals t=globals s/\ locals t=locals s/\Yn t stop/\ YJk t stop tab 20 24(Yxb YBT tab 24) /\ forall a,w2n a+8<=w2n tab \/w2n stop<=w2n a ->memory t a=memory s a.
Proof.
intros M W(Hp&Al&Size&New)Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");e;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite W in Args;destruct(eval s e)as[val|]eqn:Read in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:B in Look;[|discriminate Look].
injection Look as P L R;subst p ls rt.
apply Bool.andb_true_iff in B as[_ Sh];apply bool_decide_spec in Sh.
inversion Sh as[|a b rest vals E S];subst;inversion S as[|a b rest vals Shape Tail];subst.
destruct(QbX.YfI val(eq_sym Shape))as(k& ->).
match type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(T:Ya en(strlit "t")tab/\Ya en(strlit "key")k/\Ya en(strlit "value")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct T as(T&K&V).
destruct(Ybmh en u tab stop 20 24 YBT k(n2w 1)rv New ltac:(intros b len H;contradiction)Hp(proj2 Size)M T K V Body)as(Ptr&Ready&_).
destruct New as(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&Sep).
assert(Ix:w2n(n2w 1:word 64)<=2*half)by(change(1<=2*half);lia).
assert(Pos:w2n(n2w 0:word 64)<2*half)by(change(0<2*half);lia).
pose proof(proj1(YbXP en u tab _ 20 24 ks ns ord _ _(Word(n2w 1))rv M T V Empty Head Ix Pos Lay Body))as G.
split;[exact G|split;[reflexivity|split;[exact Ptr|split;[exact Ready|]]]].
intros addr Outside;apply(YbdC en u tab _ 20 24 ks ns ord _ _(Word(n2w 1))rv M T V Empty Head Ix Pos Lay Body).
unfold Y5Y;lia.
Qed.
End QbIh.
Module QbIi.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qae Qa0 Qdq QaT Qbm QQ QG QJ Qab QU QT QN Qag QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC Qaws Qawu QVv QUI Qbh QaEj Qcq Qawm Qag Qab.
Import Parameters SourceSemantics.
Import QaQ QbIg Qawx QfO QtS Qht.
Theorem Yfgv {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns hp rv:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->Yn s hp ->sourceBase<=w2n hp ->Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "cap")(n2w 8) ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return rv),t) ->rv=ValWord hp/\(exists stop,Yzs t hp stop 20 24) /\ scan t/\ forall a,w2n a+8<=w2n hp \/w2n hp+88<=w2n a ->memory t a=memory s a.
Proof.
intros scan M Gr Own H Low K C Run.
pose proof(proj1(proj1 Gr))as(h&os&fs&warm&Ptr&A&Hi&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Y6v s t hp 20 24 4 rv M H Low Hi A ltac:(vm_compute;reflexivity)K C Run)as(Id&top&New).
pose proof New as(End&Al&Size&_).
pose proof(Ybo2 s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact Id|split;[now exists top|split;[|intros a[Before|After];[exact(Keep a Before)|]]]].
2:{ exact(Yfgs s t hp _ _ rv(Yjx a(memory s a)) (proj1 M)H Hi K C Run(fun x Eq=>or_intror(eq_ind_r(fun y=>w2n hp+88<=w2n y)After Eq))eq_refl). }
refine(Yene s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp top 48 ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own H End Al ltac:(lia)_ D B _).
- intros key InK;pose proof((proj1(forallb_forall _ _))YeGd key InK)as E.
apply Bool.andb_true_iff in E as[Closed Checked];exact(Yao key _ Closed(_,s)(proj1 M)Checked _ _ Run).
- intros a Fit _;exact(Keep a Fit).
Qed.
Import list.
Import extra.
Definition Yfgw:list(exp 64):=[Const(n2w 20);Const(n2w 8)].
Local Opaque evaluate Yi.
Lemma Yfgx {F}(s:state 64 F)p ls rt:code s=Yi ->QJ.entry_call s(strlit "htab_new")Yfgw p ls rt ->p=Yh guestFn_htab_new/\Ya(set_locals ls(dec_clock s))(strlit "key_len")(n2w 20) /\ Ya(set_locals ls(dec_clock s))(strlit "cap")(n2w 8).
Proof.
intros C(vs&Args&Look&_).
cbn[Yfgw extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite C in Look. rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as P L R. subst p ls rt.
split;[reflexivity|split];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Yfgy {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns p ls rt rv:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg in mapped s ->scan(set_locals ls(dec_clock s)) ->owns fence(w2n first-w2n fence) ->QJ.entry_call s(strlit "htab_new")Yfgw p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->exists hp stop,Yn s hp/\rv=ValWord hp/\Yzs t hp stop 20 24/\scan t/\ forall a,w2n a+8<=w2n hp \/w2n hp+88<=w2n a ->memory t a=memory s a.
Proof.
intros scan M Gr Own Enter Run.
destruct(Yfgx s p ls rt(proj1 M)Enter)as(-> &K&C).
pose proof(proj1(proj1 Gr))as(hp&os&fs&warm&Ptr&_).
destruct(YeGD _ bs tx msg fence first owns(proj1(proj1 Gr)))as(h&row&d&ac&sc&H&_&_&_& (Base&Width&Wide&Rep) &_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YcE _ hp _ _ _ _ Rep Base Wide(Yo row)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
match type of Run with evaluate(_,?en)=_=>destruct(Yfgv en t bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns hp rv M Gr Own Ptr ltac:(lia)K C Run)as(Id& (stop&New) &Scan&Keep)end.
exists hp,stop;exact(conj Ptr(conj Id(conj New(conj Scan Keep)))).
Qed.
End QbIi.
Module QbIj.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qae Qa0 Qdq QaT Qbm QQ QG QJ Qab QU QT QN Qag QpZ.
Open Scope N_scope.
Import Qkv QdO Qb5 QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC Qaws Qawu QVv QUI Qcq Qag Qab.
Import Parameters SourceSemantics.
Import QaQ Qawx QfO QtS Qht.
Import QbIi Qmx Ql4.
Local Opaque evaluate Yi.
Local Example constructor_safe:evm_safe_callee 4(strlit "htab_new")=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yfgz {F}(s t:state 64 F):=forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Theorem Yfh0 {F} root(start s t:state 64 F)key q raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg in let binding:=DecCall key One(strlit "htab_new")Yfgw q in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->reached root start binding s ->evaluate(binding,s)=(YdZ raised ret,t) ->exists hp stop next last,Yn s hp/\Ya next key hp/\Yzs next hp stop 20 24/\scan next/\ reached root start q next/\evaluate(q,next)=(YdZ raised ret,last) /\Yj t=Yj last/\ Yfgz s next/\(forall k,k<>key ->FLOOKUP(locals next)k=FLOOKUP(locals s)k) /\ forall a,w2n a+8<=w2n hp \/w2n hp+88<=w2n a ->memory next a=memory s a.
Proof.
intros scan binding M Seed Own At Run.
destruct(Yd6k raised root start s t key One _ _ q ret(proj1 M) (Yn9 4 _ constructor_safe)At Run)as(vs&p&ls&rt&val&mid&last&Args&Look&Call&E&Next&Tail&Frame).
assert(Tick:clock s<>0).
{ intro Z;unfold binding in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;destruct raised;discriminate. }
assert(Ent:QJ.entry_call s(strlit "htab_new")Yfgw p ls rt)by(exists vs;auto).
set(en:=set_locals ls(dec_clock s))in*.
assert(Same:forall(x y:state 64 F),mapped x ->memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->scan x ->scan y).
{ intros x y Mx Mem G D B;exact(Yz2 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mx Mem G D B Own). }
destruct(Yfgy s mid bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns p ls rt val M(Same s en M eq_refl eq_refl eq_refl eq_refl Seed)Own Ent E)as(hp&stop&H& -> &New&Gr&Keep).
set(next:=set_var key(ValWord hp)(set_locals(locals s)mid))in*.
exists hp,stop,next,last;split;[exact H|split].
- unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split;[exact New|split;[exact(Same mid next(YI _ en _ _ E M)eq_refl eq_refl eq_refl eq_refl Gr)|]].
split;[exact Next|split;[exact Tail|split;[exact Frame|split]]].
+destruct(Yfgx s p ls rt(proj1 M)Ent)as(-> &_).
intros k I;pose proof((proj1(forallb_forall _ _))YeGd k I)as Q.
apply Bool.andb_true_iff in Q as[A B];exact(Yao k _ A(_,en)(proj1 M)B _ _ E).
+split;[|exact Keep].
intros k Ne;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QbIj.
Module QQs.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qae Qa0 Qdq QaT Qbm QQ QJ Qab QU Qad QT QN QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC Qaws Qawu QVv QUI Qcq Qab.
Import Parameters SourceSemantics.
Import QaQ Qawx.
Import Qde Qv1 QhU QgU Qqd QaA Qmv.
Import list.
Import extra.
Import QbIh QbIj QcH Qeg Q9T Qb98 QhX Qcb Qfj QbI.
Local Opaque evaluate Yi.
Definition YnM:word 64:=n2w 88.
Definition Yfh1 {F}(s:state 64 F)tab:=YQ9 s YnM tab 20 24.
Lemma Yfh2 {F}(s:state 64 F)tab stop:Yn s stop ->aligned 3 stop ->w2n stop<=w2n Yy ->sourceBase<=w2n tab ->YJk s stop tab 20 24(Yxb YBT tab 24) ->Yfh1 s tab.
Proof.
intros Hp Al Hi Base(ks&ns&ord&half&pos&next&_&Ready&Range&Count&Min&Ak&An&Ao&End).
apply(Yej9 s stop YnM tab 20 24);try assumption.
exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Range(conj Count(conj Min(conj Ak(conj An(conj Ao End)))))))].
intros b len(-> & ->);pose proof Ready as(((Ranges&KeyStart&KeyEnd&_) &_) &_).
destruct Ranges as(NodeStart&NodeEnd&OrderEnd).
unfold YoY,YU;change(w2n YnM)with 88;change sourceBase with 2701131776 in Base;lia.
Qed.
Theorem Yfh3 {F}(s t:state 64 F)tab ptr e:mapped s ->Ya s(strlit "written")tab ->eval s e=Some(ValWord ptr) ->sourceBase<=w2n ptr ->w2n ptr+27<=w2n tab ->Yfh1 s tab ->evaluate(Yfgt e,s)=(None,t) ->Yfh1 t tab/\ Yfgz s t/\ locals t=locals s/\ (exists hp top,Yn s hp/\Yn t top/\w2n hp<=w2n top) /\ forall a,w2n a+8<=w2n tab \/w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M W Key Lower Upper State Run.
assert(Fit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt tab);lia).
assert(Cover:forall a,YcI ptr 20 a ->YD YnM(w2n tab-w2n YnM)a).
{ intros a(j&J& ->);unfold YD;rewrite(YoW ptr 20 j Fit J);change(w2n YnM)with 88;change sourceBase with 2701131776 in Lower;pose proof(N.div_mod(w2n ptr+j)8 ltac:(discriminate));pose proof(N.mod_lt(w2n ptr+j)8 ltac:(discriminate));lia. }
destruct(YejA s t(strlit "written")e YnM tab ptr 20 24 3 M Run W Key ltac:(lia) (Ybc9 _(or_introl eq_refl))eq_refl ltac:(lia) (N.le_refl 88)ltac:(change(w2n YnM)with 88;change sourceBase with 2701131776 in Lower;lia)Fit Cover State)as(St&Low&Grow&Loc&Dom&Byte&Code&Names).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");e;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite W,Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as P L R;subst p ls rt.
match type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(T:Ya en(strlit "t")tab/\Ya en(strlit "key")ptr/\Ya en(strlit "value")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct T as(T&K&V).
split;[exact St|split].
- intros k InK;destruct InK as[<-|[<-|[<-|[<-|[]]]]];try(apply Names;unfold Yha;cbn[List.In];tauto).
apply(YcyX en u rv(proj1 M)Body);unfold Yys;cbn[List.map List.In];tauto.
- split;[exact Loc|split;[exact Grow|]].
intros a[Below|High].
+destruct(N.le_gt_cases 88(w2n a))as[InRange|Out].
*apply Low;unfold YD;change(w2n YnM)with 88;lia.
*assert(Bad:~memaddrs en a).
{ change(~memaddrs s a);rewrite(proj2 M);intros Inside;pose proof(proj1(YDy a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia. }
exact(Yf1g en u _ _ a(proj1 M)Bad(YaxL _ _ _ _ Fn)Body).
+destruct State as(hp&ar&H&Al&Lim&Ct&Sep).
destruct Ct as(Min&Ak&An&Ao&End& [(Lay&Head&Empty)|(pos&next&Ready&Range&Count)]).
*apply(YbdC en u tab(n2w 1)20 24(array_keys ar) (array_nodes ar) (array_order ar) (n2w 0) (Yde ar) (Word(n2w 1))rv M T V Empty Head ltac:(change(1<=2*array_half ar);lia)ltac:(change(0<2*array_half ar);lia)Lay Body);unfold Y5Y;lia.
*pose proof Ready as(((Ranges&_) &_) &_);destruct Ranges as(Lo&Mid&Hi).
exact(YcQM en u tab hp _ _ _ pos 20 24 _ next(Word(n2w 1))ptr rv Ready(proj1 Range)(proj2 Range)ltac:(lia)ltac:(change(2<=2*array_half ar);lia)H ltac:(lia)Lim M T V K(Ybc9 _(or_introl eq_refl))Body a High).
Qed.
End QQs.
Module QKD.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qmv QQs Qcq Qat QbV QdY Qa9 Qeg Qae Qad.
Open Scope N_scope.
Definition auth_row tab a:=Build_table_instance tab 20 3 a.
Definition Yjf {F}(s:state 64 F)written second:=exists hp a b,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ Yeq s hp(Yur YnM written) [auth_row written a;auth_row second b].
Theorem Yfh4 {F}(s:state 64 F)written second stop:sourceBase<=w2n written ->w2n written+88<=w2n second ->YCT s YnM written 20 24 second ->Yzs s second stop 20 24 ->Yjf s written second.
Proof.
intros Base Order(hp&a&H&Al&Max&First&Apart&End)New.
pose proof(created_state s YnM second stop 20 24 New ltac:(change(w2n YnM)with 88;change sourceBase with 2701131776 in Base;lia))as(hp2&b&H2&_&_&Second&_).
unfold Yn in H,H2;rewrite H in H2;injection H2 as<-.
set(x:=auth_row written a);set(y:=auth_row second b);exists hp,a,b;split;[exact H|split;[exact Al|split;[exact Max|]]].
change(Yeq s hp(Yur YnM written)[x;y]).
assert(Wid:YlI 20)by exact(Ybc9 _(or_introl eq_refl)).
assert(Wide:8<=24)by lia.
assert(B2:sourceBase<=w2n second)by lia.
assert(X:YaB s hp x)by exact(conj Base(conj Wid(conj Wide First))).
assert(Y:YaB s hp y)by exact(conj B2(conj Wid(conj Wide Second))).
assert(Ax:Yau(Yur YnM written)x).
{ apply(proj2(YfV _ _));intros d k(-> & ->);exact Apart. }
assert(Lo:w2n YnM<=w2n written)by(change(w2n YnM)with 88;change sourceBase with 2701131776 in Base;lia).
assert(Ay:Yau(Yur YnM written)y).
{ intros d k c len(-> & ->)Seg;left;pose proof(proj1(Ydw s hp y c len Y Seg))as Low;change(w2n second<=w2n c)in Low;lia. }
assert(XY:Yau(YV x)y).
{ intros d k c len Sd Sc;left;pose proof(End d k Sd);pose proof(proj1(Ydw s hp y c len Y Sc))as Low;change(w2n second<=w2n c)in Low;lia. }
split.
- intros z[<-|[<-|[]]];auto.
- intros z v[<-|[<-|[]]][<-|[<-|[]]]Ne;try contradiction;auto using YCx.
Qed.
Theorem Ywj {F}(s t:state 64 F)written second hp top:Yjf s written second ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n written<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->w2n written<=w2n second ->Yjf t written second.
Proof.
intros(h&a&b&H&A&Cap&Gr)Hp Top Al Sz Dom Byte Mem Order.
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exists top,a,b;split;[exact Top|split;[exact Al|split;[lia|]]].
apply(YyO s t hp top _ _ Gr(proj1 Sz)Dom Byte).
intros row d k cell Row Seg(Lo&Hi);pose proof(proj1(proj1 Gr row Row))as Ready.
destruct(Ydw s hp row d k Ready Seg)as(Low&End).
apply Mem;[|lia];destruct Row as[<-|[<-|[]]];cbn[auth_row Yo]in Low;lia.
Qed.
Lemma Yv7 {F}(s:state 64 F)written second hp:Yjf s written second ->Yn s hp ->w2n written+88<=w2n hp.
Proof.
intros(h&a&b&H&A&Cap&Gr)Hp;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exact(proj2(Ydw s hp(auth_row written a)written 88(proj1(proj1 Gr _(or_introl eq_refl)))(or_introl(conj eq_refl eq_refl)))).
Qed.
End QKD.
Module QbIk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qa9 Qmv Qad Qae QJ Qjy Q8O Qav QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qab QN QJ.
Import lemmas.
Import QaT.
Import QbH Qci Qlc QaI Qce Qaq Qme Qe3 Qfd QaS Qav SiteTracker QJ.
Definition YxB:=Yh guestFn_ws_get_account_optional.
Example witness_frontier_checks:check_marks[]YxB=true/\ Yg8 YxB=true/\ excludes_site Ynb Yno YxB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfh5 {F}(s t:state 64 F)hp out:code s=Yi ->base_addr s=n2w sourceBase ->Yn s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(YxB,s)=(out,t) ->Yb2c out ->exists top,Yn t top/\ aligned 3 top/\ w2n hp<=w2n top<=w2n Yy.
Proof.
intros C Base H Low A Cap Run Resume.
destruct witness_frontier_checks as(Marks&Pure&No).
assert(Init:YgZ s).
{ exists hp;split;[exact H|split;[exact Low|split;[exact Cap|exact A]]]. }
assert(Rel:YXK YxB s 0).
{ apply(Yb2p YxB s C Marks);intros lower Old key sh tail st Visit Bound.
exact(YbLe YxB s lower C Base Old Init Pure _ st Visit eq_refl Bound). }
destruct(YxZ YxB s 0 C Base Rel(YxB,s) (reached_root _ _)Pure _ t Run Resume(N.le_0_l _)Init)as(top&Top&_&_&Al).
assert(Floor:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YGM _ _ _ _ _ C Marks Pure No Floor Run Resume)as(h&Ptr&Size).
rewrite Top in Ptr;injection Ptr as<-;exists top;auto.
Qed.
End QbIk.
Module QbIl.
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
Import QaD QOS Qas QEo QjU Qb2 QZ QT QEW Qa4 Qx5 Qeu FirstDirectRows QCJ QKZ QQ4 QwW QD2 QKm QFl Qaa Qap QpM QnC QgJ QJy QQ Qba Qhl Qax QaC Qkm Qaq Qbv QjJ Qb9r Qbh QaJ QN Qau QCK Qat QsA SiteTracker Qaz Qbz QIJ QaT Qfu QcU QaA Qad QC5.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Import Q1K Qju.
Section Sload.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64).
Definition sinv(x:state 64 F):=mapped x/\Yak x bs pl rows n bo arr tx log builder msg fence first/\ (FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) /\Ybi x ev msg.
Hypotheses(M:mapped h)(Rh:Yak h bs pl rows n bo arr tx log builder msg fence first) (Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))(Fr:YH ev)(Links:Ybi h ev msg) (Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))(K88:88<=w2n kb)(KB:w2n kb+128<=w2n bs) (Sk:FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)))(Order:Yaj bs tx).
Definition link_cell(a:word 64):=a=(ev+n2w 168)%w \/a=(ev+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w.
Lemma links_keep(x y:state 64 F):Ybi x ev msg ->(forall a,link_cell a ->memory y a=memory x a) ->Ybi y ev msg.
Proof.
intros(L1&L2)K;unfold Ybi,load_table in*.
rewrite(K(ev+n2w 168)%w ltac:(left;reflexivity)),(K(ev+n2w 176)%w ltac:(right;left;reflexivity)), (K(msg+n2w 152)%w ltac:(right;right;left;reflexivity)),(K(msg+n2w 160)%w ltac:(right;right;right;reflexivity));split;assumption.
Qed.
  Lemma link_bounds a:link_cell a ->w2n tx<=w2n a/\(w2n a=w2n ev+168 \/w2n a=w2n ev+176 \/w2n a+8<=w2n ev).
Proof.
pose proof Rh as(hp&_&_&_&Py&_&Hy&BsTx&TxF&FM&MF&FH&_).
pose proof(Yuu ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi;change scratchStart with 2952790016 in EvLo.
rewrite YGa in Hy.
intros[->|[->|[->| ->]]];rewrite Yq by(first[change(dimword 64)with 18446744073709551616;lia|pose proof(w2n_lt first);lia]);lia.
Qed.
Lemma rfq_of(x:state 64 F):Yak x bs pl rows n bo arr tx log builder msg fence first ->rfq x bs pl rows n bo arr tx log builder msg fence first(YDg ev kb).
Proof. intros Rx;exact(YRO x _ _ _ _ _ _ _ _ _ _ _ _ ev kb(YRN x _ _ _ _ _ _ _ _ _ _ _ _ _ Rx(YRM x _ _ _ _ _ _ _ _ _ _ _ _ _ K88 KB))). Qed.
  Lemma sinv_step(x t:state 64 F)(W:word 64->Prop):sinv x ->code t=Yi ->globals t=globals x ->memaddrs t=memaddrs x ->be t=be x -> (forall a,~W a ->memory t a=memory x a) ->(forall a,YDg ev kb a ->~W a) ->(forall a,link_cell a ->~W a) ->sinv t.
Proof.
intros(Mx&Rx&Gx&Lx)C G D B Keep Sl Ll.
split;[split;[exact C|rewrite D;exact(proj2 Mx)]|].
split;[exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(YeW2 x t _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_of x Rx)G D B(fun a Sa=>Keep a(Sl a Sa))))|].
split;[rewrite G;exact Gx|exact(links_keep x t Lx(fun a La=>Keep a(Ll a La)))].
Qed.
Lemma ev_off a k:k<=184 ->(YDg ev kb a \/link_cell a) ->k<>168 ->k<>176 ->a<>(ev+n2w k)%w.
Proof.
intros K[S|Lc]N1 N2 Q;subst a.
- destruct S as(S&_);pose proof(Yuu ev Fr)as(EvHi&EvLo);change scratchStart with 2952790016 in S,EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite Yq in S by(change(dimword 64)with 18446744073709551616;lia);lia.
- pose proof(Yuu ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi.
destruct(link_bounds _ Lc)as(_&B);rewrite Yq in B by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
  Definition cold(x:state 64 F):=exists fl a b,YfF x fl ev a b/\w2n fl<=w2n Yy/\ Yau(fun c l=>c=kb/\l=32)a/\Yau(fun c l=>c=kb/\l=32)b.
Lemma ev_high k:k<=184 ->w2n Yy<=w2n(ev+n2w k)%w.
Proof.
intros K;pose proof(Yuu ev Fr)as(EvHi&EvLo);change scratchStart with 2952790016 in EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite YGa,Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma cold_step(x t:state 64 F)(W:word 64->Prop):cold x ->memaddrs t=memaddrs x ->be t=be x ->(forall a,~W a ->memory t a=memory x a) -> (forall a,link_cell a ->~W a) ->(forall a,W a ->w2n Yy<=w2n a \/~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a)) ->cold t.
Proof.
intros(fl&a&b& (Pa&Pb&Wa&Wb&Ra&Rb&Ap&Ca&Cb) &Fl&Ka&Kb2)D B Keep Lw Ww.
assert(L168:load_table(memory t)ev 168=load_table(memory x)ev 168)by(unfold load_table;f_equal;apply Keep;apply Lw;left;reflexivity).
assert(L176:load_table(memory t)ev 176=load_table(memory x)ev 176)by(unfold load_table;f_equal;apply Keep;apply Lw;right;left;reflexivity).
assert(Tr:forall r,YaT x fl r ->Yau(fun c l=>c=kb/\l=32)r ->YaT t fl r).
{ intros r Row Sep;pose proof Row as((Base&Width&Wide&Contents) &_).
apply(Yfc x t fl r Row D B);intros base len cell Seg Cn;apply Keep;intros Wc.
pose proof(Sep kb 32 base len(conj eq_refl eq_refl)Seg)as Sa.
pose proof(YcE x fl _ _ _ _ Contents Base Wide base len Seg)as(_&_&End).
unfold YD,YU in*;destruct(Ww cell Wc)as[H|H];lia. }
exists fl,a,b;split;[split;[rewrite L168;exact Pa|split;[rewrite L176;exact Pb|split;[exact Wa|split;[exact Wb|split;[exact(Tr a Ra Ka)|split;[exact(Tr b Rb Kb2)|exact(conj Ap(conj Ca Cb))]]]]]]|].
split;[exact Fl|split;[exact Ka|exact Kb2]].
Qed.
  Local Definition saved(x:state 64 F)ws item:=YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first.
Local Definition reads(x:state 64 F)ws item:=YfZG ws item x bs pl rows n bo arr tx log builder msg fence first.
Local Definition forwards(x y:state 64 F):=forall ws item,saved x ws item ->reads y ws item.
Theorem wsk_sinv(x z:state 64 F):sinv x ->cold x ->evaluate(panLang.Call(Some(None,None))(strlit "warm_storage_key")[Var Local(strlit "target");Var Local(strlit "key")],x)=(None,z) ->sinv z/\forwards x z.
Proof.
intros(Mx&Rx&Gx&Lx)(fl&a&b&Car&_&_&_)E.
pose proof(proj1 Mx)as C.
pose proof Car as(_&Pb0&_&Wb0&_).
destruct(YbP _ _ x z None E Logic.I)as(vs&p&ls&rt&v&u&_&Lk&Run&_& ->).
unfold lookup_code in Lk;rewrite C,Yxg in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(c:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs))(dec_clock x))in*.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YCn in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact(proj2 Gx).
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YGf c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjU c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YgW x c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YIL c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBt c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yi5 x c1 fl ev a b eq_refl Car)Lx Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbP _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact(proj1 Gx)).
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
assert(Member:List.In b((old++fresh)++warm))by(rewrite Warm;apply in_or_app;right;cbn;auto).
pose proof(Yf41 e bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b Layout Member ltac:(rewrite Wb0;lia))as Key.
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]).
rewrite<-Tb in T.
pose proof(YeXU e u2 bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)b hp(YE bs)(n2w 1)v2 Re warm160 Field Tb2 Hp Al Lim Key Me T K V Run2)as Ru2.
assert(Keep:forall c len,YS bs pl rows n bo arr tx log builder fence first c len ->forall w,YD c len w ->memory u2 w=memory e w).
{ intros base0 len Own w Cell.
apply(YJv e u2 hp b _ _ v2 w(proj1 Tb2)Hp Lim Me T K V Run2).
destruct(Bounds _ _ Own)as(Lo&Size&End).
exists base0,len;split;[exact Lo|split;[exact Size|split;[exact End|split;[|exact Cell]]]].
exact(proj1(YfV _ b)(proj2(proj1 Gr b Member))_ _ Own). }
pose proof(YeXG e u2 hp b _ _ v2 Tb2 Hp Lim Me T K V Run2)as High.
destruct(YqA e u2 hp v2 Me Hp Al Lim Run2)as(Keys&_).
pose proof(YbU sk_key _(YbM sk_key 8)_ sk_setter_check e u2 _(proj1 Me)Run2)as Gsk.
destruct(evaluate_invariants _ _ _ _ Run2)as(D2&_&B2&_).
assert(C2:code u2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run2)Cx1).
destruct(YeXJ _ _ _ _ Er)as(Mu&Gu&Du&Bu&Cu).
cbn[set_locals memory globals memaddrs be code]in Mu,Gu,Du,Bu,Cu.
pose proof Re as(hq&oq&fq&wq&Hq&_&LimH&_&_&FM&MF&FH&_).
pose proof(Yuu ev Fr)as(EvHi&EvLo).
unfold YcX;cbn[set_locals].
match goal with|- sinv ?zz/\_=>assert(Mz:memory zz=memory u1)by reflexivity;assert(Gz:globals zz=globals u1)by reflexivity;assert(Dz:memaddrs zz=memaddrs u1)by reflexivity;assert(Bz:be zz=be u1)by reflexivity;assert(Cz:code zz=code u1)by reflexivity;set(zv:=zz)in*end.
split.
2:{ intros ws item Input.
pose proof(YfZT x e ws item kb bs pl rows n bo arr tx log builder msg fence first Input K88 KB Order G1 D1 B1(fun addr _ _=>U1 addr))as Start.
destruct Start as(Cache&Away&_&ht&os&fs&ws' &Lay&Apart).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Rows&Group&_).
destruct(YWl e ht fl ev msg os fs ws' a b _ Rows Group(Yi5 z1 e fl ev a b eq_refl Car1)Lz1)as(Ews&_).
assert(Bin:List.In b ws')by(rewrite Ews;cbn;auto).
pose proof(YfZR e u2 ws item bs pl rows n bo arr tx log builder msg fence first ht os fs ws' b _ _ v2 Lay Cache(fun r I=>Apart r(in_or_app _ _ _(or_introl I)))Bin(Apart b(in_or_app _ _ _(or_intror Bin)))Me T K V Run2 Ru2)as Post.
exact(YfZP u2 zv ws item bs pl rows n bo arr tx log builder msg fence first Post Away Order(eq_trans Gz Gu)(eq_trans Dz Du)(eq_trans Bz Bu)(fun addr _=>f_equal(fun mem=>mem addr)(eq_trans Mz Mu))). }
split;[split;[rewrite Cz,Cu;exact C2|rewrite Dz,Du,D2;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]|].
split;[exact(YgW u2 zv _ _ _ _ _ _ _ _ _ _ _ _ Ru2(eq_trans Mz Mu)(eq_trans Gz Gu)(eq_trans Dz Du)(eq_trans Bz Bu))|].
split.
- rewrite Gz,Gu;split.
+rewrite(Keys(strlit "ev")ltac:(cbn;tauto));exact Ev1.
+rewrite Gsk;change(FLOOKUP(globals z1)sk_key=Some(ValWord(YE bs)));rewrite G1;exact(proj2 Gx).
- apply(links_keep e zv Lz1);intros a0 La;rewrite Mz,Mu.
destruct La as[-> |[-> |[-> | ->]]].
+apply High;exact(ev_high 168 ltac:(lia)).
+apply High;exact(ev_high 176 ltac:(lia)).
+apply(Keep fence(w2n first-w2n fence)ltac:(right;split;reflexivity));unfold YD;rewrite YGa in LimH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply(Keep fence(w2n first-w2n fence)ltac:(right;split;reflexivity));unfold YD;rewrite YGa in LimH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Hypothesis Cold:cold h.
Ltac snc E0 Hc Hg:=rewrite E0 in Hc;cbn[YJ]in Hc;first[(destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q)|destruct Hc].
  Theorem Y8S(y:state 64 F)(q:prog 64)g args:lreach(Yh guestFn_op_sload)h q y ->YJ q g args ->g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y/\(g=strlit "get_storage" ->forwards h y) /\(g=strlit "warm_storage_key" ->cold y).
Proof.
intros L Hc Hg.
pose proof(proj1 M)as C.
assert(S0:sinv h)by(split;[exact M|split;[exact Rh|split;[exact(conj Ev Sk)|exact Links]]]).
pose proof Rh as(hp0&_&_&_&Py&_&Hy&BsTx&TxF&FM&MF&FH&_).
assert(Kfit:w2n kb+32<=dimword 64)by(pose proof(w2n_lt tx);lia).
cbn[Yh guestFn_op_sload body]in L.
apply Yfy in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)];[snc E0 Hc Hg|].
destruct(YeW5 h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1&D1&B1&C1&M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
assert(S1:sinv x1).
{ refine(sinv_step h x1(fun a=>a=(ev+n2w 16)%w)S0(eq_trans C1 C)G1 D1 B1 _ _ _).
- intros a Na;exact(M1 a Na).
- intros a Sa Q;exact(ev_off a 16 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q). }
assert(Q1:cold x1).
{ refine(cold_step h x1(fun a=>a=(ev+n2w 16)%w)Cold D1 B1(fun a Na=>M1 a Na)_ _).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q).
- intros a ->;left;exact(ev_high 16 ltac:(lia)). }
apply Ymr in L;destruct L as[[E0 _]|(v2&Ev2&_&L)];[snc E0 Hc Hg|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as<-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
assert(Q2:cold x2)by(destruct Q1 as(fl&a&b&Car&Rest);exists fl,a,b;exact(conj(Yi5 x1 x2 fl ev a b eq_refl Car)Rest)).
assert(S2:sinv x2)by(destruct S1 as(Ma&Ra&Ga&La);split;[exact Ma|split;[exact(YgW x1 x2 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply YdW in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0&_);snc E0 Hc Hg|].
destruct(YeW7 x2 x3 _ _ kb ltac:(exact(proj1(proj1 S2)))ltac:(unfold x2;lk;reflexivity)Kfit E3)as(G3&D3&B3&C3&L3&M3).
assert(S3:sinv x3).
{ refine(sinv_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))S2 ltac:(rewrite C3;exact(proj1(proj1 S2)))G3 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a(_&Sa)Q;exact(Q Sa).
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T&_);lia. }
assert(Q3:cold x3).
{ refine(cold_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))Q2 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T&_);lia.
- intros a Wa;right;exact Wa. }
apply Ymr in L;destruct L as[[E0 _]|(v4&_&_&L)];[snc E0 Hc Hg|].
set(x4:=set_var(strlit "target")v4 x3)in L.
assert(Q4:cold x4)by(destruct Q3 as(fl&a&b&Car&Rest);exists fl,a,b;exact(conj(Yi5 x3 x4 fl ev a b eq_refl Car)Rest)).
assert(S4:sinv x4)by(destruct S3 as(Ma&Ra&Ga&La);split;[exact Ma|split;[exact(YgW x3 x4 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply Yfy in L;destruct L as[[E0 _]|(b5&ls5&rt5&v5&z5&En5&Run5&_&_&L)];[snc E0 Hc Hg|].
assert(C4:code x4=Yi)by exact(proj1(proj1 S4)).
pose proof(QgJ.lookup_body x4 _ _ _ _ _ _ _ _ C4 En5 YJU)as ->.
assert(Sk4:FLOOKUP(globals(set_locals ls5(dec_clock x4)))sk_key=Some(ValWord(YE bs))).
{ change(FLOOKUP(globals x4)sk_key=Some(ValWord(YE bs)));destruct S4 as(_&_&Ga&_);exact(proj2 Ga). }
destruct(YLe(set_locals ls5(dec_clock x4))z5 v5(YE bs)C4 Sk4 ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run5)as(G5&D5&B5&C5&M5&R5f).
set(x5:=set_var(strlit "warm")v5(set_locals(locals x4)z5))in L.
assert(P5:forall ws item,saved h ws item ->saved x5 ws item).
{ intros ws item Start.
pose proof(YfZT h x2 ws item kb bs pl rows n bo arr tx log builder msg fence first Start K88 KB Order G1 D1 B1 ltac:(intros a Low _ _;apply M1;intros ->;pose proof(ev_high 16 ltac:(lia));lia))as P2.
pose proof(YfZT x2 x4 ws item kb bs pl rows n bo arr tx log builder msg fence first P2 K88 KB Order G3 D3 B3(fun a _ Outside _=>M3 a Outside))as P4.
exact(YfZT x4 x5 ws item kb bs pl rows n bo arr tx log builder msg fence first P4 K88 KB Order G5 D5 B5(fun a _ _=>M5 a)). }
assert(S5:sinv x5).
{ destruct S4 as(Ma&Ra&Ga&La).
split;[split;[exact C5|change(memaddrs z5=ordinaryDomain);rewrite D5;exact(proj2 Ma)]|].
split;[exact(YgW z5 x5 _ _ _ _ _ _ _ _ _ _ _ _(R5f bs pl rows n bo arr tx log builder msg fence first eq_refl Order(YgW x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl))eq_refl eq_refl eq_refl eq_refl)|].
split;[change(FLOOKUP(globals z5)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals z5)sk_key=Some(ValWord(YE bs)));rewrite G5;exact Ga|].
apply(links_keep x4 x5 La);intros a Lc;change(memory z5 a=memory x4 a);apply M5;right.
destruct(link_bounds _ Lc)as(T&_);destruct Order;lia. }
assert(Q5:cold x5).
{ destruct S4 as(Ma&Ra&Ga&La);destruct Q4 as(fl&a&b&Car&Fl&Ka&Kb2).
destruct(YdBt(set_locals ls5(dec_clock x4))z5 bs pl rows n bo arr tx log builder msg fence first ev fl a b(YgW x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl) (Yi5 x4(set_locals ls5(dec_clock x4))fl ev a b eq_refl Car)La Fr Order D5 B5 M5)as(Car5&_).
exists fl,a,b;split;[exact(Yi5 z5 x5 fl ev a b eq_refl Car5)|].
split;[exact Fl|split;[exact Ka|exact Kb2]]. }
apply YdW in L;destruct L as[[E0 _]|[L|(x6&E6&L)]];[snc E0 Hc Hg| |].
{ apply YEw in L;destruct L as[[E0 _]|(w&_&L)];[snc E0 Hc Hg|];destruct(negb _).
- destruct(call_leaf _ _ _ _ _ L)as(E0&_);snc E0 Hc Hg.
- apply YdW in L;destruct L as[[E0 _]|[L|(x7&E7&L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0&_);snc E0 Hc Hg|].
destruct(YeW3 x5 x7 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_&_&Ga&_);exact(proj1 Ga))E7)as(G7&D7&B7&C7&_&M7).
destruct(call_leaf _ _ _ _ _ L)as(Leaf& ->).
split.
2:{ split;[rewrite Leaf in Hc;destruct Hc as[<- _];discriminate|].
intros _.
refine(cold_step x5 x7(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)Q5 D7 B7 _ _ _).
- intros a Na;apply M7;intro Q;apply Na;auto.
- intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- intros a[-> | ->];left;[exact(ev_high 64 ltac:(lia))|exact(ev_high 184 ltac:(lia))]. }
refine(sinv_step x5 x7(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C7;exact(proj1(proj1 S5)))G7 D7 B7 _ _ _).
+intros a Na;apply M7;intro Q;apply Na;auto.
+intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
assert(S6:sinv x6/\forwards h x6).
{ destruct(if_none _ _ _ _ _ E6)as[E|E].
- destruct(YeW3 x5 x6 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_&_&Ga&_);exact(proj1 Ga))E)as(G6&D6&B6&C6&_&M6).
split.
2:{ intros ws item Start.
apply(YfZS x6 ws item kb bs pl rows n bo arr tx log builder msg fence first).
refine(YfZT x5 x6 ws item kb bs pl rows n bo arr tx log builder msg fence first(P5 ws item Start)K88 KB Order G6 D6 B6 _).
intros a Low _ _;apply M6;pose proof(ev_high 64 ltac:(lia));pose proof(ev_high 184 ltac:(lia));intros ->;lia. }
refine(sinv_step x5 x6(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C6;exact(proj1(proj1 S5)))G6 D6 B6 _ _ _).
+intros a Na;apply M6;intro Q;apply Na;auto.
+intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- destruct(seq_none _ _ _ _ E)as(m&Em&Ew).
destruct(YeW3 x5 m _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_&_&Ga&_);exact(proj1 Ga))Em)as(Gm&Dm&Bm&Cm&_&Mm).
assert(Qm:cold m).
{ refine(cold_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)Q5 Dm Bm _ _ _).
- intros a Na;apply Mm;intro Q;apply Na;auto.
- intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- intros a[-> | ->];left;[exact(ev_high 64 ltac:(lia))|exact(ev_high 184 ltac:(lia))]. }
assert(Sm:sinv m).
{
refine(sinv_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite Cm;exact(proj1(proj1 S5)))Gm Dm Bm _ _ _).
+intros a Na;apply Mm;intro Q;apply Na;auto.
+intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
destruct(wsk_sinv m x6 Sm Qm Ew)as(S&Forward).
split;[exact S|].
intros ws item Start;apply(Forward ws item).
refine(YfZT x5 m ws item kb bs pl rows n bo arr tx log builder msg fence first(P5 ws item Start)K88 KB Order Gm Dm Bm _).
intros a Low _ _;apply Mm;pose proof(ev_high 64 ltac:(lia));pose proof(ev_high 184 ltac:(lia));intros ->;lia. }
apply Yfy in L;destruct L as[[E0 ->]|(b8&ls8&rt8&v8&z8&_&_&_&_&L)];[split;[exact(proj1 S6)|split;[intros _;exact(proj2 S6)|rewrite E0 in Hc;destruct Hc as[<- _];discriminate]]|].
exfalso;destruct Hg as[->| ->];refine(Yjh _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity.
Qed.
Theorem Yfh6(y:state 64 F)(q:prog 64)g args:lreach(Yh guestFn_op_sload)h q y ->YJ q g args ->g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y/\(g=strlit "get_storage" ->forwards h y).
Proof.
intros L H G;destruct(Y8S y q g args L H G)as(S&C&_);exact(conj S C).
Qed.
Theorem sload_calls(y:state 64 F)(q:prog 64)g args:lreach(Yh guestFn_op_sload)h q y ->YJ q g args ->g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y.
Proof. intros L H G;exact(proj1(Yfh6 y q g args L H G)). Qed.
End Sload.
End QbIl.
Module QbIm.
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
Import QN Qap QoL.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QEo QaD Qat.
Import QT QwW QD2 FirstDirectRows QdJ Qaz Qba Qbz Qau QbO QQ SiteTracker Qaq.
Import ListNotations.
Import QbIl.
Lemma YUr {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b:Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->88<=w2n kb ->w2n kb+128<=w2n bs ->QbIl.cold ev kb s.
Proof.
intros((hp&old&fresh&warm&Ptr&_&Limit&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&R) &L)Lo Hi.
destruct(YWl s hp bound ev msg old fresh warm a b _ W Group R L)as(-> &Ta&Tb).
assert(Clear:forall r,List.In r[a;b] ->Yau(fun c l=>c=kb/\l=32)r).
{ intros r In base len c width[-> ->]Seg.
assert(Own:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold YbE;right;right;right;right;right;split;reflexivity. }
pose proof(proj2(proj1 Group r(in_or_app _ _ _(or_intror In)))_ _ _ _ Own Seg)as Apart.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Apart;lia. }
exists hp,a,b;split.
- destruct R as(Pa&Pb&Wa&Wb&_&_&Rest);exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Ta(conj Tb Rest)))))).
- split;[exact Limit|split;[exact(Clear a(or_introl eq_refl))|exact(Clear b(or_intror(or_introl eq_refl)))]].
Qed.
Theorem Yfh7 {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b q g args:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->lreach(Yh guestFn_op_sload)h q y ->YJ q g args ->g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv bs pl rows n bo arr tx log builder msg fence first ev y.
Proof.
intros M R Ev Fr Kb Lo Hi Sk Order.
pose proof(YUr h bs pl rows n bo arr tx log builder msg fence first ev kb a b R Lo Hi)as Ready.
exact(sload_calls h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 R)Ev Fr(proj2(proj2 R))Kb Lo Hi Sk Order Ready y q g args).
Qed.
End QbIm.
Module QbIn.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qwr SiteTracker Qaq QdF Qf2 QaV Qk2 QJ QT QaT QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import QwW.
Import ListNotations.
Import list.
Import QFc QeY Qij Qa4 Qaa Qap QLt Qtq Qzk QsI QD2 Qse Qqf QU Qbe QZ.
Local Example transient_globals:forallb(fun k=>call_global_check k(enabled(YHB k))(Yh guestFn_set_transient_storage))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfh8 {F}(x z:state 64 F)args b ls rt r:code x=Yi ->QJ.entry_call x(strlit "set_transient_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(r,z) ->forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C En Run k In.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeW9)as ->.
exact(YbU k _(@Yoh F k)_(proj1(forallb_forall _ _)transient_globals k In) (set_locals ls(dec_clock x))z r C Run).
Qed.
Lemma Yfh9 {F}(e x z:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->YiG e x ev rec -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory z a=memory x a) ->YiG e z ev rec.
Proof.
intros Fr Gap Meter Keys Words.
pose proof(proj1(proj1 Meter))as Live.
pose proof(YcS x ev rec Live)as Low.
apply(Yrh e x z ev rec Meter).
- exact(YKu x z ev rec Fr Gap Keys(fun a H=>Words a(N.le_trans _ _ _ Low H))Live).
- intros i I;unfold Yl;apply Words.
destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct I as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yxe {F} fn(e x z:state 64 F)q args p ls rt r kb:List.In fn YFa ->code e=Yi ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->lreach(Yh fn)e q x ->YJ q(strlit "u256_to_be32")args ->QJ.entry_call x(strlit "u256_to_be32")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->globals z=globals x/\Yeh x z(w2n kb)32.
Proof.
intros In C Kb Fit R Here En Run Flow.
assert(Cu:code x=Yi)by exact(Ydb _ _ _ _ C R).
assert(Du:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs&A&L&_);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(YdO1 fn e x q args kb In C Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock x))=Yi)by exact Cu.
assert(Quiet:YeU(strlit "u256_to_be32")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ Cu Quiet En Run Flow)as(rv& ->).
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Out:Ya entry YR1 kb)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdNy entry z kb rv Ce Out ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia)Run)as(Gl&W).
exact(conj Gl W).
Qed.
End QbIn.
Module QbIo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qwr SiteTracker Qaz Qbz Qba Qk2 QJ QT QQ QaJ QaT QN QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import QwW.
Import ListNotations.
Import QbFi Qeu Qad QnC QgJ Qbf Qae Qbt Qax QaB Qyx QeS QC5.
Import lemmas.
Lemma YfhA {F}(e s t:state 64 F)g yes no ret:lreach YAC e(Seq(If g yes panLang.Skip)no)s ->evaluate(Seq(If g yes panLang.Skip)no,s)=(Some(panSem.Return ret),t) -> (lreach YAC e yes s/\ evaluate(yes,s)=(Some(panSem.Return ret),t)) \/ (lreach YAC e no s/\ evaluate(no,s)=(Some(panSem.Return ret),t)) \/ (exists u,evaluate(yes,s)=(None,u)).
Proof.
intros L Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If g yes panLang.Skip,s))as[[r|]u]eqn:I in Run.
- injection Run as -> ->;left.
rewrite evaluate_eqn in I;cbn[evaluate_body]in I.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ L(l_seql _ _ _))(l_branch g yes panLang.Skip s w G))as Ly.
destruct(negb _)in I,Ly;[auto|rewrite evaluate_eqn in I;discriminate].
- right;pose proof(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ I))as Ln.
rewrite evaluate_eqn in I;cbn[evaluate_body]in I.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
destruct(negb _)in I;[right;now exists u|rewrite evaluate_eqn in I;injection I as<-;auto].
Qed.
Theorem YfhB {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->sok(params(strlit "set_transient_storage"))e ->evaluate(YAC,e)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run a High.
pose proof(YfZ7 e bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&_&Hi&_&TxF&FM&MF&FH&_).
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
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror(N.le_trans _ _ _ Fit High))). }
rewrite<-Same.
destruct(YfhA _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey a High).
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
rewrite(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest a High).
destruct(YeTd _ _ _ _ E5)as(_&_&_&Writes).
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Ypo in D.
injection D as<-;injection E as<-;apply Y1M.
change(w2n h+8*4<=w2n a);rewrite YGa in Lim;change scratchStart with 2952790016 in High;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QbIo.
Module QbIp.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qwr SiteTracker Qaq QdF Qf2 QaV Qaz Qbz Qba Qk2 QJ QT QQ QaT QN QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbIo QD2 Qap QgJ QzW.
Theorem YfhC {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->lreach(Yh guestFn_op_tstore)h p y ->YJ p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yah r ->forall a,scratchStart<=w2n a ->memory t a=memory y a.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow.
destruct(YeW8 h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt M Rh Ev Fr Kb Fit L Here En)as(Rq&Mc&Gc).
pose proof(Ydb _ _ _ _(proj1 M)L)as C.
assert(Quiet:YeU(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret& ->).
pose proof(QzW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeW9)as ->.
exact(YfhB _ t bs pl rows n bo arr tx log builder msg fence first ret Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run).
Qed.
End QbIp.
Module QbIq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qwr SiteTracker QaV Qaz Qbz Qba Qk2 QJ QT QQ QaT QN QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QD2 Qap.
Import QbIn QbIp QLt Qtq Qzk Qdx Qfz QbCY Qbf Qzo QsI.
Import QO8 QmM Qgp QeY Qfa Qaa QFc.
Lemma YfhD {F}(h x z:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->YdX h x ev rec/\YiG h x ev rec -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory z a=memory x a) ->YdX h z ev rec/\YiG h z ev rec.
Proof.
intros Fr Gap((Live&Obs) &Meter)Keys Words.
pose proof(Yfh9 h x z ev rec Fr Gap Meter Keys Words)as End.
split;[split;[exact(proj1(proj1 End))|]|exact End].
intros a A;rewrite Words;[exact(Obs a A)|].
pose proof(YcS x ev rec Live)as Floor.
destruct A as[[(off&Small& ->)|Hi]_];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Definition YLJ f:=Yux f||arithmetic_reader 8 f||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "set_transient_storage").
Example tstore_checked:Yfm Yqe YLJ(Yh guestFn_op_tstore)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfhE {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->Yiq h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->YdX h t ev rec/\YiG h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(YfIB(Yh guestFn_op_tstore)h(fun x=>YdX h x ev rec/\YiG h x ev rec) (fun x y H _ _ W=>conj(YsT h x y ev rec H(proj1 W))(Yoc h x y ev rec H(proj2 W)))YLJ _ M tstore_checked r t(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YLJ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytz;intros x b ls rt o z At(Bank&Meter)En Body Flow.
exact(conj(Yli _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow) (Yffn _ h ev rec M Fr Gap site f args Types Here x b ls rt o z At Meter En Body Flow)).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(Yb3 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(conj(YsT h x z ev rec D(proj1 W))(Yoc h x z ev rec D(proj2 W))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Yxe guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YfhD h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(YfhD h x z ev rec Fr Gap W).
+exact(Yfh8 x z args b ls rt o(Ydb _ _ _ _(proj1 M)At)En Body).
+assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(YfhC h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End QbIq.
Module QbIr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qfa Qbf Qtq QLt Qzk QbIa QbIm QbFj QbIb QbFk QbIn QbIq QO8 QbCY QZ QT Qag Qa4 QmM QeY FirstDirectRows Qb9v QwW Qaa Qap QFc QgJ QaV QsI QdJ QQ Qba Qzo Qf2 Qij QdF Qaq QJ Qdx Qfz QN SiteTracker Qaz Qbz Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Import ListNotations.
Local Example warm_globals:forallb(fun k=>call_global_check k(enabled(YHB k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfhF {F}(h x z:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->YdX h x ev rec/\YiG h x ev rec -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall a,w2n rec<=w2n a ->memory z a=memory x a) ->YdX h z ev rec/\YiG h z ev rec.
Proof.
intros Fr Gap((Live&Obs) &Meter)Keys Words.
pose proof(YKu x z ev rec Fr Gap Keys Words Live)as End.
split.
- split;[exact End|].
intros a A;rewrite Words;[exact(Obs a A)|].
destruct A as[[(off&Small& ->)|Hi]_];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
- apply(Yrh h x z ev rec Meter End).
intros i I;unfold Yl;apply Words.
destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct I as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition YP8 f:=Yux f||arithmetic_reader 8 f||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage").
Example sload_checked:Yfm Yqe YP8(Yh guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example read_globals:List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") || (List.forallb(Qag.entry_ok k Yf44)(functions guestAst) &&Qag.keeps_key k Yf44 Ygf))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfhG {F}(x z:state 64 F)r:code x=Yi ->evaluate(Ygf,x)=(r,z) ->FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr") ->forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run Scratch k In.
pose proof(proj1(List.forallb_forall _ _)read_globals k In)as G.
apply orb_true_iff in G as[G|G].
- apply bool_decide_spec in G;now subst k.
- apply andb_true_iff in G as[A B].
exact(Qag.Yao k Yf44 A(Ygf,x)C B r z Run).
Qed.
Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Ygf,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition YQT {F}(h:state 64 F)(rec:word 64)bs pl rows n bo arr tx log builder msg fence first ev:=forall site x args b ls rt z v,lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->sinv bs pl rows n bo arr tx log builder msg fence first ev x ->YdX h x ev rec ->YfgK(set_locals ls(dec_clock x))(w2n rec).
Theorem YfhH {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev ->Yiq h ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->YdX h t ev rec/\YiG h t ev rec/\ (forall q x,lreach(Yh guestFn_op_sload)h q x ->YdX h x ev rec).
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
set(P:=fun x=>YdX h x ev rec/\YiG h x ev rec).
assert(Move:forall x y,Qaj.Yx y=Qaj.Yx x ->P x ->P y).
{ intros x y H W;exact(conj(YsT h x y ev rec H(proj1 W))(Yoc h x y ev rec H(proj2 W))). }
assert(Init:P h)by(exact(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))).
assert(Calls:forall site f args,YP8 f=true ->YJ site f args ->Yhc(Yh guestFn_op_sload)h P site f args).
2:{ assert(End:P t).
{ refine(YfIB(Yh guestFn_op_sload)h P(fun x y H _ _=>Move x y H)YP8 Calls M sload_checked r t Init Run _).
destruct r;exact Good||contradiction. }
split;[exact(proj1 End)|split;[exact(proj2 End)|]].
intros q x L;exact(proj1(Ydgn _ h P Move(proj1 M)YP8 Calls q x sload_checked Init L)). }
intros site f args Ch Here.
unfold YP8 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytz;intros x b ls rt o z At(Bank&Meter)En Body Flow.
exact(conj(Yli _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow) (Yffn _ h ev rec M Fr Gap site f args Types Here x b ls rt o z At Meter En Body Flow)).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(Yb3 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(conj(YsT h x z ev rec D(proj1 W))(Yoc h x z ev rec D(proj2 W))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Yxe guestFn_op_sload h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YfhD h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeU f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
pose proof(All _ _(Y8 _ _ _ _ At))as K.
destruct(YLe(set_locals ls(dec_clock x))z v(YE bs)C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
apply(YfhD h x z ev rec Fr Gap W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))).
+destruct(Yfh7 h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(YgW x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Yxg)as ->.
apply(YfhD h x z ev rec Fr Gap W).
-- intros k In;exact(YbU k _(@Yoh F k)_(proj1(forallb_forall _ _)warm_globals k In) (set_locals ls(dec_clock x))z _ C Body).
-- exact(YfZA(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx R' E Fr Links K Order Body).
*pose proof(Frames site x args b ls rt z v At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YfgB(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(YfhF h x z ev rec Fr Gap W).
-- exact(YfhG(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YfZE(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v Mx R' K Order(YcS x ev rec(proj1(proj1 W))) (YfgL(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)Mx R' K Order(YcS x ev rec(proj1(proj1 W)))H)Body).
Qed.
Theorem YfhI {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev ->Yiq h ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->YdX h t ev rec/\YiG h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
destruct(YfhH h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good)as(Bank&Meter&_).
exact(conj Bank Meter).
Qed.
End QbIr.
Module QbIs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl QcI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import QbK Qaq Qac.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import Qf2 SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QsK Qdc QG QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 QsK SiteTracker Qke.
Import Qae Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN QQ SiteTracker QJ Qaq QU QiN Qad Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker Qac.
Import Qab.
Import QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QUy QjJ QCJ QRY QZD Qb07 Qb06 QBm QTo QQy Qat Qwr QQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal Qae.
Import QbK Qaq Qac.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qf2 Qad SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QcI.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qb05 QbK QQ QcI Qby ProtectedGlobal Qwr.
Import FirstDirectRows QcK QSu QKg.
Import QBm QTo Qb06 Qb13 Qb9m Qb9n Qb12 Qdx Qqb QaAG Qad Qf2.
Import combin.
Local Opaque Yi guestAst evaluate.
  Definition mq {F}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(x:state 64 F):Prop:= (forall a,Fp a->memory x a=m0 a) /\exists h,Yn x h/\aligned 3 h/\w2n h0<=w2n h<=w2n Yy.
  Definition YfhJ(p:prog 64):bool:=match p with|Assign Global k _=>negb(bool_decide(k=strlit "heap_ptr")) |panLang.Store _ _=>true|StoreByte _ _=>true|panLang.Return _=>true|Raise _ _=>true|_=>false end.
  Lemma standalone_no_return {F}(x z:state 64 F)g a v:evaluate(panLang.Call(Some(None,None))g a,x)<>(Some(panSem.Return v),z).
Proof. intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;try discriminate E. Qed.
Section MF.
Context {F:Type}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(root:prog 64)(start:state 64 F).
Let Q:=mq(F:=F)Fp m0 h0.
Hypothesis Ms:mapped start.
  Hypothesis SP:forall de dv x dst v,reached root start(panLang.Store de dv)x ->Q x ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->forall y,Fp y ->misses_words y dst(flatten v).
Hypothesis BP:forall de dv x dst,reached root start(StoreByte de dv)x ->Q x ->eval x de=Some(ValWord dst) ->forall y,Fp y ->byte_align dst<>y.
Theorem YfhK site args:YcR root start Q site(strlit "alloc")args.
Proof.
intros s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct create_facts as(Qa&_&Dal).
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- pose proof En as(vs&Args&Lk&_).
unfold lookup_code in Lk;rewrite(proj1 M),Dal in Lk;match type of Lk with context[if ?c then _ else _]=>destruct c eqn:Lc end;[injection Lk as<- <- _|discriminate Lk].
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
inversion Lr as[|x y l1 l2 Sh Rest];subst;inversion Rest;subst.
destruct y as[[w]| |];cbn in Sh;try discriminate Sh.
set(e:=set_locals(FEMPTY|++ZIP(MAP fst[(strlit "n",One)],[ValWord w]))(dec_clock s))in Run.
assert(Hn:Ya e(strlit "n")w)by(unfold e,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yd8 e t w v(proj1 M)Hn Run)as(hp&Hp&Room&Upper&_&Mt&Gt).
destruct Live as(K&h&H&A&B).
assert(Ee:FLOOKUP(globals e)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by reflexivity.
rewrite Ee in Hp;change(Yn s hp)in Hp;pose proof(Ydo s h hp H Hp)as ->.
split;[intros a Fa;rewrite Mt;exact(K a Fa)|exists(Yac h w);split;[|split;[unfold Yac;apply aligned_align|pose proof(Room(proj2 B));split;[lia|exact Upper]]]].
unfold Yn;rewrite Gt,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)].
- subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock s))(proj1 M)(YsZ s _ args _ ls rt(proj1 M)En Qa)_ _ Run exn eq_refl).
Qed.
Theorem YfhL site args:YcR root start Q site(strlit "trap_with")args.
Proof.
intros s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof(YF6 s _ args p ls rt(proj1 M)En)as Eb.
assert(Bd:Ypj(strlit "trap_with")=Yh guestFn_trap_with)by(vm_compute;reflexivity).
rewrite Bd in Eb;subst p.
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- exfalso;exact(YRb _ _ _ Run).
- subst tag;exfalso;exact(YbVE(set_locals ls(dec_clock s))t exn(proj1 M)Run).
Qed.
Hypothesis RelP:forall site a x p ls rt,reached root start site x ->YJ site(strlit "heap_release")a ->Q x ->QJ.entry_call x(strlit "heap_release")a p ls rt ->forall w,Ya(set_locals ls(dec_clock x))(strlit "m")w ->aligned 3 w/\w2n h0<=w2n w<=w2n Yy.
      End MF.
End QbIs.
Module QbIt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl QcI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qgu QbK Qaq.
Import Qaj Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import Qf2 SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 QwR CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QsK Qdc QG QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 QsK SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN QQ SiteTracker QJ Qaq QiN Qbe QbX Qbf Qaj QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe Qbf QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab.
Import QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA Qaj QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QUy QjJ QCJ QRY QZD Qb07 Qb06 QBm QTo QQy Qat Qwr QQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qgu QbK Qaq.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw QwR CoreSites2 Qf2 SiteTracker Qbf Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QcI.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qb05 Qbf Qgu QbK QQ QcI Qby ProtectedGlobal Qwr.
Import FirstDirectRows QcK QSu QKg.
Import QBm QTo Qb06 Qb13 Qb9m Qb9n Qb12 QwR Qdx Qqb Qf2 QbIs Qjy.
Import combin.
Local Opaque Yi guestAst evaluate.
Definition leaf_shape:prog 64:=DecCall(strlit "mark")One(strlit "heap_mark")[] (DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)] (Seq(panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "addr");Const(n2w 20);Var Local(strlit "h")]) (DecCall(strlit "r")(Comb[One;One;One])(strlit "trie_lookup")[panLang.Load One(Op asm.Add[Var Global(strlit "ws");Const(n2w 24)]);Var Local(strlit "h")] (Seq(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])(panLang.Return(Var Local(strlit "r"))))))).
Definition wsB0:=gallow["alloc";"trap_with"].
Example leaf_facts:Ypj(strlit "ws_account_leaf")=leaf_shape/\Ypj(strlit "heap_mark")=panLang.Return(Var Global(strlit "heap_ptr")) /\ Ypj(strlit "heap_release")=Yh guestFn_heap_release/\ FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)) /\ YeU(strlit "ws_account_leaf")=true/\ YFY(effect_function2 YfhJ wsB0 6)(strlit "keccak256")=true/\YFY(effect_function2 YfhJ wsB0 6)(strlit "trie_lookup")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Ypj effect_function2.
  Lemma mark_run {F}(x z:state 64 F)b ls rt v:code x=Yi ->QJ.entry_call x(strlit "heap_mark")[]b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->FLOOKUP(globals x)(strlit "heap_ptr")=Some v/\Yx z=Yx x.
Proof.
intros C En Run;destruct leaf_facts as(_&Bm&_).
pose proof(YF6 x _ _ b ls rt C En)as Eb;rewrite Bm in Eb;subst b.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval lookup_kvar]in Run.
destruct(FLOOKUP(globals _)_)as[g|]eqn:G in Run;[|discriminate Run].
destruct(_<=?_)in Run;[injection Run as -> <-|discriminate Run].
split;[exact G|reflexivity].
Qed.
Section Leaf.
Context {F:Type}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(root:prog 64)(start:state 64 F).
Let Q:=mq(F:=F)Fp m0 h0.
Hypothesis Ms:mapped start.
Hypothesis SP:forall de dv x dst v,reached root start(panLang.Store de dv)x ->Q x ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->forall y,Fp y ->misses_words y dst(flatten v).
Hypothesis BP:forall de dv x dst,reached root start(StoreByte de dv)x ->Q x ->eval x de=Some(ValWord dst) ->forall y,Fp y ->byte_align dst<>y.
Lemma W0 site f args:wsB0 f=true ->YJ site f args ->YcR root start Q site f args.
Proof.
intros Bf Hc;unfold wsB0,gallow in Bf;simpl in Bf.
repeat(apply orb_true_iff in Bf as[Bf|Bf];[apply bool_decide_spec in Bf;subst f|]);try discriminate Bf.
- exact(YfhK Fp m0 h0 root start Ms site args).
- exact(YfhL Fp m0 h0 root start Ms site args).
Qed.
  End Leaf.
End QbIt.
Module QbIu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl QcI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QdV QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN QaE Qbe QbX Qbf QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe Qbf QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab.
Import QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QUy QjJ QCJ QRY QZD Qb07 Qb06 QBm QTo QQy Qat Qau Qbh Qks Qwr QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal Qae.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qbf Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QcI.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qb05 Qbf QcI QaE Qby ProtectedGlobal Qwr.
Import FirstDirectRows QcK QSu QKg.
Import QBm QTo Qb06 Qb13 Qb9m Qb9n Qb12 Qdx Qqb QbIs Qfj Qks.
Local Opaque Yi guestAst evaluate.
  Lemma YfhM {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first hp a:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ysf s bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->Yn s hp ->YeaS s bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n hp.
Proof.
intros Before After Live H Fp.
pose proof Live as(rn&prior&L&N&Cap&D&Tg&R&O&E&Cv).
pose proof R as(hq&old&fresh&warm&Lay).
pose proof Lay as(Hq&Al&Lim&BsTx&TxF&FM&MF&FH&_).
pose proof(Ydo s hp hq H Hq)as Eq;subst hq.
destruct Fp as[C|[C|[C|[C|(r&b&len&Lr&Sg&C)]]]];[unfold YD in C;lia..|].
unfold YD in C.
destruct Lr as[(hp' &o' &f' &w' &L' &Lay' &Ie&I)|[(hp' &off&H' &Io&Gc&Tr)|(hp' &outer&rws&Dir&Ir)]].
- pose proof Lay' as(H'' &_);pose proof(Ydo s hp hp' H H'')as Eq;subst hp'.
destruct(Ie hp o' f' w' Lay')as(Gr' &_).
destruct(proj1(proj1 Gr' r I))as(Bq&Wq&Wide&Rep).
destruct(YcE s hp _ _ _ _ Rep Bq Wide b len Sg)as(_&_&B3);lia.
- pose proof(Ydo s hp hp' H H')as Eq;subst hp'.
pose proof(Yjz s hp r b len Tr Sg);lia.
- pose proof Dir as(_&_&_&_&H0&_&_&_&Sd&_).
pose proof(Ydo s hp hp' H H0)as Eq;subst hp'.
destruct Sd as(TrO&_&Rows&_).
destruct Ir as[->|I];[pose proof(Yjz s hp outer b len TrO Sg);lia|].
pose proof(Yjz s hp r b len(proj1(Rows r I))Sg);lia.
Qed.
  Lemma stores_above ws:forall(dst:word 64)m m' y,mem_stores dst ws ordinaryDomain m=Some m' ->w2n y+8<=w2n dst ->misses_words y dst ws.
Proof.
induction ws as[|w ws IH];intros dst m m' y E Ab;cbn[mem_stores misses_words]in*;[exact Logic.I|].
unfold mem_store in E;destruct(classical_dec _)as[Dd|];[|discriminate E].
destruct(YDy dst Dd)as(Lo&Hi);change heapEnd with 33806089704 in Hi.
split;[intro Eq;subst y;lia|].
apply(IH _ _ _ y E).
assert(W:w2n(dst+byte.bytes_in_word)%w=w2n dst+8).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64).
rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
rewrite W;lia.
Qed.
Lemma YfhN {F}(x z:state 64 F)de dv:evaluate(panLang.Store de dv,x)=(None,z) ->memaddrs x=ordinaryDomain ->locals z=locals x/\globals z=globals x/\memaddrs z=memaddrs x/\be z=be x/\ forall y,(forall dst,eval x de=Some(ValWord dst) ->w2n y+8<=w2n dst) ->memory z y=memory x y.
Proof.
intros E Dm;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x de)as[vv|]eqn:De;[|discriminate E];destruct vv as[wl| |];try discriminate E;destruct wl as[dst].
destruct(eval x dv)as[v|]eqn:Dv;[|discriminate E].
destruct(mem_stores _ _ _ _)as[m|]eqn:Ms;[|discriminate E];injection E as<-.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
intros y Ab;cbn[set_memory memory].
rewrite Dm in Ms;exact(YEB y dst _ _ _ _(stores_above _ dst _ _ y Ms(Ab dst eq_refl))Ms).
Qed.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Ypj.
  End QbIu.
Module QbIv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 QwR CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN QaE Qbe QbX Qbf QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe Qbf QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab.
Import QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QUy QjJ QCJ QRY QZD Qb07 Qb06 QBm QTo QQy Qat Qwr QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw QwR CoreSites2 SiteTracker Qbf Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qb05 Qbf QaE Qby ProtectedGlobal Qwr.
Import FirstDirectRows QcK QSu QKg.
Import QBm QTo Qb06 Qb13 Qb9m Qb9n Qb12 QwR Qdx Qqb QbIs QbIt.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Ypj effect_function2.
Section Ws.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
  End Ws.
Section Upgrade.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
    End Upgrade.
End QbIv.
Module QbIw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qad.
Import Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ Qw1.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QaB Qdc QG QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB Qr8.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN QaE Qad Qbe QbX Qbf QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe Qbf QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab.
Import QEH QaB QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QUy QjJ QCJ QRY QZD Qb07 Qb06 QBm QTo QQy Qat Qwr QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qw1 PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qad SiteTracker Qbf Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QaB.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qb05 Qbf QaE Qby ProtectedGlobal Qwr.
Import FirstDirectRows QcK QSu QKg.
Import QBm QTo Qb06 Qb13 Qb9m Qb9n Qb12 Qdx Qqb Qad QbIs QaB Qjy.
Import combin.
Import QbIt QbIu Qbe Qr8 Q9X.
Local Opaque Yi guestAst evaluate.
Definition YfhO:list(exp 64):=[Var Local(strlit "key_hash32");Const(n2w 32);Var Global(strlit "mpt_nib_scratch")].
Definition YfhP:prog 64:=TailCall(strlit "trie_walk")[Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");Const(n2w 64)].
Example lookup_facts:Ypj(strlit "trie_lookup")=Seq(panLang.Call(Some(None,None))(strlit "key_to_nibbles")YfhO)YfhP/\ FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)) /\ arithmetic_reader 8(strlit "trie_walk")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Ypj.
  Lemma YfhQ {F}(s t:state 64 F)ret dst:code s=Yi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord dst) ->w2n dst+64<=w2n Yy ->evaluate(Seq(panLang.Call(Some(None,None))(strlit "key_to_nibbles")YfhO)YfhP,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,w2n dst+64<=w2n a ->memory t a=memory s a.
Proof.
intros C G Lim Run;destruct lookup_facts as(_&Dk&Rw).
pose proof(fun Hf=>YaG _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Fill&Walk).
destruct(call_none _ _ _ _ Fill)as(body&ls&rt&value&mid&Enter&Body& ->).
destruct(YdG s(strlit "key_to_nibbles")YfhO body ls rt _ _ _ 2%nat(strlit "out")(Var Global(strlit "mpt_nib_scratch"))C Enter Dk eq_refl eq_refl)as(d& -> &Addr&Dst).
cbn[eval]in Addr;rewrite G in Addr;injection Addr as<-.
destruct(YdG s(strlit "key_to_nibbles")YfhO _ ls rt _ _ _ 1%nat(strlit "n")(Const(n2w 32))C Enter Dk eq_refl eq_refl)as(nn&_& [= <-] &Len).
assert(Room:w2n dst+64<=dimword 64)by(pose proof(w2n_lt Yy);lia).
destruct(YaGK _ mid dst(n2w 32)value Dst Len ltac:(vm_compute;reflexivity)ltac:(change(w2n dst+64<=dimword 64);exact Room)Body)as(Globals&Outside).
assert(Cu:code(set_locals(locals s)mid)=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Body)as Cm;cbn[set_locals code]in Cm|-*;exact(eq_trans Cm C). }
unfold YfhP in Walk;rewrite evaluate_eqn in Walk;cbn[evaluate_body]in Walk.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Walk;[|discriminate Walk].
destruct(lookup_code _ _ _)as[[b[ls2 rt2]]|]eqn:Lk in Walk;[|discriminate Walk].
destruct(clock _=?0)eqn:Tick in Walk;[discriminate Walk|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Walk.
assert(En2:QJ.entry_call(set_locals(locals s)mid)(strlit "trie_walk")[Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");Const(n2w 64)]b ls2 rt2)by(exists vs;auto).
destruct(evaluate(b,set_locals ls2(dec_clock(set_locals(locals s)mid))))as[[r|]z]eqn:E in Walk;[destruct r|];try discriminate Walk.
destruct(negb _)in Walk;[discriminate Walk|].
injection Walk as _<-.
destruct(reader_entry _ z _ _ b ls2 rt2 _ Cu Rw En2 E)as(Mz&Gz&_).
cbn[empty_locals set_locals memory globals]in Mz,Gz|-*.
split;[rewrite Gz;exact Globals|].
intros a Ab;rewrite Mz;apply Outside;right;change(w2n dst+64<=w2n a);lia.
Qed.
Local Transparent Ypj.
Local Opaque Ypj.
  Import QbIv QJf.
Definition no_account:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "leaf")))(Const(n2w 0)))(panLang.Return(Const(n2w 1)))panLang.Skip.
Local Transparent Ypj.
Local Opaque Ypj.
Section WsDirect.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
  End WsDirect.
End QbIw.
