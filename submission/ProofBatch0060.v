From Candidate Require Import ProofBatch0059 ProofBatch0050 ProofBatch0011 ProofBatch0003 ProofBatch0047 ProofBatch0000 ProofBatch0007 ProofBatch0025 ProofBatch0012 ProofBatch0034 ProofBatch0001 ProofBatch0039 ProofBatch0002 ProofBatch0032 ProofBatch0013 ProofBatch0024 ProofBatch0021 ProofBatch0005 ProofBatch0029 ProofBatch0049 ProofBatch0006 ProofBatch0043 ProofBatch0035 ProofBatch0033 ProofBatch0045 ProofBatch0044 ProofBatch0051 ProofBatch0004 ProofBatch0030 ProofBatch0028 ProofBatch0026 ProofBatch0018 ProofBatch0031 ProofBatch0040 ProofBatch0037 ProofBatch0036 ProofBatch0010 ProofBatch0023 ProofBatch0017 ProofBatch0020 ProofBatch0014 ProofBatch0009 ProofBatch0008 ProofBatch0042 ProofBatch0022 ProofBatch0019 ProofBatch0041 ProofBatch0056 ProofBatch0048 ProofBatch0046 ProofBatch0052 ProofBatch0053 ProofBatch0038 ProofBatch0054 ProofBatch0055.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics Require ast.
Module QafJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qis Qii Qad QcN QG SiteTracker QJ QT QN QU Qab QafC Qe0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma root_handle_argument {F}(s:state 64 F)key dst ls h:code s=Yi ->QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](Yh guestFn_mpt_root)ls One ->Ya(set_locals ls(dec_clock s))(strlit "m")h ->Ya s key h.
Proof.
intros C Enter H;pose proof Enter as(vs&A&_).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as<-.
destruct(Yo1 s _ _ _ _ _ _ _ _[v;out]C(proj2(proj2 wrapper_decls))Enter ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_& ->).
unfold Ya in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.
Definition YdPd {F}(start entry:state 64 F):=exists hdr mark arr n,Y7Q entry mark arr n/\(0<n ->YyM start hdr arr) /\ w2n hdr<=w2n mark/\ w2n mark<=w2n Yy/\ YcO entry hdr.
End QafJ.
Module QafK.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Parameters.
Import QafF QaOe QaS Qcc Qai Qan QcB QQ QG QT QJ Qac Qab Qar.
Open Scope N_scope.
Theorem YdPe {F}(start e:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)e ->mapped e/\YZ e/\YaJ(w2n YG)(globals e) /\ Yb5 e YcZ YcY YG.
Proof.
intros M B Prior Saved At;destruct(YdPZ start e(proj1 M)At)as(rlp&Visit&Eq).
destruct(YcWY start rlp(Yh guestFn_node_rlp)M B eq_refl Visit)as(Alloc&Layout).
split;[exact(path_mapped _ _ _ _ M At)|split].
- exact(Yme start e(Yh guestFn__node_rlp_fill)0 M B Prior Saved eq_refl At(N.le_0_l _)).
- change(YaJ(w2n YG)(globals(Yj e)) /\ Yb5(Yj e)YcZ YcY YG).
rewrite Eq;exact(conj Alloc Layout).
Qed.
End QafK.
Module QafL.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIw.
Import QAr.
Import alignment.
Import Parameters.
Import QaQ QAr QaT8 QaWd.
  Lemma YdPf {F}(s:state 64 F)fr node hp live kinds:holds(Ylx kinds live)(memory s) ->live node ->YMc s fr node hp live kinds ->memory s node<>panSem.Word(n2w 0).
Proof.
intros Graph In Saved Z;pose proof(proj1(Graph node In))as T;rewrite Z in T;unfold YMc in Saved.
destruct(kinds node);[contradiction| | |];apply(f_equal w2n)in T;vm_compute in T;discriminate T.
Qed.
End QafL.
Module QafM.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbe Qaa QbC QaZ Qad QaIw QaN Qms Qo6 QAr Qae QaC Qtf Qa8L.
Import Parameters.
Import Qo6 Qa7t QAr Qtf QaM.
Import alignment.
Import Qlc.
Import ProtectedGlobal.
Import QaSw QAT QdH QaTb QaTW Qtf Qo6 QaTZ QcQ QjB QaC QYC QaTV Qms Qa7t QaM Qsr QaQ Qa8L Qmh QAr Qae.
Import finite_map alist.
Import QN QT QU QJ Qad QaZ QaQ Qaa QoR QaC QaN Qmh QgM QaX QAT QQ QbX QaT.
Import SourceSemantics.
Import Qsr Qo6 QaSw QAr QaQ Qae.
Import panSem.
Import asm.
Import QaTV QN QT QU QAr Qae Qsr QaTZ QaTb QaTW QafD QaWd.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YdPg {F}(t:state 64 F)(live:word 64->Prop)(m:word 64->word_lab 64):=forall found,Ya t(strlit "found")found ->found<>n2w 0 ->exists c,Ya t(strlit "child")c/\live c/\m c<>panSem.Word(n2w 0).
Lemma YdPh {F}(s t:state 64 F)n i:code s=Yi ->Ya s(strlit "nd")n ->Ya s(strlit "i")(n2w i) ->evaluate(child_step,s)=(None,t) ->forall found,Ya t(strlit "found")found ->found<>n2w 0 ->memory s(Ylm(memory s)n i)<>panSem.Word(n2w 0).
Proof.
intros C Nd Idx Run f Fd Non.
destruct(Ya5 _ _ _ _ Run)as(x&Select&Rest);destruct(Ya5 _ _ _ _ Rest)as(y&Inc&Call).
destruct(Yc5 _ _ _ _ Select)as(v&Read& ->);pose proof(Ycfw s n i v Nd Idx Read)as ->.
destruct(Yc5 _ _ _ _ Inc)as(w&ReadI& ->).
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in Call end.
assert(Ch:Ya en(strlit "child")(Ylm(memory s)n i))by(unfold en,Ya;cbn[set_var locals];try rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YdPP en t _ f C Ch Call Fd Non)as(_&_&Tag&_);exact Tag.
Qed.
Theorem YdPi {F}(s t:state 64 F)live kinds n i m:code s=Yi ->holds(Ylx kinds live)(memory s) ->live n ->kinds n=branch_block ->Ya s(strlit "nd")n ->Ya s(strlit "i")(n2w i) ->i<=16 ->memory s=m ->YdPg s live m ->evaluate(While YaDm child_step,s)=(None,t) -> (exists j,i<=j<=16/\Ya t(strlit "i")(n2w j)) /\YdPg t live m/\memory t=m.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t i Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel C Graph In K Nd Idx Bound Mm Sel E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YaDm)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection E as<-;split;[exists i;split;[lia|exact Idx]|exact(conj Sel Mm)]].
assert(Nz:w<>n2w 0)by(intros ->;discriminate Active).
destruct(YaDn s w G Nz)as(j&J&Small);unfold Ya in J,Idx;rewrite Idx in J;injection J as<-.
assert(Lt:i<16).
{ change(YeS(n2w i)<YeS(n2w 16))in Small;unfold YeS in Small.
change(INT_MIN 64)with 9223372036854775808 in Small;change(dimword 64)with 18446744073709551616 in Small.
rewrite !w2n_n2w in Small;change(dimword 64)with 18446744073709551616 in Small;rewrite !N.mod_small in Small by lia;lia. }
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(Ys8 child_step eq_refl _ _ _ Step)as Ordinary;destruct r;contradiction||discriminate E. }
destruct(Ycfx(dec_clock s)mid live kinds n i C Graph In K Nd Idx Lt Step)as(Next&Ch&When).
pose proof(YdPh(dec_clock s)mid n i C Nd Idx Step)as TagW.
pose proof(YbHA child_step(dec_clock s)mid None eq_refl C Step)as Mem.
assert(Gm:holds(Ylx kinds live)(memory mid))by(rewrite Mem;exact Graph).
assert(Nm:Ya mid(strlit "nd")n)by(unfold Ya;rewrite(Ybg(strlit "nd")child_step eq_refl _ _ _ Step Logic.I);exact Nd).
assert(Mmid:memory mid=m)by(rewrite Mem;exact Mm).
assert(Sm:YdPg mid live m).
{ intros f Fd Non;eexists;split;[exact Ch|split;[exact(When f Fd Non)|rewrite<-Mm;exact(TagW f Fd Non)]]. }
pose proof(evaluate_clock _ _ _ _ Step)as B;cbn[clock dec_clock set_clock]in B.
destruct(IH(clock mid)ltac:(lia)mid t(i+1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Gm In K Nm Next ltac:(lia)Mmid Sm E)as((j&Bounds&Final) &Good&Mt);split;[exists j;split;[lia|exact Final]|exact(conj Good Mt)].
Qed.
Theorem YdPj {F}(s t:state 64 F)n fr i live kinds:code s=Yi ->holds(Ylx kinds live)(memory s) ->live n ->kinds n=branch_block ->Ya s(strlit "nd")n ->Ya s(strlit "top")fr ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(forall c,live c ->c<>(fr+n2w 16)%w) ->evaluate(Ycg0,s)=(None,t) -> (exists j,i<=j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\YdPg t live(memory t).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&Read&Body& ->);pose proof(YwA s _ fr 16 _ v Top Cur Read)as ->.
destruct(Ya5 _ _ _ _ Body)as(mid&Loop&Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Ne:Ya en(strlit "nd")n)by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Nd).
assert(Ie:Ya en(strlit "i")(n2w i))by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Init:YdPg en live(memory s)).
{ intros f Fd Non;unfold en,Ya in Fd;cbn[set_var locals]in Fd;try rewrite FLOOKUP_UPDATE in Fd;rewrite Zero in Fd;injection Fd as E;congruence. }
destruct(YdPi en mid live kinds n i(memory s)C Graph In K Ne Ie B eq_refl Init Loop)as((j&Bounds&Idx) &Sel&Mm).
assert(Tm:Ya mid(strlit "top")fr).
{ unfold Ya;rewrite(Ybg(strlit "top")(While YaDm child_step)eq_refl _ _ _ Loop Logic.I);unfold en;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Top. }
destruct(Qmh.header_store mid u _ fr 16(Var Local(strlit "i"))(n2w j)Tm Idx Store)as(L&_&W).
split;[exists j;split;[exact Bounds|change(memory u(fr+n2w 16)%w=Word(n2w j));rewrite W;destruct(decide _);congruence]|].
intros f Fd Non;assert(Fm:Ya mid(strlit "found")f).
{ unfold Ya in Fd;rewrite Yb18 in Fd by discriminate;rewrite L in Fd;exact Fd. }
destruct(Sel f Fm Non)as(c&Ch&Good&Tag);exists c;split;[apply YcJ;[discriminate|unfold Ya;rewrite L;exact Ch]|split;[exact Good|]].
change(memory u c<>Word(n2w 0));rewrite W;destruct(decide _)as[E|_];[exfalso;exact(Away c Good E)|rewrite Mm;exact Tag].
Qed.
Theorem YdPk {F}(s t:state 64 F)n fr i live kinds:code s=Yi ->holds(Ylx kinds live)(memory s) ->live n ->kinds n=extension_block ->Ya s(strlit "nd")n ->Ya s(strlit "top")fr ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(n+n2w 48)%w<>(fr+n2w 16)%w ->evaluate(Ycfs,s)=(None,t) -> (exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\YdPg t live(memory t).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run;destruct(YrC _ _ _ _ Run)as[(w&Guard&NZ&Take)| ->].
2:{split;[exists i;auto|intros found Fd Non;unfold Ya in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(Ya5 _ _ _ _ Take)as(x&Store&Tail);destruct(Ya5 _ _ _ _ Tail)as(y&Assign&Call).
destruct(Qmh.header_store s x(strlit "top")fr 16(panLang.Const(n2w 1))(n2w 1)Top eq_refl Store)as(Lx&_&Mx).
assert(Nx:Ya x(strlit "nd")n)by(unfold Ya;rewrite Lx;exact Nd).
destruct(memory s(n+n2w 48)%w)as[c]eqn:Cell.
assert(Cx:memory x(n+n2w 48)%w=Word c)by(rewrite Mx;destruct(decide _);congruence).
destruct(Yc5 _ _ _ _ Assign)as(v&Read& ->);pose proof(YwA x _ n 48 c v Nx Cx Read)as ->.
pose proof(proj2(Graph n In))as Edge;unfold YET in Edge;rewrite K,Cell in Edge.
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
assert(Ch:Ya en(strlit "child")c)by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ce:code en=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)C)).
destruct(Ycfr en t live c Ce Ch Edge Call)as(CT&Live).
pose proof(YbHA Ycfp en t None eq_refl Ce Call)as Mt.
split;[exists 1;split;[lia|]|intros f Fd Non;exists c;split;[exact CT|split;[exact(Live f Fd Non)|]]].
- rewrite Mt;change(memory x(fr+n2w 16)%w=Word(n2w 1));rewrite Mx;destruct(decide _);congruence.
- rewrite Mt;destruct(YdPP en t c f Ce Ch Call Fd Non)as(_&_&Tag&_);exact Tag.
Qed.
Theorem YdPl {F}(s t:state 64 F)hp live kinds n fr sp rest i:mapped s ->Yn s hp ->YjO(w2n hp)live kinds ->holds(Ylx kinds live)(memory s) ->YkH s sp(fr::rest) ->w2n hp<=w2n Yy ->live n ->Ya s(strlit "nd")n ->Ya s(strlit "k")(Ynl(kinds n)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->evaluate(YrN,s)=(None,t) -> (exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\YdPg t live(memory t).
Proof.
intros M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run.
pose proof Stack as(_&Low&Top&Base&_&_&Tail).
pose proof(YbGF _ _ _ Tail)as End;pose proof(w2n_lt hp).
assert(Fr16:w2n(fr+n2w 16)%w=w2n fr+16)by(apply Yq;unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall a,w2n a+8<=w2n hp ->a<>(fr+n2w 16)%w).
{ intros a Fit Eq;apply(f_equal w2n)in Eq;rewrite Fr16 in Eq;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
assert(Idle:t=s ->(exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\YdPg t live(memory t)).
{ intros ->;split;[exists i;auto|intros f Fd Non;unfold Ya in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(kinds n)eqn:K;cbn[Ynl]in Tag.
all:change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))Ycfs YbHE,s)=(None,t))in Run.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
3:{ change(evaluate(Ycfs,s)=(None,t))in Run.
apply(YdPk s t n fr i live kinds(proj1 M)Graph In K Nd Top Zero Cur B);[|exact Run].
pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[Yc6]in Fit.
apply Away;rewrite Yq by(change(dimword 64)with 18446744073709551616 in*;lia);lia. }
all:change(evaluate(YbHE,s)=(None,t))in Run;cbv[YbHE YrN YhW first_loop Yh guestFn__node_rlp_fill body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
1,2:change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;apply Idle;reflexivity.
destruct(YdPj s t n fr i live kinds(proj1 M)Graph In K Nd Top Zero Cur B ltac:(intros c Lc;apply Away;pose proof(proj1 Blocks c Lc);pose proof(YkQ(kinds c));lia)Run)as((j&Bounds&Cell) &Sel).
split;[exists j;split;[lia|exact Cell]|exact Sel].
Qed.
End QafM.
Module QafN.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbe Qaa Qan QaZ Qad QaIw QaT8 QaTJ Qms Qo6 QAr QcB Qae Qtr Qtf Qa8P.
Import Parameters.
Import QaTJ QaT8 Qo6 Qa7t QAr QcB Qtf QaM.
Import alignment.
Import QaDU Qa8P Qlc QaTJ.
Import QaT5 Qa4 ProtectedGlobal.
Import QaT0 QaSw QaL9 QAT QdH QaTW Qtf Qo6 Qms Qa7t QaM Qsr QaQ QaT6 QaT8 Qtr QAr Qae QcB Qa8M.
Import finite_map alist.
Import QN QT QU QJ Qad QaZ QcB QaQ Qfe Qaa QoR QgM QaX QAT Qan QQ QbX QaT.
Import SourceSemantics.
Import Qfe.
Import Qsr Qo6 QaSj QaDS QaA QaT5 QaDU QaSw QaT0 QAr QaQ Qtr QcB Qa8M Qae.
Import panSem.
Import asm.
Import Qtr Qae QcB Qsr QaTW QaTJ QaSj QaT6 QaT8 QaWd QaWc Qbe Qan QAr QaQ QT QiF Qad QN Qa7 QU QaM QJ QaZ Qaa QQ QcL.
Import Parameters SourceSemantics.
Import Qa4 ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QaA QtU QbY Qbe Qr7 Qa7t Qo6 Qtf QaDS QaDU Qg2 Qa8P Qms QN QT QU QbX QJ Qad QaZ QQ Qan Qaa QoR QgM QaX QAT Qsr QaT0 QaSw QAr QaQ Qtr QaSj Qfe QcB Qa8M Qae.
Import Base.
Import QAr QaQ QT QN QU QaT0 Qae QaL9 QaT5 QaVZ QafM.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition witness_edges {F}(s:state 64 F)live kinds:=forall n,live n ->match kinds n with|hashed_block=>True|extension_block=>theWord(memory s(n+n2w 48)%w)<>n|branch_block=>forall i,i<16 ->Ylm(memory s)n i<>n|leaf_block=>True end.
Definition YdPm {F}(s:state 64 F)(ws hp:word 64)lo hi live kinds:=Yn s hp/\w2n YG<=lo/\lo<=hi/\hi<=w2n ws/\aligned 3 ws/\w2n ws+40<=w2n hp/\ Ykp s hp lo hi kinds live/\YEj 0(w2n ws+40)kinds live/\ holds(indexed_cache_nodes live)(memory s) /\witness_edges s live kinds.
  Theorem YdPn {F}(s t:state 64 F)ws hp next lo hi live kinds:YdPm s ws hp lo hi live kinds ->w2n hp<=w2n next ->Yn t next -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YdPm t ws next lo hi live kinds.
Proof.
intros(H&L1&L2&L3&Al&Room& (Blocks&Graph&Slices) &Sep&Cache&Edges)Grow Next Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=Yc6(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite Yq by lia;lia. }
assert(G:forall a,Y4A kinds live a ->memory t a=memory s a).
{ intros a(n&In&Edge);pose proof(proj1 Blocks n In);destruct(YcIu(kinds n)n a ltac:(lia)Edge);apply Old;lia. }
split;[exact Next|split;[exact L1|split;[exact L2|split;[exact L3|split;[exact Al|split;[lia|]]]]]].
split;[split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split]|split;[exact Sep|split]].
- exact(holds_local(Ylx kinds live) (memory s) (memory t)G Graph).
- apply(holds_local(YMN lo hi kinds live)(memory s)(memory t));[|exact Slices];intros a Cell;destruct(YcfG _ _ _ Cell)as(n&off&I& -> &Fit&_);exact(Field n off I Fit).
- apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n&I& ->);apply Field;[assumption|pose proof(YkQ(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
+intros i B;unfold Ylm;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
      Lemma YdPo {F}(s:state 64 F)hp live kinds node a value:Yn s hp ->YjO(w2n hp)live kinds ->holds(Ylx kinds live)(memory s) ->live node ->w2n hp<=w2n Yy ->Yb5 s YcZ YcY YG ->w2n Yy<=w2n a ->YbiZ s node(Yjx a value).
Proof.
intros Heap Blocks Graph In Fit(St&Pad&Al&Ap&Rs&Rp)Region.
assert(Above:w2n YG<=w2n a)by(change(2701132496<=w2n a);change(2952790016<=w2n a)in Region;lia).
assert(Away:forall n,live n ->forall off,off<=24 ->a<>(n+n2w off)%w).
{ intros n Member off Small Eq;destruct Blocks as(Bounds&_);specialize(Bounds n Member).
assert(Room:w2n n+32<=w2n hp)by(destruct(kinds n);cbn in Bounds;lia).
subst a;rewrite Yq in Region by(pose proof(w2n_lt hp);lia);lia. }
split;[|split;[intro Eq;apply(Away node In 8 ltac:(lia));symmetry;exact Eq|split;[intro Eq;apply(Away node In 16 ltac:(lia));symmetry;exact Eq|split]]].
- intros b P;unfold Yn in Heap;rewrite Heap in P;injection P as<-;intros x Eq;change(x=a)in Eq;subst x;right;exact Region.
- intros _ st pad S P;rewrite St in S;injection S as<-;rewrite Pad in P;injection P as<-.
split;intros x Eq Over;change(x=a)in Eq;subst x;unfold Yok in Over;lia.
- intros child C(Nz&_);intro Eq;apply(Away child(Ycew s live kinds node child Graph In Nz C)24 ltac:(lia));symmetry;exact Eq.
Qed.
Theorem YdPp {F}(s t:state 64 F)hp live kinds node q:mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")node ->Yn s hp ->YjO(w2n hp)live kinds ->holds(Ylx kinds live)(memory s) ->live node ->w2n hp<=w2n Yy ->Yb5 s YcZ YcY YG ->YK8 s q node ->evaluate(Yzx,s)=(None,t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M Top Nd Heap Blocks Graph InN Fit Scratch Data E a Region.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Top,Nd in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Fr:Ya en(strlit "fr")q)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya en(strlit "node")node)by reflexivity.
assert(P:YbiZ en node(Yjx a(memory s a))).
{ exact(YdPo en hp live kinds node a(memory s a)Heap Blocks Graph InN Fit Scratch Region). }
exact(Ybia en mid node q(Yjx a(memory s a))rv M Fr N Data P eq_refl Run).
Qed.
Theorem YdPq {F}(s t:state 64 F)hp next live kinds node q fr:mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")node ->Yn s hp ->YjO(w2n hp)live kinds ->holds(Ylx kinds live)(memory s) ->live node ->w2n hp<=w2n Yy ->w2n hp<=w2n next ->w2n Yy<=w2n fr ->w2n fr+48<=dimword 64 ->Yb5 s YcZ YcY YG ->YK8 s q node ->YcfQ s fr hp live kinds ->evaluate(Yzx,s)=(None,t) ->YcfQ t fr next live kinds.
Proof.
intros M Top Nd Hp Blocks Graph In Cap Grow Low Room Lay Data Susp Run;pose proof Susp as(Saved&Safe).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(YcfR s t fr hp next live kinds Susp Grow Dom Be).
intros a[Fields|[Pos ->]].
- apply(YdPp s t hp live kinds node q M Top Nd Hp Blocks Graph In Cap Lay Data Run).
destruct Fields as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia.
- destruct(Safe Pos)as(Above&Disj);apply(YcfP s t hp live kinds q node _ M Hp Blocks Graph In Above);try assumption.
destruct Saved as(buf&len&f&Buf&Len&_&_&Size&_).
unfold Ybij in Pos;unfold Ybii;rewrite Buf;rewrite Len in Pos;exact(Size Pos).
Qed.
Theorem YdPr {F}(s t:state 64 F)(frames:list word64)hp next live kinds n q:mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")n ->Yn s hp ->YjO(w2n hp)live kinds ->holds(Ylx kinds live)(memory s) ->live n ->w2n hp<=w2n Yy ->w2n hp<=w2n next ->Yb5 s YcZ YcY YG ->YK8 s q n ->evaluate(Yzx,s)=(None,t) ->(forall fr,List.In fr frames ->Y4L s fr hp live kinds) ->forall fr,List.In fr frames ->Y4L t fr next live kinds.
Proof.
intros M Top Nd Hp Blocks Graph In Cap Grow Lay Data Run Old fr Member;specialize(Old fr Member).
pose proof Old as(Low&Room&_);apply(Ycfe s t fr hp next live kinds Old).
- intros off O;apply(YdPp s t hp live kinds n q M Top Nd Hp Blocks Graph In Cap Lay Data Run).
rewrite Yq by lia;lia.
- intros Susp;exact(YdPq s t hp next live kinds n q fr M Top Nd Hp Blocks Graph In Cap Grow Low Room Lay Data Susp Run).
Qed.
  Theorem YdPs {F}(s t:state 64 F)ws hp lo hi sp live kinds fr rest:mapped s ->YkH s sp(fr::rest) ->YdPm s ws hp lo hi live kinds ->w2n hp<=w2n Yy ->evaluate(YrN,s)=(None,t) ->YkH t sp(fr::rest) /\YdPm t ws hp lo hi live kinds/\forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Cap Run;pose proof Pool as(Hp&_).
pose proof Stack as(Sp&Low&Top&Base&NZ&Parent&Tail).
pose proof(YbGF _ _ _ Tail)as Room.
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(YbHC s t fr _(proj1 M)Top);assumption).
assert(Ht:Yn t hp)by(unfold Yn;rewrite(YbU(strlit "heap_ptr")_(YbM _ 4)YrN(scan_preserves_pointer(strlit "heap_ptr")ltac:(cbn;auto))s t None(proj1 M)Run);exact Hp).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;rewrite Yq in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
exact(conj(YbId s t sp fr rest(proj1 M)Stack Run)(conj(YdPn s t ws hp hp lo hi live kinds Pool(N.le_refl _)Ht Old)W)).
Qed.
Theorem witness_scan_frame {F}(s t:state 64 F)ws hp lo hi sp live kinds fr rest node i:mapped s ->YkH s sp(fr::rest) ->YdPm s ws hp lo hi live kinds ->w2n hp<=w2n Yy ->live node ->Ya s(strlit "nd")node ->Ya s(strlit "k")(Ynl(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YMc s fr node hp live kinds ->evaluate(YrN,s)=(None,t) ->YMc t fr node hp live kinds/\(exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\ YdPg t live(memory t) /\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Cap In Nd Tag Zero Ncell Cur B Saved Run.
pose proof Pool as(Hp&_&_&_&_&_& (Blocks&Graph&_) &_).
destruct(YdPl s t hp live kinds node fr sp rest i M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run)as(J&Sel).
destruct(YdPs s t ws hp lo hi sp live kinds fr rest M Stack Pool Cap Run)as(_&_&W).
pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbGF _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold YMc in*;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[Ynl]in Tag;change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))Ycfs YbHE,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(YbHE,s)=(None,t))in Run.
cbv[YbHE YrN YhW first_loop Yh guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(YcfR s t fr hp hp live kinds Saved(N.le_refl _)Dom Be).
intros a[Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf&len&f&Buf&Len&_&_&Size&_) &_).
unfold Ybii;unfold Ybij in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite Yq in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
      End QafN.
Module QafO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT Qms QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qms Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QsV QaSd QG QaSu QaTC QAr.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qbe QaIw QaSv QJ QaSu.
Import Parameters.
Import QaTD QAr QcT QaW QsV QaTC Qmf QJ QG Qe0 Qaez Qaf9 QafA QafB.
Local Example first_checks:Yxj gLT gTop/\Yxj gTop gR3/\Yxj gR3 gR2/\Yxj gR2 gR1/\Yxj gR1 gR0/\ Yxj gR0 gFr/\Yxj gFr gMk/\forallb(Yrq mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:Ye1 gLT QG.entry_call=[YC5] /\Ye1 gTop QG.entry_call=[YdKJ] /\ Ye1 gR3 QG.entry_call=[rb3] /\Ye1 gR2 QG.entry_call=[rb2] /\Ye1 gR1 QG.entry_call=[rb1] /\ Ye1 gR0 QG.entry_call=[YbHO] /\Ye1 gFr QG.entry_call=[fr_dec] /\Ye1 gMk QG.entry_call=[FB] /\ Ye1 sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:Yxj mW mS/\Yxj mS mF/\Yxj mF mCh/\Yxj mCh mK/\Yxj mK mR/\Yxj mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:Ye1 mS QG.entry_call=[scan_seq] /\Ye1 mF QG.entry_call=[YdOS] /\ Ye1 mCh QG.entry_call=[YdOR] /\Ye1 mK QG.entry_call=[k_dec] /\ Ye1 mR QG.entry_call=[YhW] /\Ye1 mL QG.entry_call=[YSr].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F)vnd vk:=set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qbe QaIw Qms QAr.
Import Parameters.
Import QAr QaM.
Import alignment.
Import Qlc.
Import ProtectedGlobal.
Import QAT QdH Qms QaM QaQ QAr.
Import finite_map alist.
Import QG QN QT QJ QaQ QoR QgM QaX QAT QcT QaW QbX QaT.
Import SourceSemantics.
Import QAr QaQ.
Import panSem.
Import asm.
Import QaWd QAr QaQ QT QiF QN Qa7 QaM QJ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7 Qg2 Qms QAr QaQ.
Import Base.
Import QAr QaQ QaW QN QT Qms QJ.
Import panProps.
Import QaM.
Import Qap Qbe Qms Qa7 QgM.
Import ProtectedGlobal.
Import QaSd.
Import QaSv QaSu QaTD QAr QcT QaW QsV QaTC Qmf QG Qe0 Qaez QJ Qaf9 QafA QafB.
Local Opaque evaluate Yi.
Import Qab.
          End QafO.
Module QFA.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbe Qaa Qan QaZ Qad QaIw QaT8 QAr QcB Qar Qae Qtr.
Import Parameters.
Import QaT8 Qar QAr QcB QaM.
Import alignment.
Import QaDT Qar Qlc.
Import QaDX ProtectedGlobal.
Import QaTE QaDN QaT0 QgL QaSw QaL9 QAT QdH QaM Qsr QaQ QaT8 Qtr QAr Qae QcB Qa8M.
Import finite_map alist.
Import QN QT QU QJ Qad QaZ QcB QaQ Qaa QoR Qar QgM QaX QAT Qan QQ QbX QaT.
Import SourceSemantics.
Import Qsr QaDT QaTE QaSw QgL QaT0 QAr QaQ Qtr QaDN QcB Qa8M Qae.
Import panSem.
Import asm.
Import Qtr QaDT Qae Qar QcB Qsr Qvp QaT8 QafL QaWd Qbe Qan QgL QAr QaQ QT QiF Qad QN Qa7 QU QaM QJ QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbY Qbe Qr7 Qvp QaDT Qg2 QN QT QU QbX QJ Qad QaZ QQ Qan Qaa QoR Qar QgM QaX QAT Qsr QaT0 QaDN QaSw QgL QAr QaQ Qtr QcB Qa8M Qae.
Import Base.
Import QgL QAr QaQ QT QN QU QaT0 Qae QaDX QaL9 QaTE.
Import alignment.
Import Parameters SourceSemantics.
Import QafN QaKS QaCq QaSw QaSx QaSy QgL Qsr.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YdPt(ptr len:word64):N:=(w2n ptr+w2n len+7)/8*8.
Definition YdPu(hp:word64)kinds(live:word64->Prop)(ptr len:word64):Prop:=w2n len<=heapEnd/\ ((n2w 0<+len)%w=true ->ordinaryDomain(byte_align ptr) /\w2n YG<=w2n(byte_align ptr) /\YdPt ptr len<=w2n hp/\ forall n,live n ->YdPt ptr len<=w2n n \/w2n n+Yc6(kinds n)<=w2n(byte_align ptr)).
Definition YdPv(hp:word64)(kinds:word64->trie_block_kind)(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=YceL kinds live;holds:=fun m=>forall n off,live n ->YU3(kinds n)=Some off ->ordinaryDomain(n+n2w off)%w/\ordinaryDomain(n+n2w(off+8))%w/\YdPu hp kinds live(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' W H n off In Eq;destruct(H n off In Eq)as(A&B&V);split;[exact A|split;[exact B|]].
rewrite(W(n+n2w off)%w),(W(n+n2w(off+8))%w);[exact V|exists n,off;auto|exists n,off;auto].
Defined.
Lemma YdPw(p:word64):w2n(byte_align p)=w2n p/8*8.
Proof. unfold byte_align;rewrite w2n_align;reflexivity. Qed.
Lemma YdPx(len:word64):(n2w 0<+len)%w=true ->1<=w2n len.
Proof.
intros Pos;destruct(N.eq_dec(w2n len)0)as[Z|NZ];[|lia].
assert(E:len=n2w 0)by(rewrite<-(n2w_w2n len)at 1;now rewrite Z);subst len;discriminate Pos.
Qed.
  Lemma YdPy(ptr len:word64):(n2w 0<+len)%w=true ->w2n(byte_align ptr)+8<=YdPt ptr len.
Proof.
intros Pos;pose proof(YdPx len Pos)as L;rewrite YdPw;unfold YdPt.
assert(D:(w2n ptr+8)/8=w2n ptr/8+1)by(rewrite<-(N.div_add(w2n ptr)1 8)by discriminate;reflexivity).
assert(M:(w2n ptr+8)/8<=(w2n ptr+w2n len+7)/8)by(apply N.div_le_mono;[discriminate|lia]).
nia.
Qed.
Lemma YdPz(ptr len:word64)(w:N):w2n ptr+w2n len<=w ->w mod 8=0 ->YdPt ptr len<=w.
Proof.
intros B Al;unfold YdPt.
assert(K:w=w/8*8)by(pose proof(N.div_mod w 8 ltac:(discriminate));lia).
assert(Le:(w2n ptr+w2n len+7)/8<=(w+7)/8)by(apply N.div_le_mono;[discriminate|lia]).
assert(E:(w+7)/8=w/8)by(rewrite K at 1;rewrite(N.div_add_l(w/8)8 7)by discriminate;change(7/8)with 0;lia).
lia.
Qed.
Lemma YdQ0 hp hp' kinds live m:w2n hp<=w2n hp' ->holds(YdPv hp kinds live)m ->holds(YdPv hp' kinds live)m.
Proof.
intros G H n off In Eq;destruct(H n off In Eq)as(A&B&L&V);split;[exact A|split;[exact B|split;[exact L|]]].
intros Pos;destruct(V Pos)as(D&Sp&E&Dj);split;[exact D|split;[exact Sp|split;[lia|exact Dj]]].
Qed.
  Lemma YdQ1 {F}(s:state 64 F)hp live kinds n:mapped s ->YjO(w2n hp)live kinds ->holds(Ylx kinds live)(memory s) ->holds(YdPv hp kinds live)(memory s) ->live n ->kinds n=leaf_block ->YbIi s hp n.
Proof.
intros M(Room&_)Graph Values In K;specialize(Room n In);rewrite K in Room;cbn[Yc6]in Room.
destruct(Graph n In)as(Tag&_);rewrite K in Tag;specialize(Values n 48 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(n+n2w 48)%w/\ordinaryDomain(n+n2w 56)%w/\YdPu hp kinds live(theWord(memory s(n+n2w 48)%w))(theWord(memory s(n+n2w 56)%w)))in Values.
destruct(memory s(n+n2w 48)%w)as[ptr]eqn:P;destruct(memory s(n+n2w 56)%w)as[len]eqn:L.
destruct Values as(Pd&Ld&Bound&First);change(w2n len<=heapEnd)in Bound.
destruct(YbKm s ptr len)as(f&Byte);[intro Pos;rewrite(proj2 M);exact(proj1(First Pos))|].
exists ptr,len,f;split;[destruct(memory s n);change(theWord(Word w)=n2w 1)in Tag;cbn[theWord]in Tag;congruence|].
split;[exact Room|split;[exact P|split;[exact L|split;[rewrite(proj2 M);exact Pd|split;[rewrite(proj2 M);exact Ld|split;[exact Byte|split;[|exact Bound]]]]]]].
intro Pos;cbn[theWord]in First;destruct(First Pos)as(_&_&E&_);pose proof(YdPy ptr len Pos);lia.
Qed.
Theorem YdQ2 {F}(s:state 64 F)hp kinds live node:mapped s ->w2n hp<=w2n Yy ->(forall n,live n ->w2n YG+16<=w2n n) ->YjO(w2n hp)live kinds ->holds(Ylx kinds live)(memory s) ->holds(YdPv hp kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->live node ->kinds node=branch_block ->(forall i,i<16 ->Ylm(memory s)node i<>node) ->Yb5 s YcZ YcY YG ->YbKn s node hp YcZ YcY.
Proof.
intros M Cap High(Fit&Apart)Graph Values Cache In K NotSelf(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edges);rewrite K in Tag,Edges;cbn[YET]in Edges.
assert(TagW:memory s node=Word(n2w 3))by(destruct(memory s node)as[w];change(w=n2w 3)in Tag;rewrite Tag;reflexivity).
specialize(Values node 160 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(node+n2w 160)%w/\ordinaryDomain(node+n2w 168)%w/\YdPu hp kinds live(theWord(memory s(node+n2w 160)%w))(theWord(memory s(node+n2w 168)%w)))in Values.
destruct Values as(_&_&Length&Value).
assert(Geo:forall c,live c ->32<=Yc6(kinds c) /\w2n c+Yc6(kinds c)<=w2n hp/\w2n YG+16<=w2n c)by(intros c H;auto using YkQ).
destruct(Geo node In)as(_&Size&Above);rewrite K in Size;cbn[Yc6]in Size.
pose proof(Cache node In)as(Al&_).
apply(YcEC s(fun c=>live c/\c<>node)node hp _ _ M).
split;[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Above;lia|split;[exact Al|split;[exact Size|split;[exact Cap|split;[exact As|split;[exact Ap|split;[unfold after_workspace;lia|split;[exact TagW|split;[exact Length|]]]]]]]]].
split.
- intros Pos;destruct(Value Pos)as(Dom&Spg&End&Disj);pose proof(YdPy(theWord(memory s(node+n2w 160)%w))_ Pos)as First.
split;[rewrite(proj2 M);exact Dom|split;[lia|split;[unfold after_workspace;lia|]]].
destruct(Disj node In)as[E|E];[left;lia|right;rewrite K in E;cbn[Yc6]in E;exact E].
- split;[intros i I Non;destruct(Edges i I)as[Zero|Member];[contradiction|split;[exact Member|apply NotSelf;exact I]]|].
split.
+intros c(Ic&Ne);destruct(Geo c Ic)as(Min&FitC&Hi);destruct(Cache c Ic)as(_&Dom&Len).
split;[lia|split;[unfold after_workspace;lia|split;[destruct(Apart c node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X]|split;[exact Dom|split;[exact Len|]]]]].
intros Pos;destruct(Value Pos)as(_&_&_&Disj);pose proof(YdPy(theWord(memory s(node+n2w 160)%w))_ Pos)as First.
destruct(Disj c Ic)as[E|E];[left;lia|right;lia].
+intros c d(Ic&_) (Id&_);destruct(decide(c=d))as[Eq|Ne];[left;exact Eq|right;destruct(Geo c Ic), (Geo d Id);destruct(Apart c d Ic Id Ne);unfold Ybez;lia].
Qed.
  Definition YM2 {F}(s:state 64 F)(hp:word64)live kinds:=Yn s hp/\YjO(w2n hp)live kinds/\holds(Ylx kinds live)(memory s) /\ (forall n,live n ->w2n YG+16<=w2n n) /\holds(YdPv hp kinds live)(memory s) /\ holds(indexed_cache_nodes live)(memory s) /\witness_edges s live kinds.
Theorem YdQ3 {F}(s:state 64 F)hp live kinds node:mapped s ->YM2 s hp live kinds ->w2n hp<=w2n Yy ->live node ->memory s node<>panSem.Word(n2w 0) ->Yb5 s YcZ YcY YG ->Y64 s node hp.
Proof.
intros M(H&Blocks&Graph&High&V&Cache&Edges)Cap In NonHash Layout.
pose proof(Edges node In)as Ed;destruct(kinds node)eqn:K.
- exfalso;apply NonHash;pose proof(proj1(Graph node In))as Tag;rewrite K in Tag.
destruct(memory s node)as[w];change(w=n2w 0)in Tag;now subst.
- left;exact(YdQ1 s hp live kinds node M Blocks Graph V In K).
- right;exists YcZ,YcY;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|left]].
rename Ed into E;destruct(memory s(node+n2w 48)%w)as[c]eqn:Child;change(c<>node)in E.
destruct(decide(c=n2w 0))as[->|Non].
+pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[Yc6]in Size.
pose proof(High node In);pose proof(proj1(Cache node In))as Al;pose proof(proj1(Graph node In))as T;rewrite K in T.
apply(YcfD s node hp M ltac:(lia)Al Size Cap);[destruct(memory s node)as[w];change(w=n2w 2)in T;rewrite T;reflexivity|exact Child].
+exact(indexed_extension_input s YG hp kinds live node c M(N.le_refl _)Cap High Blocks Graph Cache In K Child Non E Layout).
- right;exists YcZ,YcY;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|right;split]].
+pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[Yc6]in Size;lia.
+exact(YdQ2 s hp kinds live node M Cap High Blocks Graph V Cache In K Ed Layout).
Qed.
Theorem YdQ4 {F}(s t:state 64 F)hp next live kinds:YM2 s hp live kinds ->w2n hp<=w2n next ->Yn t next -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YM2 t next live kinds.
Proof.
intros(H&Blocks&Graph&High&Values&Cache&Edges)Grow Next Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=Yc6(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite Yq by lia;lia. }
assert(G:forall a,Y4A kinds live a ->memory t a=memory s a).
{ intros a(n&In&Edge);pose proof(proj1 Blocks n In);destruct(YcIu(kinds n)n a ltac:(lia)Edge);apply Old;lia. }
split;[exact Next|split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split;[|split;[exact High|split;[|split]]]]].
- exact(holds_local(Ylx kinds live) (memory s) (memory t)G Graph).
- apply(YdQ0 hp next kinds live _ Grow);apply(holds_local(YdPv hp kinds live)(memory s)(memory t));[|exact Values].
intros a Cell;destruct(YcfG _ _ _ Cell)as(n&off&I& -> &Fit&_);exact(Field n off I Fit).
- apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n&I& ->);apply Field;[assumption|pose proof(YkQ(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
+intros i B;unfold Ylm;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
  Theorem YdQ5 {F}(s t:state 64 F)hp live kinds fr node:mapped s ->YM2 s hp live kinds ->w2n hp<=w2n Yy ->live node ->Yb5 s YcZ YcY YG ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YK8 s fr node ->evaluate(Yzx,s)=(None,t) ->exists next,w2n hp<=w2n next<=w2n Yy/\YM2 t next live kinds.
Proof.
intros M(H&Blocks&Graph&High&Values&Cache&Edges)Cap In Layout Top Nd Data Run.
assert(Nodes:forall n,live n ->w2n YG<=w2n n)by(intros n I;pose proof(High n I);lia).
destruct(Ybir Yzx s t hp None ltac:(vm_compute;reflexivity)M H Cap Run Logic.I)as(next&Next&Growth).
assert(Field:forall n off,live n ->off+8<=Yc6(kinds n) ->(node<>n \/(off<>8/\off<>16)) ->off<>24 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off Nn Fit O O24;exact(Ycfb s t hp live kinds fr node n off M H Blocks Graph Nodes In Nn Fit O O24 Layout Top Nd Data Run). }
assert(Frame:forall a,Y4A kinds live a ->memory t a=memory s a).
{ intros a(n&Nn& [->|E]).
- pose proof(Field n 0 Nn ltac:(pose proof(YkQ(kinds n));lia)ltac:(right;lia)ltac:(lia))as W;rewrite(proj1 WORD_ADD_0)in W;exact W.
- destruct(kinds n)eqn:K in E;try contradiction.
+subst a;exact(Field n 48 Nn ltac:(rewrite K;cbn[Yc6];lia)ltac:(right;lia)ltac:(lia)).
+destruct E as(i&I& ->);exact(Field n(32+i*8)Nn ltac:(rewrite K;cbn[Yc6];lia)ltac:(right;lia)ltac:(lia)). }
exists next;split;[exact Growth|].
split;[exact Next|split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split;[|split;[exact High|split;[|split]]]]].
- exact(holds_local(Ylx kinds live) (memory s) (memory t)Frame Graph).
- apply(YdQ0 hp next kinds live _(proj1 Growth));apply(holds_local(YdPv hp kinds live)(memory s)(memory t));[|exact Values].
intros a Cell;destruct(YcfG _ _ _ Cell)as(n&off&Nn& -> &Fit&K).
apply Field;[exact Nn|exact Fit| |];destruct K as[[_ L]|[_ L]];intuition lia.
- intros n Nn;destruct(Cache n Nn)as(Al&Dom&Old);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=node))as[->|Ne].
+destruct(YbiQ s t fr node M Top Nd Data Run)as(buf&bytes&_&Room&_&Len&_).
rewrite Len;change(w2n(n2w bytes:word64)<=heapEnd);change(w2n Yy)with 2952790016 in Room;rewrite w2n_n2w,N.mod_small;[change heapEnd with 33806089704;lia|change(dimword 64)with 18446744073709551616;lia].
+pose proof(YkQ(kinds n))as Size.
rewrite(Field n 16 Nn ltac:(lia) (or_introl(not_eq_sym Ne))ltac:(lia));exact Old.
- intros n Nn;pose proof(Edges n Nn)as E;destruct(kinds n)eqn:K;try exact E.
+rewrite Frame;[exact E|exists n;split;[exact Nn|right;rewrite K;reflexivity]].
+intros i I;unfold Ylm;rewrite Frame;[exact(E i I)|exists n;split;[exact Nn|right;rewrite K;exists i;auto]].
Qed.
  Theorem YdQ6 {F}(s:state 64 F)(hp fp sp:word 64)fr node live kinds:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YM2 s hp live kinds ->live node ->Yb5 s YcZ YcY YG ->YMc s fr node hp live kinds ->YK8 s fr node.
Proof.
intros M Ap Ord Pool In Layout Saved.
pose proof Pool as(_&_&Graph&_).
pose proof(YdPf s fr node hp live kinds Graph In Saved)as NonHash.
pose proof(YdQ3 s hp live kinds node M Pool(proj1(proj2 Ord))In NonHash Layout)as Input.
pose proof(proj1(Graph node In))as Tag;unfold YMc in Saved.
destruct(kinds node)eqn:K;[contradiction|left;exact Saved| |].
all:apply Ybif;exists hp,fp,sp;split;[exact Ap|split;[exact Ord|right]];destruct Input as[(v&len&f&TL&_)|(st&pad&St&Pad& [Ext|(_&Br)])].
all:try solve[rewrite TL in Tag;discriminate].
all:exists st,pad;split;[exact St|split;[exact Pad|]].
- left;exact(conj Ext(proj1 Saved)).
- pose proof(proj1 Br)as TB;rewrite TB in Tag;discriminate.
- destruct Ext as(c&tag&len&TE&_);rewrite TE in Tag;discriminate.
- right;exact(conj Br Saved).
Qed.
End QFA.
Module QafP.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbe Qaa QbC Qan QaZ Qad QaIw QaN QaTK QaT8 QaTJ Qms Qo6 QAr QcB Qar Qae Qtr QaC Qtf Qa8L QgX Qa8Q Qa8P.
Import Parameters.
Import QaTN QaTX QaTK QaTJ QaT8 Qo6 Qar Qqu Qa7t QAr QcB Qu8 Qtf QaM QgX.
Import alignment.
Import QaDU Qa8P QuD QaTQ QaTM QaTK Qar QaTP QkU QaSk Qlc QaTJ QgX.
Import QaT5 QaDX Qa4 ProtectedGlobal.
Import QZs QAT QdH Qqu QaTW Qtf Qo6 QaC Qms Qa7t QaM QaQ Qa8L QaT6 QaT8 Qtr QAr Qae QcB Qa8M.
Import finite_map alist.
Import QN QT QU QJ Qad QaZ QcB QaQ Qaa QoR Qar QgX QaC QaN QgM QaX QAT Qan QQ QbX QaT.
Import SourceSemantics.
Import Qo6 Qa8Q QaSk QaT5 QaDU QZs QAr QaQ Qtr QcB Qa8M Qae.
Import panSem.
Import asm.
Import Qtr Qae Qar QcB QaTW QaTJ QaSk QaT6 QaT8 QaWd Qbe Qan QAr QaQ QT QiF Qad QN Qa7 QU QaM QJ QaC QbC QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import Qa4 ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbY Qbe Qr7 Qa8L Qa8Q Qa7t Qo6 Qtf QaDU QkU Qg2 QuD Qa8P Qqu Qms QN QT QU QbX QJ Qad QaZ QQ Qan Qaa QoR Qar QgX QaC QaN QgM QaX QAT QAr QaQ Qtr QcB Qa8M Qae QZs.
Import Base.
Import QAr QaQ QT QN QU Qae QaDX QaT5 QafM.
Import alignment.
Import Parameters SourceSemantics.
Import QafM QafN.
Open Scope N_scope.
Import QFA.
Local Opaque evaluate Yi.
  Theorem YdQ7 {F}(s t:state 64 F)hp sp live kinds fr rest:mapped s ->YkH s sp(fr::rest) ->YM2 s hp live kinds ->w2n hp<=w2n Yy ->evaluate(YrN,s)=(None,t) ->YkH t sp(fr::rest) /\YM2 t hp live kinds/\forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Cap Run;pose proof Pool as(Hp&_).
pose proof Stack as(Sp&Low&Top&Base&NZ&Parent&Tail).
pose proof(YbGF _ _ _ Tail)as Room.
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(YbHC s t fr _(proj1 M)Top);assumption).
assert(Ht:Yn t hp)by(unfold Yn;rewrite(YbU(strlit "heap_ptr")_(YbM _ 4)YrN(scan_preserves_pointer(strlit "heap_ptr")ltac:(cbn;auto))s t None(proj1 M)Run);exact Hp).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;rewrite Yq in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
exact(conj(YbId s t sp fr rest(proj1 M)Stack Run)(conj(YdQ4 s t hp hp live kinds Pool(N.le_refl _)Ht Old)W)).
Qed.
Theorem YdQ8 {F}(s t:state 64 F)hp sp live kinds fr rest node i:mapped s ->YkH s sp(fr::rest) ->YM2 s hp live kinds ->w2n hp<=w2n Yy ->live node ->Ya s(strlit "nd")node ->Ya s(strlit "k")(Ynl(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YMc s fr node hp live kinds ->evaluate(YrN,s)=(None,t) ->YMc t fr node hp live kinds/\(exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\ YdPg t live(memory t) /\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Cap In Nd Tag Zero Ncell Cur B Saved Run.
pose proof Pool as(Hp&Blocks&Graph&_).
destruct(YdPl s t hp live kinds node fr sp rest i M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run)as(J&Sel).
destruct(YdQ7 s t hp sp live kinds fr rest M Stack Pool Cap Run)as(_&_&W).
pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbGF _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold YMc in*;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[Ynl]in Tag;change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))Ycfs YbHE,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(YbHE,s)=(None,t))in Run.
cbv[YbHE YrN YhW first_loop Yh guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(YcfR s t fr hp hp live kinds Saved(N.le_refl _)Dom Be).
intros a[Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf&len&f&Buf&Len&_&_&Size&_) &_).
unfold Ybii;unfold Ybij in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite Yq in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
  Theorem YdQ9 {F}(s t:state 64 F)hp fp sp live kinds frames node:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YkH s sp frames ->YM2 s hp live kinds ->live node ->memory s node<>panSem.Word(n2w 0) ->Yb5 s YcZ YcY YG ->Ya s(strlit "child")node ->(forall fr,List.In fr frames ->Y4L s fr hp live kinds) ->evaluate(YL8,s)=(None,t) -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~YxJ live kinds a ->memory t a=memory s a) /\ exists q next,YkH t q(q::frames) /\w2n hp<=w2n next<=w2n Yy/\ YM2 t next live kinds/\Y7R t(q::frames)next live kinds.
Proof.
intros M Ap Ord Stack Pool In NonHash Lay Ch Wait Run.
pose proof Pool as(Hp0&Blocks&Graph&Floor&_).
pose proof Ord as(_&Cap&Lo&Order&Upper&Alh&_);pose proof Ap as(Hp&Fp&Sp).
pose proof(YdQ3 s hp live kinds node M Pool Cap In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=Ynl(kinds node))in Tag;subst k.
destruct(Ycfo s t hp fp sp frames node live kinds M Ap Ord Stack Ch Input Blocks In Mem ltac:(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia)Run)as(heap&H&Data&Cur).
destruct(Ycfn s t hp fp sp frames node M Ap Ord Stack Ch Input Run)as(Packed&Nd&_).
pose proof Stack as(_&_&Top&Links).
destruct(YbGO s t sp fp hp node frames(proj1 M)Sp Fp ltac:(unfold scratchStart in Lo;lia)Top Links Ch Hp Cap Lo Run)as(q&_&_&_&_&_&Old).
destruct(Ybir YL8 s t hp None ltac:(vm_compute;reflexivity)M Hp Cap Run Logic.I)as(next&Next&Grow).
pose proof H as H';unfold Yn in H';rewrite H' in Next;injection Next as E;subst next.
pose proof(YdQ4 s t hp heap live kinds Pool(proj1 Grow)H(fun a B=>Old a(or_introl B)))as Pt.
split;[intros a _ B _;exact(Old a(or_introl B))|].
exists(Yp9(n2w 48)sp),heap;split;[exact Packed|split;[exact Grow|split;[exact Pt|]]].
pose proof Packed as(_&Lower&_&_&_&_&Tail);pose proof(YbGF _ _ _ Tail)as End.
split.
- split;[exact Lower|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]].
- intros p Member;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Ycfk s t p hp heap live kinds(Wait p Member)(proj1 Grow)Dom Be).
intros a[Older|Above];apply Old;[left;exact Older|right;pose proof(Ycey _ _ _(proj2(proj2(proj2 Stack)))p Member);lia].
Qed.
  Theorem YdQA {F}(s t:state 64 F)hp live kinds node sp fr rest:mapped s ->YkH s sp(fr::rest) ->Ya s(strlit "nd")node ->YM2 s hp live kinds ->w2n hp<=w2n Yy ->live node ->Yb5 s YcZ YcY YG ->YK8 s fr node ->(forall p,List.In p rest ->Y4L s p hp live kinds) ->evaluate(YW7,s)=(None,t) -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~YxJ live kinds a ->memory t a=memory s a) /\ exists next,w2n hp<=w2n next<=w2n Yy/\YM2 t next live kinds/\YkH t sp rest/\ forall p,List.In p rest ->Y4L t p next live kinds.
Proof.
intros M Packed Nd Pool Cap In Lay Data Rest Run.
pose proof Pool as(Hp&Blocks&Graph&_).
pose proof Packed as(_&Low&Top&Links);change(Ya s(strlit "top")fr)in Top.
assert(W:forall mid,evaluate(Yzx,s)=(None,mid) ->forall a,List.In a(fr::rest) ->memory mid a=memory s a).
{ intros mid E a I;apply(YdPp s mid hp live kinds node fr M Top Nd Hp Blocks Graph In Cap Lay Data E).
pose proof(Ycey _ _ _ Links a I);change(2952790016<=w2n sp)in Low;change(2952790016<=w2n a);lia. }
destruct(YbIX s t sp fr rest(proj1 M)Packed W Run)as(Stack&_).
destruct(Ya5 _ _ _ _ Run)as(mid&Fin&Pop);change(evaluate(Yzx,s)=(None,mid))in Fin.
destruct(YdQ5 s mid hp live kinds fr node M Pool Cap In Lay Top Nd Data Fin)as(next&Grow&P).
destruct(Yc5 _ _ _ _ Pop)as(v&_& ->).
split;[intros a A B C;exact(YcfP s mid hp live kinds fr node a M Hp Blocks Graph In A B C Lay Top Nd Data Fin)|].
exists next;split;[exact Grow|split;[exact P|split;[exact Stack|]]].
exact(YdPr s mid rest hp next live kinds node fr M Top Nd Hp Blocks Graph In Cap(proj1 Grow)Lay Data Fin Rest).
Qed.
Theorem YdQB {F}(s u t:state 64 F)hp fp sp fr rest live kinds node i:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YkH s sp(fr::rest) ->YM2 s hp live kinds ->live node ->Yb5 s YcZ YcY YG ->Ya s(strlit "nd")node ->Ya s(strlit "k")(Ynl(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YMc s fr node hp live kinds ->(forall p,List.In p rest ->Y4L s p hp live kinds) ->evaluate(YrN,s)=(None,u) ->evaluate(If Yb77 YL8 YW7,u)=(None,t) ->exists frames ptr next,YkH t ptr frames/\YM2 t next live kinds/\Y7R t frames next live kinds/\ w2n hp<=w2n next/\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~YxJ live kinds a ->memory t a=memory s a).
Proof.
intros M Ap Ord Stack Pool In Lay Nd Tag Zero Ncell Cur Bound Data Wait Scan Choice.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(Ycfl s u hp fp sp fr rest live kinds M Ap Ord Stack Lay Wait Scan)as(Au&Lu&Wu&_).
destruct(YdQ7 s u hp sp live kinds fr rest M Stack Pool Cap Scan)as(Su&Pu&ScanWords).
assert(Old:forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
{ pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbGF _ _ _ Tail)as Room.
intros a B;apply ScanWords;intros ->;rewrite Yq in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
destruct(YdQ8 s u hp sp live kinds fr rest node i M Stack Pool Cap In Nd Tag Zero Ncell Cur Bound Data Scan)as(Du& (j&Bj&J) &Sel&Nu).
pose proof(YI _ _ _ _ Scan M)as Mu.
assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;rewrite(Ybg(strlit "nd")YrN eq_refl _ _ _ Scan Logic.I);exact Nd).
destruct(YbGB s u YrN _ _ eq_refl Zero Scan)as(found&Fd).
change(evaluate(If(Cmp asm.NotEqual(Var Local(strlit "found"))(panLang.Const(n2w 0)))YL8 YW7,u)=(None,t))in Choice.
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite Fd in Choice.
destruct(decide(found=n2w 0))as[->|NZ].
- change(evaluate(YW7,u)=(None,t))in Choice.
pose proof(YdQ6 u hp fp sp fr node live kinds Mu Au Ord Pu In Lu Du)as Fin.
destruct(YdQA u t hp live kinds node sp fr rest Mu Su Ndu Pu Cap In Lu Fin Wu Choice)as(Saved&next&Grow&P&S&W).
exists rest,sp,next;split;[exact S|split;[exact P|split;[exact(Ycfi t rest next live kinds W)|split;[exact(proj1 Grow)|intros a A B C;rewrite(Saved a A B C);exact(Old a B)]]]].
- assert(Test:bool_decide(found=n2w 0)=false)by(destruct(bool_decide(found=n2w 0))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
assert(Compare:asm.word_cmp asm.NotEqual found(n2w 0)=true)by(change(negb(bool_decide(found=n2w 0))=true);rewrite Test;reflexivity).
cbn[ValWord]in Choice;rewrite Compare in Choice;change(evaluate(YL8,u)=(None,t))in Choice.
destruct(Sel found Fd NZ)as(c&Ch&Live&TagC).
pose proof(Ycfu s u(kinds node)found Tag Zero Scan Fd NZ)as Kind.
assert(Parent:Y4L u fr hp live kinds).
{ pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbGF _ _ _ Tail)as End.
split;[change(2952790016<=w2n fr);change(2952790016<=w2n sp)in Low;lia|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,j;repeat first[assumption|split]]]. }
destruct(YdQ9 u t hp fp sp live kinds(fr::rest)c Mu Au Ord Su Pu Live TagC Lu Ch ltac:(intros p[<-|I];[exact Parent|exact(Wu p I)])Choice)as(Saved&q&next&S&Grow&P&Frames).
exists(q::fr::rest),q,next;split;[exact S|split;[exact P|split;[exact Frames|split;[exact(proj1 Grow)|intros a A B C;rewrite(Saved a A B C);exact(Old a B)]]]].
Qed.
  Theorem YdQC {F}(s t:state 64 F)hp sp fr rest live kinds:mapped s ->YZ s ->YkH s sp(fr::rest) ->YM2 s hp live kinds ->Y7R s(fr::rest)hp live kinds ->Yb5 s YcZ YcY YG ->evaluate(YhW,s)=(None,t) ->exists frames ptr next,YkH t ptr frames/\YM2 t next live kinds/\Y7R t frames next live kinds/\ w2n hp<=w2n next/\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~YxJ live kinds a ->memory t a=memory s a).
Proof.
intros M(heap&fp&ptr& (H&Fp&Sp) &Ord)Stack Pool((LowFr&Room&node&i&In&Bound&Ncell&Cur&Data) &Wait)Lay Run.
pose proof Pool as(Hp&_&Graph&_);unfold Yn in Hp;rewrite Hp in H;injection H as<-.
pose proof Stack as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
destruct(Yd3 _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
pose proof(YwA s _ fr 8 node nd Top Ncell Read)as ->.
destruct(Yd3 _ _ _ _ _ _ A)as(k&b&ReadK&B& ->).
pose proof(proj1(Graph node In))as Tg;destruct(memory s node)as[tag]eqn:N;change(tag=Ynl(kinds node))in Tg;subst tag.
lazymatch type of ReadK with eval ?u _=_=>assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);assert(Kv:k=ValWord(Ynl(kinds node)))by(apply(YwA u _ node 0 _ _ Ndu);[rewrite(proj1 WORD_ADD_0);exact N|exact ReadK])end.
subst k;destruct(Yd3 _ _ _ _ _ _ B)as(c&d& [= <-] &D& ->);destruct(Yd3 _ _ _ _ _ _ D)as(f&last& [= <-] &E& ->).
destruct(Ya5 _ _ _ _ E)as(mid&Scan&Choice);lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(K:Ya en YbB fr/\Ya en(strlit "nd")node/\Ya en(strlit "k")(Ynl(kinds node)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,YbB,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Pack:YkH en sp(fr::rest))by(exact(conj G(conj Low(conj T Links)))).
destruct(YdQB en mid last hp fp sp fr rest live kinds node i M(conj Hp(conj Fp G))Ord Pack Pool In Lay Nd Kind Zero Ncell Cur Bound Data Wait Scan Choice)as(frames&nextptr&next&Final&P&Walk).
exists frames,nextptr,next;split;[repeat(apply YbIg;[discriminate|]);exact Final|].
exact(conj P Walk).
Qed.
Theorem YdQD {F}(s t:state 64 F)hp sp fr rest live kinds:mapped s ->YZ s ->YkH s sp(fr::rest) ->YM2 s hp live kinds ->Y7R s(fr::rest)hp live kinds ->Yb5 s YcZ YcY YG ->evaluate(YhW,s)=(None,t) ->exists frames ptr next,YkH t ptr frames/\YM2 t next live kinds/\Y7R t frames next live kinds.
Proof.
intros. pose proof(YdQC s t hp sp fr rest live kinds)as Hfr.
repeat match type of Hfr with ?A ->_=>let HA:=fresh in assert(HA:A)by assumption;specialize(Hfr HA);clear HA end.
destruct Hfr as(frames&ptr&next&Stack&Pool&Walk&_);exists frames,ptr,next;auto.
Qed.
End QafP.
Module QafQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QkU QQ QT Qms QJ Qjb.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgX.
Import asm.
Import Qap Qbe Qms Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal Qo6 QgS Qa4.
Import Qsw.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QaSc QsV Qp0 QQ QaSd Qar QG Qtr QvY QaSu QaTC QaT8 Qae QAr Qan.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbe Qad QaIw QaSv QaT1 QaT2 QaSz Qae QcB Qar Qo6 Qsw Qtr QJ Qbb QUd QGF QaSu Qan.
Import Parameters.
Import QaTD QaTK QaT8 QAr QcT QaW QsV Qsw QaTC QaT3 QaSc Qp0 QaTg QaT2 QaT1 QaSz Qmf QJ QG Qe0 QaTB Qbb Qaf8 Qa7t Qaez Qaf9 QafA QafB.
Local Example first_checks:Yxj gLT gTop/\Yxj gTop gR3/\Yxj gR3 gR2/\Yxj gR2 gR1/\Yxj gR1 gR0/\ Yxj gR0 gFr/\Yxj gFr gMk/\forallb(Yrq mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:Ye1 gLT QG.entry_call=[YC5] /\Ye1 gTop QG.entry_call=[YdKJ] /\ Ye1 gR3 QG.entry_call=[rb3] /\Ye1 gR2 QG.entry_call=[rb2] /\Ye1 gR1 QG.entry_call=[rb1] /\ Ye1 gR0 QG.entry_call=[YbHO] /\Ye1 gFr QG.entry_call=[fr_dec] /\Ye1 gMk QG.entry_call=[FB] /\ Ye1 sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:Yxj mW mS/\Yxj mS mF/\Yxj mF mCh/\Yxj mCh mK/\Yxj mK mR/\Yxj mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:Ye1 mS QG.entry_call=[scan_seq] /\Ye1 mF QG.entry_call=[YdOS] /\ Ye1 mCh QG.entry_call=[YdOR] /\Ye1 mK QG.entry_call=[k_dec] /\ Ye1 mR QG.entry_call=[YhW] /\Ye1 mL QG.entry_call=[YSr].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F)vnd vk:=set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbe Qan Qad QaIw QaTK QaT8 QaSz Qms Qo6 QAr QcB Qar Qae Qtr Qa8L QgS QgX.
Import Parameters.
Import QaTN QaTK QaT8 QaSz Qo6 QgS Qar Qa7t QAr QcB QaM QgX.
Import alignment.
Import QaT1 QaTK Qar QkU Qlc QgX.
Import QGF Qp0 Qa4 ProtectedGlobal.
Import QAT QdH Qo6 QgS Qms Qa7t QaM Qsr QaQ Qa8L QaT8 QaSz Qtr QAr Qae QcB.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qad Qjb QcB QaQ QoR Qar QgX QgS QgM QaX QAT QcT QaW QGF Qan QQ QbX QaT.
Import SourceSemantics.
Import Qsr Qo6 QaA QAr QaQ Qtr QcB Qae.
Import panSem.
Import asm.
Import QaSz Qtr Qae Qar QcB Qsr QGF QaT1 QaT8 QaWd QAr QaQ QT QiF Qad QN Qa7 QU QaM QJ QQ Qbb.
Import Parameters SourceSemantics.
Import Qad Qa4 ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QaA QtU QbX QbY Qbe Qr7 QgX Qa8L Qa7t Qo6 Qjb QgS Qsw QkU Qg2 Qp0 Qms Qsr QAr QaQ Qtr QcB Qae.
Import Base.
Import QAr QaQ QaW Qae Qad QN QU QkU QQ QT Qms QJ Qjb QaA.
Import panProps.
Import Qaf QaM.
Import QaTN Qjb QgX Qa8L Qc0 Qaf3 Qap Qbe Qms Qa7 QgM.
Import ProtectedGlobal QgS Qa4.
Import QQ QaSd QvY.
Import QaSv Qae QcB Qar Qo6 Qtr QUd QGF QaSu Qan QaTD QaTK QaT8 QAr QcT QaW QsV Qsw QaTC QaT3 QaSc Qp0 QaTg QaT2 QaT1 QaSz Qmf QG Qe0 QaTB Qbb Qaf8 Qa7t Qaez QJ Qaf9 QafA QafB QafN.
Local Opaque evaluate Yi.
Import Qab QafO QFA QafP.
  Definition YdQE {F}(s:state 64 F)live kinds:=mapped s/\YZ s/\ Yb5 s YcZ YcY YG/\ exists sp frames hp,YkH s sp frames/\YM2 s hp live kinds/\Y7R s frames hp live kinds.
Definition YdQF {F}(x:state 64 F)hp live kinds node:=mapped x/\YZ x/\ Ya x(strlit "node")node/\YM2 x hp live kinds/\live node/\memory x node<>panSem.Word(n2w 0) /\ Yb5 x YcZ YcY YG.
Theorem YdQG {F}(w u:state 64 F)live kinds vnd vk:YdQE w live kinds ->eval(dec_clock w)YdP4=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->evaluate(YrN,pre_scan(dec_clock w)vnd vk)=(None,u) ->forall sp fr rest,YkH u sp(fr::rest) ->exists node,Ya u(strlit "nd")node/\YK8 u fr node.
Proof.
intros(M&Ar&Lay&sp0&frames0&hp&Pk&Pool&Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_&_&Top&_);cbn[YAV]in Top.
pose proof Pu as(_&_&Tu&Lu);cbn[YAV]in Tu;destruct Lu as(_&Nz&_).
assert(Keep:FLOOKUP(locals u)YbB=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))YbB)by exact(YeO YbB(YrN,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold Ya in Top,Tu;rewrite Tu in Keep;unfold pre_scan,YbB in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr&Room&n&i&Inn&Bi&Ncell&Cur&Data) &Wait).
pose proof Pool as(Hp&_&Graph&_);unfold Yn in Hp.
pose proof Pk as(G&Low&Top&Links);cbn[YAV]in Top.
assert(Top0:Ya(dec_clock w)YbB fr0)by exact Top.
pose proof(YwA _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=Ynl(kinds n))in Tg;subst tag.
assert(Ndw:Ya(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(Ynl(kinds n)))by(apply(YwA _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(Ynl(kinds n))))in Scan.
assert(K:Ya en YbB fr0/\Ya en(strlit "nd")n/\Ya en(strlit "k")(Ynl(kinds n)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,YbB,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Me:mapped en)by exact M.
assert(Pack:YkH en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' &fp&sp' & (H' &Fp&Sp') &Ord).
rewrite Hp in H';injection H' as<-;rewrite G in Sp';injection Sp' as<-.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(YdQ8 en u hp sp0 live kinds fr0 rest0 n i Me Pack Pool Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du&_).
destruct(YdQ7 en u hp sp0 live kinds fr0 rest0 Me Pack Pool Cap Scan)as(Su&Pu' &_).
destruct(Ycfl en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au&Lu&_&_).
pose proof Pu as(_&_&Tf&_);pose proof Su as(_&_&Tf0&_);cbn[YAV]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold Ya in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(YI _ _ _ _ Scan Me).
exists n;split.
- unfold Ya;rewrite(YeO(strlit "nd")(YrN,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- exact(YdQ6 u hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Inn Lu Du).
Qed.
Local Example dwalk_sponge:call_global_check(strlit "keccak_st")(preserves_key(strlit "keccak_st")8)YhW=true/\ call_global_check(strlit "keccak_pad")(preserves_key(strlit "keccak_pad")8)YhW=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdQH {F}(w u:state 64 F)live kinds:YdQE w live kinds ->child_run YSr w YSr u ->YdQE u live kinds.
Proof.
intros(M&Ar&Lay&sp&frames&hp&Pk&Pool&Frames)Edge.
destruct(YdOf w u Edge)as(_&_&Run).
assert(Md:mapped(dec_clock w))by exact M.
destruct frames as[|fr rest].
{ exfalso;destruct(YdOf w u Edge)as((g&Eg&Ng) &_&_);pose proof Pk as(_&_&Top&_);cbn[YAV]in Top.
unfold Yig,Yvt in Eg;cbn[eval]in Eg;unfold Ya,YbB in Top;rewrite Top in Eg.
vm_compute in Eg;injection Eg as<-;apply Ng;reflexivity. }
destruct(YdQD(dec_clock w)u hp sp fr rest live kinds Md Ar Pk Pool Frames Lay Run)as(frames' &ptr&next&Pk' &Pool' &Frames').
destruct dwalk_sponge as(Cs&Cp).
split;[exact(YI _ _ _ _ Run Md)|split;[exact(YbHK(dec_clock w)u None Md Ar Run Logic.I)|]].
split;[unfold Yb5 in*;rewrite(YbU _ _(YbM(strlit "keccak_st")8)YhW Cs(dec_clock w)u _(proj1 Md)Run), (YbU _ _(YbM(strlit "keccak_pad")8)YhW Cp(dec_clock w)u _(proj1 Md)Run);exact Lay|].
exists ptr,frames',next;exact(conj Pk'(conj Pool' Frames')).
Qed.
Theorem YdQI {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start YC5 s ->exists x,reached QG.entry_call start FB x/\reached FB x YSr s/\ (typed_fill_entry x ->exists h live kinds,loop_inv s h live kinds) /\ (forall hp live kinds node,YdQF x hp live kinds node ->YdQE s live kinds).
Proof.
intros C R.
destruct first_checks as(B1&B2&B3&B4&B5&B6&B7&_);destruct first_sites as(_&S2&S3&S4&S5&S6&S7&S8&_).
pose proof B6 as(Dc0&_);pose proof B7 as(DcF&_).
  destruct(YdOW _ _ start _ _ B1 C R ltac:(vm_compute;reflexivity))as(p2&x2&R2&E2&M2).
pose proof(pin _ _ _ _ _ C S2 R2 M2)as ->;pose proof E2 as E2c;rewrite top_eq in E2;inversion E2 as[? ? ? ? ? vt Et _| | | | | | | | |];subst.
  destruct(YdOW _ _ start _ _ B2 C R2 ltac:(vm_compute;reflexivity))as(p3&x3&R3&E3&M3).
pose proof(pin _ _ _ _ _ C S3 R3 M3)as ->;pose proof E3 as E3c;rewrite rb3_eq in E3;inversion E3 as[| |? ? ? ? Ebeg| | | | | | |];subst.
  destruct(YdOW _ _ start _ _ B3 C R3 ltac:(vm_compute;reflexivity))as(p4&x4&R4&E4&M4).
pose proof(pin _ _ _ _ _ C S4 R4 M4)as ->;pose proof E4 as E4c;rewrite rb2_eq in E4;inversion E4 as[| |? ? ? ? E16| | | | | | |];subst.
destruct(YdOW _ _ start _ _ B4 C R4 ltac:(vm_compute;reflexivity))as(p5&x5&R5&E5&M5).
pose proof(pin _ _ _ _ _ C S5 R5 M5)as ->;pose proof E5 as E5c;rewrite rb1_eq in E5;inversion E5 as[| |? ? ? ? E8| | | | | | |];subst.
destruct(YdOW _ _ start _ _ B5 C R5 ltac:(vm_compute;reflexivity))as(p6&x6&R6&E6&M6).
pose proof(pin _ _ _ _ _ C S6 R6 M6)as ->;pose proof E6 as E6c;rewrite rb_eq in E6;inversion E6 as[| |? ? ? ? E0| | | | | | |];subst.
  destruct(YdOW _ _ start _ _ B6 C R6 ltac:(vm_compute;reflexivity))as(p7&x7&R7&E7&M7).
pose proof(pin _ _ _ _ _ C S7 R7 M7)as ->;pose proof E7 as E7c;rewrite YdP7 in E7.
inversion E7 as[| | | | |? ? ? ? ? ? ? ? ? EnB| | | |? ? ? ? ? ? ? ? ? va za EnA EvA ShA RtA];subst.
{ exfalso;pose proof(Yb33 gR0(fun _=>false)Dc0 _ _ _ _ _ _(Qaf.YN _ _ C _ _ R7)EnB ltac:(vm_compute;reflexivity))as Bad;discriminate Bad. }
  destruct(YdOW _ _ start _ _ B7 C R7 ltac:(vm_compute;reflexivity))as(p8&x8&R8&E8' &M8).
pose proof(pin _ _ _ _ _ C S8 R8 M8)as ->;pose proof E8' as E8c;rewrite fb_eq in E8'.
inversion E8' as[| | | | |? ? ? ? ? ? ? ? ? EnB| | | |? ? ? ? ? ? ? ? ? vm zm EnM EvM ShM RtM];subst.
{ exfalso;pose proof(Yb33 gFr(fun _=>false)DcF _ _ _ _ _ _(Qaf.YN _ _ C _ _ R8)EnB ltac:(vm_compute;reflexivity))as Bad;discriminate Bad. }
assert(At0:reached FB x8 YSr(set_var(strlit "top")vt x2)).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
exists x8;split;[exact R8|split;[exact At0|split]].
{ intro Entry.
destruct Entry as(h&node&M&Arena&Node& (hp&live&kinds&Pool&Typed&In) &Lay).
pose proof(proj1 M)as Cx;pose proof Arena as(orig&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&Alh&_).
pose proof Pool as(out&dst&sec&HpP&_&_&_&Work&_&_&_&Blocks&Graph&_).
rewrite HpP in Hp;injection Hp as<-.
assert(Floor:w2n YG<=w2n h)by(unfold Yg2 in Work;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
assert(Floor':w2n YG<=w2n hp)by(pose proof Pool as(_&_&_&_&_&_&Rm&_);lia).
pose proof(indexed_node_begin _ h hp live kinds node M Pool Typed In Floor Fit Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=Ynl(kinds node))in Tag;subst tg.
  pose proof EnM as(vsm&Avm&Lm&_);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
  pose proof EnA as(vsa&Ava&La&_);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=Yi)by exact Cx end.
unfold lookup_code in La;rewrite Cst,YAx in La;destruct(_&&_)%bool in La;[injection La as<- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:YZ za)by(exact(YaBg st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_&_&Be&_).
apply(YzG(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0&low&Gp&Gf&Above&Room& -> &MemA&Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=Yp9(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:Y64 entry node hp).
{ apply(YbL0 x8 entry node hp Input Dom Be).
- intros key[<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:YZ entry)by exact Az;pose proof Ae as(hp' &fp' &sp' & (Ap&Af&As) &Ordered).
rewrite H0 in Ap;injection Ap as<-;rewrite Sq in As;injection As as<-.
assert(TagE:memory entry node=Word(Ynl(kinds node)))by(change(memory za node=Word(Ynl(kinds node)));rewrite MemA;exact Mem0).
  assert(Setup:evaluate(YbHF,entry)=(None,x2)).
{ rewrite YdP8;exact(Qmf.normal_sequence _ _ _ _ _ E0(Qmf.normal_sequence _ _ _ _ _ E8(Qmf.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_&Fit' &Low' &_).
destruct(YbHG entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack&Child&LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as<-.
destruct(YcfX entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next&Next&Grow&Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(YcfM entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(Ycek entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(change scratchStart with 2952790016 in*;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:YZ head)by exact(YbHL entry x2 None Me Ae Setup Logic.I).
  assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite YdP9.
eapply reached_child;[|apply seq_left_run].
change YC5 with YC5.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
destruct(frame_indexed_pool x8 head h hp next live kinds Pool Typed Alh(proj1 Grow)Next(fun k K=>YcfK x8 head _ k Cx At K) (YbH _ _ _ _ At)(QUd.reached_byte_order _ _ _ _ At)Old)as(PH&DH).
assert(Frames:Y7R head[q]next live kinds).
{ pose proof Stack as(_&Lo&_&_&_&_&End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold YMc in*;destruct(kinds node);exact Data]]]]. }
exists h,live,kinds;split;[exact(YI _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(Ycg4 x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH(conj DH Frames))).
}
intros hp live kinds node WR.
destruct WR as(M&Arena&Node&Pool&In&NonHash&Lay).
pose proof(proj1 M)as Cx;pose proof Arena as(orig&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&Alh&_).
pose proof Pool as(HpP&Blocks&Graph&Floor&_);unfold Yn in HpP.
rewrite HpP in Hp;injection Hp as<-.
assert(Floor':w2n YG<=w2n hp)by(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia).
pose proof(YdQ3 _ hp live kinds node M Pool Fit In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=Ynl(kinds node))in Tag;subst tg;clear NonHash.
  pose proof EnM as(vsm&Avm&Lm&_);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
  pose proof EnA as(vsa&Ava&La&_);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=Yi)by exact Cx end.
unfold lookup_code in La;rewrite Cst,YAx in La;destruct(_&&_)%bool in La;[injection La as<- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:YZ za)by(exact(YaBg st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_&_&Be&_).
apply(YzG(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0&low&Gp&Gf&Above&Room& -> &MemA&Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=Yp9(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:Y64 entry node hp).
{ apply(YbL0 x8 entry node hp Input Dom Be).
- intros key[<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:YZ entry)by exact Az;pose proof Ae as(hp' &fp' &sp' & (Ap&Af&As) &Ordered).
rewrite H0 in Ap;injection Ap as<-;rewrite Sq in As;injection As as<-.
assert(TagE:memory entry node=Word(Ynl(kinds node)))by(change(memory za node=Word(Ynl(kinds node)));rewrite MemA;exact Mem0).
  assert(Setup:evaluate(YbHF,entry)=(None,x2)).
{ rewrite YdP8;exact(Qmf.normal_sequence _ _ _ _ _ E0(Qmf.normal_sequence _ _ _ _ _ E8(Qmf.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_&Fit' &Low' &_).
destruct(YbHG entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack&Child&LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as<-.
destruct(YcfX entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next&Next&Grow&Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(YcfM entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(Ycek entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(change scratchStart with 2952790016 in*;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:YZ head)by exact(YbHL entry x2 None Me Ae Setup Logic.I).
  assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite YdP9.
eapply reached_child;[|apply seq_left_run].
change YC5 with YC5.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
pose proof(YdQ4 x8 head hp next live kinds Pool(proj1 Grow)Next Old)as PH.
assert(Frames:Y7R head[q]next live kinds).
{ pose proof Stack as(_&Lo&_&_&_&_&End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold YMc in*;destruct(kinds node);exact Data]]]]. }
split;[exact(YI _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(Ycg4 x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH Frames)).
Qed.
Theorem YdQJ {F}(start:state 64 F):code start=Yi ->forall w,reached QG.entry_call start YSr w ->exists x,reached QG.entry_call start FB x/\reached FB x YSr w/\ (typed_fill_entry x ->exists h live kinds,loop_inv w h live kinds) /\ (forall hp live kinds node,YdQF x hp live kinds node ->YdQE w live kinds).
Proof.
intros C w R;remember YSr as l eqn:L in R.
induction R as[|p s q u Prev IH Edge];[unfold YSr in L;discriminate L|subst q].
destruct(classical_dec(p=YSr))as[->|Other].
- destruct(IH eq_refl)as(x&Rx&Lx&Ty&Wi);exists x;split;[exact Rx|split;[exact(reached_child _ _ _ _ _ _ Lx Edge)|split]].
+intro T;destruct(Ty T)as(h&live&kinds&I);exists h,live,kinds;exact(loop_inv_step s u h live kinds I Edge).
+intros hp live kinds node WR;exact(YdQH s u live kinds(Wi hp live kinds node WR)Edge).
- destruct(YdPB start s u p C Other Prev Edge)as(-> & ->);exact(YdQI start s C Prev).
Qed.
  Definition YdQK {F}(x:state 64 F):=exists node hp live kinds,Ya x(strlit "node")node/\ memory x node<>panSem.Word(n2w 0) /\YM2 x hp live kinds/\live node.
Theorem YdQL {F}(start:state 64 F):code start=Yi ->YdPE start -> (forall x,reached QG.entry_call start FB x ->typed_root_entry x \/YdPC x \/YdQK x) ->YdP2 QG.entry_call start.
Proof.
intros C Setup Cl u sp fr rest R Pk t Run.
destruct(YdPD start u C R)as(w&vnd&vk&Rw&En&Ek&Sc&Path).
destruct(YdQJ start C w Rw)as(x&Rx&Lx&Ty&Wi).
destruct(Setup x Rx)as(M&Ar&Lay).
destruct(Cl x Rx)as[(h&node&Nd&T)|[Wt|(node&hp&live&kinds&Nd&Tag&P&In)]].
- destruct(Ty(ex_intro _ h(ex_intro _ node(conj M(conj Ar(conj Nd(conj T Lay)))))))as(h' &live&kinds&I).
destruct(chain_finish_data w u h' live kinds vnd vk I En Ek Sc sp fr rest Pk)as(node' &Nd' &D).
exists node';split;[exact Nd'|exact D].
- destruct(Wt u sp fr rest(Path FB x Lx)Pk t Run)as(node&Nd&D);exists node;split;[exact Nd|exact D].
- pose proof(Wi hp live kinds node(conj M(conj Ar(conj Nd(conj P(conj In(conj Tag Lay)))))))as I.
destruct(YdQG w u live kinds vnd vk I En Ek Sc sp fr rest Pk)as(node' &Nd' &D).
exists node';split;[exact Nd'|exact D].
Qed.
  Lemma YdQM {F}(a b:state 64 F)hp live kinds:Yj a=Yj b ->YM2 a hp live kinds ->YM2 b hp live kinds.
Proof.
intros E P;assert(Mem:memory a=memory b)by exact(f_equal memory E);assert(Gl:globals a=globals b)by exact(f_equal globals E).
unfold YM2,Yn,witness_edges,Ylm in*;rewrite<-Mem,<-Gl;exact P.
Qed.
End QafQ.
Module QafR.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QG QJ QQ QT QN Qcy Qb6 Qcc QiZ Qpq Qbq Qaf0 Qaf7 Qaf8 Qh8 Qns Qbx Qa6P Qm3.
Open Scope N_scope.
Theorem YdQN {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yhl start ->YdOx start.
Proof.
intros M B P u At.
destruct(Yfa _ M B(Yfb _(proj1 M)P))as[Prior Saved].
exact(Yme start u(Yh guestFn__node_rlp_fill)0 M B Prior Saved eq_refl At(N.le_0_l _)).
Qed.
Local Opaque Yb0u Yi panSem.evaluate YaI.
Local Lemma YdQO:YdOY<=YcAw.
Proof. vm_compute;discriminate. Qed.
Theorem YdQP {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yhl start ->YdP2 QG.entry_call start ->YbZ QG.entry_call start(Yh guestFn_mpt_root)YcAy.
Proof.
intros M B P Measured;set(root:=QG.entry_call).
pose proof(YdP1 start M(YdQN start M B P) (YdP3 root start M Measured))as Walk.
pose proof(YdOa root start Walk)as Fill.
assert(Unit:YbZ root start(Yh guestFn__node_rlp_fill)YcAw).
{ intros s r t k At Map Run Fin Work.
exact(N.le_trans _ _ _(Fill s r t k At Map Run Fin Work)YdQO). }
pose proof(YXE root start Yb0u _ _ _ _ YcAw(Yb12 root start)Yb26 Unit)as Seed.
pose proof(Yp4 YQm(fun m=>Yhi root start(YaI m)) (Yary root start)Yb11 _ Seed)as Env.
exact(Env _ _ _ _ _ Yb28 YcAz).
Qed.
End QafR.
Module QafS.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ Qaq SiteTracker QT QN QU Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QFA.
Definition YdQQ {F}(start:state 64 F):=forall node h en site caller args,reached QG.entry_call start(Yh guestFn_compute_state_root)en ->lreach(Yh guestFn_compute_state_root)en site caller ->YJ site(strlit "mpt_root")args -> ((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/ (args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) ->memory caller h=panSem.Word node ->node<>n2w 0 ->memory caller node<>panSem.Word(n2w 0) ->memory caller(node+n2w 8)%w=panSem.Word(n2w 0) ->memory caller(node+n2w 24)%w=panSem.Word(n2w 0) ->exists hp live kinds,YM2 caller hp live kinds/\live node.
Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import QT Qgr QJ QN QG QmN.
Open Scope N_scope.
End QafS.
Module QafT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import Qd0 QoR.
Import Parameters.
Import QoR QaQ Qd4.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QbX QY Qd4 Quz QaL3 QaKz.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qd0.
Import QaM QfN QAr QcQ QaTk QaKz QQ.
Definition separated_index_rows {F}(start:state 64 F):=forall row t h arr n i,reached QG.entry_call start YhA row ->Ya row(strlit "m")h ->typed_root_handle row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->YoT row arr h n -> (exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(YhA,row)=(None,t) ->typed_root_handle t h/\YoT t arr h n.
Theorem separated_index_loop {F}(start head t:state 64 F)mark arr n:mapped start ->base_addr start=n2w sourceBase ->separated_index_rows start ->reached QG.entry_call start YtR head ->Ya head(strlit "m")mark ->typed_root_handle head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->YoT head arr mark n -> (0<n ->forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->evaluate(YtR,head)=(None,t) ->typed_root_handle t mark.
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Loop.
assert(All:forall fuel s,clock s=fuel ->reached YtR head YtR s ->Ya s(strlit "m")mark ->typed_root_handle s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->YoT s arr mark n ->evaluate(YtR,s)=(None,t) ->typed_root_handle t mark).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))YhA,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Typed].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(YhA,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfU YhA eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(YcIS start(dec_clock s)YhA M Base eq_refl Row)as(key&K&Kr&_).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Room Values(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(Tu&Vu).
assert(TreeU:Ya u(strlit "m")mark)by(unfold Ya;rewrite(Ybg(strlit "m")YhA eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybg(strlit "slice_arr")YhA eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybg(strlit "n")YhA eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Hm Initial Arr Count V Loop).
Qed.
End QafT.
Module QTl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QafH Qis QaTl QaTk QWU QaL1 Qex Qwp Qgh Qak QG QJ Qe0 Qaf QY Qaq SiteTracker QU QT QN Qah Qaw QQ QaN QaL3 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):lchild(DecCall k sh name xs tail)s tail t ->exists b ls rt val z,QJ.entry_call s name xs b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.
Import QafT QaTv Qd4 Qgh.
Definition Y2w {F}(start:state 64 F)(arr:word 64):=forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr.
Definition YdQR {F}(start entry:state 64 F):=exists mark arr n,Y7Q entry mark arr n/\(0<n ->Y2w start arr) /\w2n mark<=w2n Yy.
Theorem execution_root_caller_handle input ctxt s0 k entry site caller args mark arr n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YJ site(strlit "mpt_root")args ->separated_index_rows start ->Y7Q entry mark arr n ->(0<n ->Y2w start arr) ->w2n mark<=w2n Yy ->Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Proof.
intros D start At Lex Here Rows Call Order Fit.
pose proof Call as(Hp&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YdPc entry caller site args Lex Here)as(en&init&Mark&New&Head&Loop&Tail).
assert(Init:reached QG.entry_call start YcIW init).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(Ys6 _ _ _ _ Mark)) (Ys6 _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc&ls&rt&val&z& (vs&A&Look&Tick) &Run& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YPK Look)as ->.
destruct(YmR(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b&ps&sh&v&fin&Enter&Build& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>destruct(Yo1 st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcGH inside fin mark _ _ v C Hp Fit R S Build)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in*end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
destruct(YcIY start u M(Yaa _ _ _ D)Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Handle:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:typed_root_handle head mark).
{ apply(join_indexed_root_fields head mark(YcKc u mark Owned));exact(empty_index_root_fields head mark Owned). }
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals entry)key).
{ intros key[<-|[<-|[]]];unfold head,u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory entry a).
{ intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia. }
destruct(YcgX entry head mark arr n Call Keys Old)as(Ar&Count&V).
pose proof Call as(_&_&_&Bound&Space&_).
assert(Inv:=separated_index_loop start head caller mark arr n M(Yaa _ _ _ D)Rows(reached_trans _ _ _ _ _ _ At Head)Handle Typed Ar Count Bound Space V Order Loop).
split;[unfold Ya;rewrite(Ybg(strlit "m")YtR eq_refl _ _ _ Loop Logic.I);exact Handle|exact Inv].
Qed.
End QTl.
Module QS9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QafC QafF QcT Qaf Qaq QG SiteTracker QJ Qav QN QT QeS.
Open Scope N_scope.
Local Definition builder_shape(p:prog 64):bool:=match p with DecCall _ One f[] (DecCall _ One g _ _)=>bool_decide(f=strlit "heap_mark") &&bool_decide(g=strlit "mpt_new")|_=>false end.
Local Definition builder_named(f:funname):bool:=bool_decide(f=strlit "build_mpt_indexed").
Local Example origin_checks:forallb(Yrq builder_shape builder_named)(functions guestAst)=true/\ forallb(YaD(Yiw builder_shape(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yiw builder_shape(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qe0 QafJ Qis QfN Qae QcN Qii Qad QU.
Local Definition arg k:=Var Local(strlit k):exp 64.
Local Definition wd:=Var Global(strlit "wd_rlp_slices"):exp 64.
Local Definition payload_word k:=panLang.Load One(increment(strlit "pl")(n2w k)).
Definition YdQS:list(list(exp 64)):= [[payload_word 32;payload_word 40;arg "txr"];[wd;arg "nwd";arg "wr"]].
Definition Y5k:list(list(exp 64)):= [[arg "txs";arg "ntx";arg "txroot"];[arg "rcs";arg "ntx";arg "rroot"];[wd;payload_word 56;arg "wroot"]].
Local Example lists_checked:guest_callers(strlit "build_mpt_indexed")=[strlit "payload_header";strlit "execute_block"] /\ allcalls(strlit "build_mpt_indexed")(Yh guestFn_payload_header)=YdQS/\ allcalls(strlit "build_mpt_indexed")(Yh guestFn_execute_block)=Y5k.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example declarations:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yh guestFn_payload_header,One)) /\ FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yh guestFn_execute_block,One)).
Proof. vm_compute;auto. Qed.
Example builder_decl:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Local Opaque guestAst.
Theorem YdQT {F}(start entry:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->exists body en site caller args ls,reached QG.entry_call start body en/\lreach body en site caller/\YJ site(strlit "build_mpt_indexed")args/\ QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One/\entry=set_locals ls(dec_clock caller) /\ ((body=Yh guestFn_payload_header/\In args YdQS) \/ (body=Yh guestFn_execute_block/\In args Y5k)).
Proof.
intros C At;destruct origin_checks as(D&P&X).
destruct(Ygm builder_shape(fun _=>false)builder_named D P _ start entry _ C X eq_refl At eq_refl)as(q&u&Path&_& [Bad|(f&args&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof Enter as(vs&_&L&_);unfold lookup_code in L;rewrite(YN _ _ C _ _ Path),builder_decl in L.
destruct(_&&_)%bool in L;[injection L as _<-|discriminate].
destruct(YOu _ _ _ _ Path)as[Local|(p&s&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(Ygi _ _ _ _ _ _ Local Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YN _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(Ygi _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YdPG(functions guestAst)name params pc r(strlit "build_mpt_indexed")args DF A)as M.
change(In name(guest_callers(strlit "build_mpt_indexed")))in M;rewrite(proj1 lists_checked)in M.
exists pc,(set_locals bindings(dec_clock s)),q,u,args,ls;refine(conj Visited(conj Local(conj Here(conj Enter(conj eq_refl _))))).
destruct declarations as(B&S);destruct lists_checked as(_&BA&SA).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=Yh guestFn_payload_header)by congruence;subst pc.
left;split;[reflexivity|rewrite<-BA;exact A].
- rewrite S in Decl;assert(T:pc=Yh guestFn_execute_block)by congruence;subst pc.
right;split;[reflexivity|rewrite<-SA;exact A].
Qed.
Definition YdQU {F}(start caller:state 64 F)args:=exists hdr mark arr n out,extra.OPT_MMAP(eval caller)args=Some[ValWord arr;ValWord(n2w n);out] /\ Yn caller mark/\ n<=2^32/\w2n arr+16*n<=w2n mark/\YoT caller arr mark n/\ (0<n ->YyM start hdr arr) /\w2n hdr<=w2n mark/\w2n mark<=w2n Yy/\YcO caller hdr.
Theorem YdQV {F}(start caller:state 64 F)args ls:code caller=Yi ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->YdQU start caller args ->YdPd start(set_locals ls(dec_clock caller)).
Proof.
intros C Enter(hdr&mark&arr&n&out&Args&Hp&Bound&Room&Values&Order&Low&Cap&Tab).
destruct(Yo1 caller _ _ _ _ _ _ _ _ _ C builder_decl Enter Args)as(_& ->).
exists hdr,mark,arr,n;split;[|exact(conj Order(conj Low(conj Cap Tab)))].
unfold Y7Q;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
Qed.
End QS9.
Module QafU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU SiteTracker QJ Qaq QY Qe0 QeS QaO1 QQ Qep.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YdQW {F} p tail(s caller:state 64 F)site name args:lreach(Seq p tail)s site caller ->YJ site name args ->allcalls name p=[] ->exists u,evaluate(p,s)=(None,u) /\ lreach tail u site caller.
Proof.
intros Path Call Empty;destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Inside|Right]];[contradiction| |exact Right].
pose proof(Ygi _ _ _ _ _ _ Inside Call)as Bad;now rewrite Empty in Bad.
Qed.
Definition YdQX(p:prog 64):=forall F(s caller:state 64 F)q args hdr,mapped s ->Ya s(strlit "h")hdr ->8<=w2n hdr ->w2n hdr+248<=dimword 64 ->lreach p s q caller ->YJ q(strlit "build_mpt_indexed")args ->exists u,reached p s YcUm u/\lreach YcUm u q caller/\mapped u/\ locals u=locals s/\globals u=globals s/\(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
Local Lemma YdQY:YdQX YcUm.
Proof. intros F s caller q args hdr M H Low Fit Path Call;exists s;split;[apply reached_root|auto 8]. Qed.
Local Lemma YdQZ x p:allcalls(strlit "build_mpt_indexed")x=[] ->YcUn x ->YdQX p ->YdQX(Seq x p).
Proof.
intros Empty Frame Tail F s caller q args hdr M H Low Fit Path Call.
destruct(YdQW _ _ _ _ _ _ _ Path Call Empty)as(u&Run&Sub).
destruct(Frame F s u hdr(n2w 0)M H Fit Low Run)as(L&G&_).
assert(Hu:Ya u(strlit "h")hdr)by(unfold Ya;rewrite L;exact H).
destruct(Tail F u caller q args hdr(YI _ _ _ _ Run M)Hu Low Fit Sub Call)as(v&Re&Lex&Mv&Lv&Gv&Words).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,Run]|exact Re]|].
split;[exact Lex|split;[exact Mv|split;[congruence|split;[congruence|]]]].
intros a Below;rewrite Words by exact Below;exact(proj2(proj2(Frame F s u hdr a M H Fit Below Run))).
Qed.
Theorem YdQa:YdQX YcUl.
Proof.
unfold YcUl;cbn[YgG Yh guestFn_payload_header body].
repeat first[exact YdQY|apply YdQZ;[reflexivity|first[exact YcUo|eapply YcUp;[reflexivity|vm_compute;reflexivity]]|]].
Qed.
End QafU.
Module QafV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaq QJ SiteTracker Qe0 Qad Qae Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YdQb {F}(s caller:state 64 F)key tail n hp q args:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->let p:=DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail in lreach p s q caller ->YJ q(strlit "build_mpt_indexed")args ->exists b,reached p s tail b/\lreach tail b q caller/\mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\ globals b=globals s|+(strlit "heap_ptr",ValWord(Yac hp(n2w n))) /\ w2n hp+n<=w2n(Yac hp(n2w n)) /\w2n(Yac hp(n2w n))<=w2n Yy.
Proof.
intros M H Cap Small p Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(r&b&Step&Sub)].
{ unfold p in Here;destruct Here as[Bad _];discriminate. }
assert(At:reached p s r b)by(eapply reached_child;[apply reached_root|apply Ys6,Step]).
unfold p in Step;inversion Step;subst.
match goal with E:entry_call s _ _ ?pc ?ls ?rt|- _=>destruct(Yo1 s _ _ pc ls rt _ _ _[ValWord(n2w n)] (proj1 M)Yey E eq_refl)as(-> & ->)end.
match goal with R:evaluate(_,?en)=(Some(panSem.Return ?val),?z) |- _=>destruct(Yd8 en z(n2w n)val(proj1 M)eq_refl R)as(ptr&Ptr&Room&Limit& -> &Mem&G);pose proof(YI _ _ _ _ R M)as Map end.
change(Yn s ptr)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Cap);rewrite w2n_n2w,N.mod_small in Room by exact Small.
eexists;exact(conj At(conj Sub(conj Map(conj eq_refl(conj Mem(conj G(conj Room Limit))))))).
Qed.
End QafV.
Module QafW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qaq QJ SiteTracker Qe0 QY Qad Qae QafU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QafV QaO6 QaO1 Qep QsI Qdd QTP QZ.
Theorem YdQc {F}(s caller:state 64 F)si pl hp site args:mapped s ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->Yn s hp ->8<=w2n hp ->w2n hp<=w2n Yy ->lreach YgG s site caller ->YJ site(strlit "build_mpt_indexed")args ->exists u,reached YgG s YcUm u/\lreach YcUm u site caller/\mapped u/\Ya u(strlit "h")hp/\Ya u(strlit "pl")pl/\ globals u=globals s|+(strlit "heap_ptr",ValWord(Yac hp(n2w 248))) /\ (forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\w2n hp+248<=w2n(Yac hp(n2w 248)) /\w2n(Yac hp(n2w 248))<=w2n Yy.
Proof.
intros M Si Obj Ptr Low Cap Path Here.
change(lreach(Dec(strlit "pl")One(YjY(strlit "si")0)YcUy)s site caller)in Path.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> &_)|(v&Read&Sub)];[contradiction|].
destruct(YgT _ _ _ Read)as(w& ->);destruct(YMg _ _ _ _ Read)as(x&X&W).
unfold Ya in X,Si;rewrite Si in X;injection X as<-;unfold Yl in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<-.
destruct(lreach_dec _ _ _ _ _ _ _ Sub)as[(-> &_)|(raw&ReadRaw&Tail)];[contradiction|].
destruct(YdQb(set_var(strlit "raw")raw(set_var(strlit "pl")(ValWord pl)s))caller(strlit "h")YcUl 248 hp site args M Ptr Cap eq_refl Tail Here)as(b&First&R&Mb&L&Mem&G&Room&Fit).
assert(H:Ya b(strlit "h")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(P:Ya b(strlit "pl")pl)by(unfold Ya;rewrite L;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YdQa F b caller site args hp Mb H Low ltac:(pose proof(w2n_lt(Yac hp(n2w 248)));lia)R Here)as(u&Stores&Lex&Mu&Lu&Gu&Words).
assert(V:exists w,raw=ValWord w)by(exact(YgT _ _ _ ReadRaw)).
destruct V as(w& ->).
exists u;split.
{ eapply reached_trans;[|exact Stores];eapply reached_trans;[|exact First].
eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact Read|reflexivity]]|eapply dec_run;[exact ReadRaw|reflexivity]]. }
split;[exact Lex|split;[exact Mu|]];unfold Ya in*;rewrite Lu,Gu,G.
split;[exact H|split;[exact P|split;[reflexivity|split;[|auto]]]].
intros a Below;rewrite Words,Mem by exact Below;reflexivity.
Qed.
End QafW.
Module QafX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QhR QafU Qe0 QJ Qaq SiteTracker QT QN QsI Qep QU QaHT QaO QaM QaEj QY QQ Qbg Qs5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YdQd(p:prog 64):=forall F(s caller:state 64 F)h pl q args,mapped s ->Ya s(strlit "h")h ->Ya s(strlit "pl")pl ->w2n h+248<=dimword 64 ->lreach p s q caller ->YJ q(strlit "build_mpt_indexed")args ->exists u,reached p s YRR u/\lreach YRR u q caller/\mapped u/\Ya u(strlit "h")h/\Ya u(strlit "pl")pl/\ forall a,w2n a<w2n h ->memory u a=memory s a.
Local Lemma YdQe:YdQd YRR.
Proof. intros F s caller h pl q args M H P Fit R C;exists s;split;[apply reached_root|auto 8]. Qed.
Local Lemma copy_store addr val off tail:YAp(strlit "h")addr=Some off ->off<248 ->YdQd tail ->YdQd(Seq(Store addr val)tail).
Proof.
intros O B Tail F s caller h pl q args M H P Fit R C.
destruct(YdQW _ _ _ _ _ _ _ R C eq_refl)as(u&S&Rest).
pose proof(proj1(Ybr _ _ _ _ S))as L.
assert(Hu:Ya u(strlit "h")h)by(unfold Ya;rewrite L;exact H).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
destruct(Tail F u caller h pl q args(YI _ _ _ _ S M)Hu Pu Fit Rest C)as(v&At&Lex&Mv&Hv&Pv&Keep).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,S]|exact At]|];repeat first[assumption|split];intros a Lo;rewrite Keep by exact Lo.
exact(proj1(record_store _ 248 addr val off O B F s u None h a M H Fit Lo S)).
Qed.
Local Lemma YdQf k sh xs tail:k<>strlit "h" ->k<>strlit "pl" ->YdQd tail ->YdQd(DecCall k sh(strlit "alloc")xs tail).
Proof.
intros D E Tail F s caller h pl q args M H P Fit R C.
destruct(lreach_first _ _ _ _ R)as[(-> &_)|(t&b&Step&Rest)];[destruct C as[Bad _];discriminate|].
assert(Atb:reached(DecCall k sh(strlit "alloc")xs tail)s t b)by(eapply reached_child;[apply reached_root|apply Ys6,Step]).
inversion Step;subst.
match goal with Enter:entry_call _ _ _ _ _ _,Run:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>destruct Enter as(vs&A&Look&_);rename Run into Call end.
rewrite(proj1 M)in Look.
pose proof(Ybnw _ _ _ _(dec_clock s)_ _ Look(proj1 M)Call)as Same.
lazymatch type of Rest with lreach _ ?u _ _=>set(b:=u)in*end.
assert(Hb:Ya b(strlit "h")h)by(apply Yat;assumption).
assert(Pb:Ya b(strlit "pl")pl)by(apply Yat;assumption).
destruct(Tail F b caller h pl q args(YI _ _ _ _ Call M)Hb Pb Fit Rest C)as(v&At&Lex&Mv&Hv&Pv&Keep).
exists v;split;[exact(reached_trans _ _ _ _ _ _ Atb At)|];repeat first[assumption|split];intros a Lo;rewrite Keep by exact Lo;unfold b;cbn[set_var set_locals memory];now rewrite Same.
Qed.
Theorem YdQg:YdQd YcUj.
Proof.
unfold YcUj,byte_tail,marked_tail;cbn[prefix_target Yb9T YgG Yh guestFn_payload_header body].
repeat first[exact YdQe|eapply copy_store;[reflexivity|vm_compute;reflexivity|]|apply YdQf;[discriminate|discriminate|]].
Qed.
End QafX.
Module QafY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QafX QaO2 QafU QhR Qep Qda QVE Qbe QaY QcB QQ QT QN QU QJ Qaq SiteTracker QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YdQh {F}(s caller:state 64 F)q args hdr pl tmp oh st pad frontier:mapped s ->Ya s(strlit "h")hdr ->Ya s(strlit "pl")pl ->Ya s(strlit "tmp")tmp ->Ya s(strlit "oh")oh ->Yb5 s st pad frontier ->w2n hdr+248<=dimword 64 ->w2n hdr<=w2n tmp ->w2n hdr<=w2n oh ->w2n oh+32<=dimword 64 ->lreach(Seq Yb9U byte_tail)s q caller ->YJ q(strlit "build_mpt_indexed")args ->exists pre,reached(Seq Yb9U byte_tail)s YRR pre/\lreach YRR pre q caller/\mapped pre/\ Ya pre(strlit "h")hdr/\Ya pre(strlit "pl")pl/\ forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M H P Tmp Out(St&Pad&As&Ap&Bst&Bp)Fit Bt Bo Of Path C.
destruct(YdQW _ _ _ _ _ _ _ Path C eq_refl)as(b&Byte&More).
destruct(YG3(loc "tmp") (panLang.Const(n2w 192))s b tmp(w2n tmp)1 Tmp ltac:(lia)Byte)as(LocB&GlB&ByteMem).
rewrite ommers_hash_site in More;destruct(YdQW _ _ _ _ _ _ _ More C eq_refl)as(c&Hash&Rest).
pose proof(YI _ _ _ _ Byte M)as Mb;pose proof(YI _ _ _ _ Hash Mb)as Mc.
assert(O:eval b(loc "oh")=Some(ValWord oh))by(change(FLOOKUP(locals b)(strlit "oh")=Some(ValWord oh));rewrite LocB;exact Out).
pose proof(Yil _ _ _ _ Hash)as LocC.
assert(Hc:Ya c(strlit "h")hdr)by(unfold Ya;rewrite LocC,LocB;exact H).
assert(Pc:Ya c(strlit "pl")pl)by(unfold Ya;rewrite LocC,LocB;exact P).
destruct(YdQg F c caller hdr pl q args Mc Hc Pc Fit Rest C)as(pre&At&Lex&Mp&Hp&Pp&Mem).
exists pre;split.
- eapply reached_trans;[|exact At];eapply reached_child;[|apply seq_right_run,Hash].
rewrite<-ommers_hash_site;eapply reached_child;[apply reached_root|apply seq_right_run,Byte].
- split;[exact Lex|split;[exact Mp|split;[exact Hp|split;[exact Pp|]]]].
intros a Low Below;rewrite Mem by lia.
rewrite(Ybnh b c(loc "tmp")(panLang.Const(n2w 1))(loc "oh")st pad oh(n2w 1)a(proj1 Mb)ltac:(rewrite GlB;exact St)ltac:(rewrite GlB;exact Pad)O eq_refl As Ap ltac:(lia)ltac:(lia)ltac:(lia)Of Hash).
apply ByteMem;left;lia.
Qed.
End QafY.
Module QafZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QafW QafY QafV QhR QaO6 Qep QcB Qan QQ QT QN QU QJ Qaq SiteTracker QY Qae Qad QhZ QcN QaS Qag Qdf Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YdQi {F}(s caller:state 64 F)q args hdr si pl st pad:mapped s ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->Yn s hdr ->8<=w2n hdr ->w2n hdr<=w2n Yy ->YcO s hdr ->Yb5 s st pad YG ->lreach YgG s q caller ->YJ q(strlit "build_mpt_indexed")args ->exists pre,reached YgG s YRR pre/\lreach YRR pre q caller/\mapped pre/\ Ya pre(strlit "h")hdr/\Ya pre(strlit "pl")pl/\YaJ(w2n hdr)(globals pre) /\YcO pre hdr/\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M Si Obj Ptr Low Cap Table Layout Path C.
destruct(YdQc s caller si pl hdr q args M Si Obj Ptr Low Cap Path C)as(u&ToU&Rest&Mu&H&P&G&Old&Room&Fit).
set(oh:=Yac hdr(n2w 248))in*.
assert(Hu:Yn u oh)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YdQb u caller(strlit "oh")YcUz 32 oh q args Mu Hu Fit eq_refl Rest C)as(d&ToD&Rd&Md&Ld&Memd&Gd&Second&Cap2).
set(tmp:=Yac oh(n2w 32))in*.
assert(Hd:Yn d tmp)by(unfold Yn;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(YdQb d caller(strlit "tmp") (Seq Yb9U byte_tail)8 tmp q args Md Hd Cap2 eq_refl Rd C)as(e&ToE&Re&Me&Le&Meme&Ge&Third&Cap3).
assert(He:Ya e(strlit "h")hdr)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;exact H).
assert(Pe:Ya e(strlit "pl")pl)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;exact P).
assert(Oe:Ya e(strlit "oh")oh)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:Ya e(strlit "tmp")tmp)by(unfold Ya;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:Yb5 e st pad YG)by(unfold Yb5;rewrite Ge,Gd,G,!FLOOKUP_UPDATE;exact Layout).
destruct(YdQh e caller q args hdr pl tmp oh st pad YG Me He Pe Te Oe Ke ltac:(pose proof(w2n_lt oh);lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt tmp);lia)Re C)as(pre&ToPre&Lex&Mp&Hp&Pp&Same).
assert(At:reached YgG s YRR pre)by(eapply reached_trans;[exact ToU|];eapply reached_trans;[exact ToD|];eapply reached_trans;[exact ToE|exact ToPre]).
assert(W:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a)by(intros a Bot Top;rewrite Same,Meme,Memd,Old by assumption;reflexivity).
exists pre;refine(conj At(conj Lex(conj Mp(conj Hp(conj Pp(conj _(conj _ W))))))).
- eapply YcV2;[exact(proj1 M)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact At].
- apply(YqT s pre hdr hdr Table(N.le_refl _));[| |exact W].
+assert(Key:keeps_key(strlit "bs")YdE YgG=true)by(vm_compute;reflexivity).
exact(proj2(Yaf _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)Key At)).
+rewrite(proj2 M),(proj2 Mp);reflexivity.
Qed.
End QafZ.
Module Qafa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QafV QhR QaO1 Qep QQ QT QN QU QJ Qaq SiteTracker QY Qad QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qre QaO7 QaM QaO Qs5 Qda Qbg QafU Qe0.
Definition YdQj p:=forall F(s t:state 64 F)site args hdr,mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->YaJ(w2n hdr)(globals s) ->lreach p s site t ->YJ site(strlit "build_mpt_indexed")args ->exists u,reached p s YcV7 u/\lreach YcV7 u site t/\ Ya u(strlit "h")hdr/\YaJ(w2n hdr)(globals u) /\ forall a,w2n a+8<=w2n hdr ->memory u a=memory s a.
Lemma YdQk:YdQj YcV7.
Proof. intros F s t site args hdr M H Fit Floor E C;exists s;split;[apply reached_root|auto 8]. Qed.
Lemma YdQl a v q off:YAp(strlit "h")a=Some off ->off<248 ->YdQj q ->YdQj(Seq(panLang.Store a v)q).
Proof.
intros A Small More F s t site args hdr M H Fit Floor E C.
destruct(YdQW _ _ _ _ _ _ _ E C eq_refl)as(z&W&Run).
destruct(Ybr _ _ _ _ W)as(L&G).
destruct(More F z t site args hdr(YI _ _ _ _ W M)ltac:(unfold Ya;rewrite L;exact H)Fit ltac:(rewrite G;exact Floor)Run C)as(u&At&End&Hu&Credit&Keep).
exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,W]|exact At]|split;[exact End|split;[exact Hu|split;[exact Credit|]]]].
intros cell Low;rewrite(Keep cell Low);exact(proj2(proj2(YcUp a v off A Small F s z hdr cell M H Fit Low W))).
Qed.
Lemma YdQm k sh e q:k<>strlit "h" ->YdQj q ->YdQj(Dec k sh e q).
Proof.
intros Ne More F s t site args hdr M H Fit Floor E C.
destruct(lreach_first _ _ _ _ E)as[(-> &_)|(r&u&Edge&Run)];[contradiction|].
assert(At:reached(Dec k sh e q)s r u)by(eapply reached_child;[apply reached_root|apply Ys6,Edge]).
inversion Edge;subst.
destruct(More F(set_var k val s)t site args hdr M(Yat s k val _ hdr Ne H)Fit Floor Run C)as(z&Site&End&Hz&Credit&Keep).
exists z;split;[eapply reached_trans;[exact At|exact Site]|auto 8].
Qed.
Lemma YdQn k n q:k<>strlit "h" ->n<dimword 64 ->YdQj q ->YdQj(DecCall k One(strlit "alloc")[panLang.Const(n2w n)]q).
Proof.
intros Ne Small More F s t site args hdr M H Fit(hp&Hp&Low&Hi)E C.
destruct(YdQb s t k q n hp site args M Hp Hi Small E C)as(b&At&Run&Mb&L&Mem&G&Space&Lim).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(Credit:YaJ(w2n hdr)(globals b))by(exists(Yac hp(n2w n));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F b t site args hdr Mb Hb Fit Credit Run C)as(z&Site&End&Hz&Cz&Keep).
exists z;split;[eapply reached_trans;[exact At|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;rewrite(Keep cell Below),Mem;reflexivity.
Qed.
Lemma YdQo name n q:strlit name<>strlit "h" ->n+32<dimword 64 ->YdQj q ->YdQj(DecCall(strlit name)One(strlit "alloc")[panLang.Const(n2w n)](Seq(YHF(loc name)(panLang.Const(n2w n)))q)).
Proof.
intros Ne Small More F s t site args hdr M H Fit(hp&Hp&Low&Hi)E C.
destruct(YdQb s t(strlit name)_ n hp site args M Hp Hi ltac:(lia)E C)as(b&At&Run&Mb&L&Mem&G&Space&Lim).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(K:Ya b(strlit name)hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(YdQW _ _ _ _ _ _ _ Run C eq_refl)as(z&Clear&Tail).
destruct(YRw b z(loc name)(panLang.Const(n2w n))hp n(proj1 Mb)K eq_refl Small ltac:(pose proof(w2n_lt(Yac hp(n2w n)));lia)Clear)as(Lz&Gz&Same).
assert(Credit:YaJ(w2n hdr)(globals z))by(exists(Yac hp(n2w n));split;[rewrite Gz,G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F z t site args hdr(YI _ _ _ _ Clear Mb)ltac:(unfold Ya;rewrite Lz;exact Hb)Fit Credit Tail C)as(u&Site&End&Hz&Cz&Keep).
exists u;split;[eapply reached_trans;[eapply reached_child;[exact At|apply seq_right_run,Clear]|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;assert(Enough:w2n cell+8<=w2n hp)by lia;rewrite(Keep cell Below),(Same cell(or_introl Enough)),Mem;reflexivity.
Qed.
Theorem YdQp:YdQj YRR.
Proof.
unfold YRR,Qep.copy_tail;cbn[marked_tail prefix_target YgG Yh guestFn_payload_header body].
repeat first[exact YdQk|eapply YdQl;[reflexivity|vm_compute;reflexivity|]|apply YdQm;[discriminate|]|apply YdQo;[discriminate|vm_compute;reflexivity|]|apply YdQn;[discriminate|vm_compute;reflexivity|]].
Qed.
End Qafa.
Module Qafb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qep QcB Qan QQ QT QN QU QJ Qaq SiteTracker QY Qae Qad QcN QaS Qag Qdf Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QafZ Qi3 Qafa QaOC Qak QafU Qe0 QiS Qac.
Lemma YdQq {F} k sh name xs tail(s caller:state 64 F)site args:name<>strlit "build_mpt_indexed" ->lreach(DecCall k sh name xs tail)s site caller ->YJ site(strlit "build_mpt_indexed")args ->exists b ls rt val fin,entry_call s name xs b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),fin) /\ shape_of val=sh/\let u:=set_var k val(set_locals(locals s)fin)in reached(DecCall k sh name xs tail)s tail u/\lreach tail u site caller.
Proof.
intros Diff R C;destruct(lreach_first _ _ _ _ R)as[(-> &_)|(p&u&E&Rest)].
{ destruct C as[Bad _];congruence. }
assert(At:reached(DecCall k sh name xs tail)s p u)by(eapply reached_child;[apply reached_root|apply Ys6,E]).
inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|auto]]].
Qed.
Theorem YdQr {F}(s caller:state 64 F)q args hdr si pl st pad:mapped s ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->Yn s hdr ->8<=w2n hdr ->w2n hdr<=w2n Yy ->YcO s hdr ->Yb5 s st pad YG ->lreach YgG s q caller ->YJ q(strlit "build_mpt_indexed")args ->exists pre,reached YgG s indexed_transactions pre/\lreach indexed_transactions pre q caller/\mapped pre/\ Ya pre(strlit "pl")pl/\YaJ(w2n hdr)(globals pre) /\YcO pre hdr/\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M Si Obj Ptr Low Cap Table Layout Path C.
destruct(YdQi s caller q args hdr si pl st pad M Si Obj Ptr Low Cap Table Layout Path C)as(m&ToM&Rest&Mm&H&P&Floor&Tm&Old).
destruct(YdQp F m caller q args hdr Mm H ltac:(change(w2n hdr+248<=18446744073709551616);change(w2n hdr<=2952790016)in Cap;lia)Floor Rest C)as(en&ToEn&Ren&Hen& (base&Hb&Below&Fit) &Kept).
pose proof(path_mapped _ _ _ _ Mm ToEn)as Me.
rewrite header_size_call in Ren.
destruct(YdQq _ _(strlit "block_rlp_length")_ _ _ _ _ _ ltac:(discriminate)Ren C)as(body0&ls&rt&val&fin& (vs&A&Look&_) &Run&Shape&ToGuard&Guard).
assert(Fn:FLOOKUP Yi(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yh guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?st0)=_=>destruct(YcVU st0 fin base _ Me Hb Fit Run)as(Hf&Same)end.
destruct(YdQW _ _ _ _ _ _ _ Guard C eq_refl)as(pre&Pass&Sub).
apply YdNG in Pass as Eq;subst pre.
lazymatch type of Sub with lreach _ ?u _ _=>set(pre:=u)in*end.
assert(Step:reached(Seq reject_size indexed_transactions)pre indexed_transactions pre).
{ destruct(YdQW _ _ _ _ _ _ _ Guard C eq_refl)as(z&Passed&_).
pose proof(YdNG _ _ _ _ _ Passed)as ->;eapply reached_child;[apply reached_root|apply seq_right_run,Passed]. }
assert(At:reached YgG s indexed_transactions pre).
{ eapply reached_trans;[exact ToM|];eapply reached_trans;[exact ToEn|];rewrite header_size_call.
eapply reached_trans;[exact ToGuard|exact Step]. }
pose proof(path_mapped _ _ _ _ M At)as Mp.
assert(W:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a).
{ intros a Bot Top;change(memory fin a=memory s a);rewrite Same by lia;change(memory en a=memory s a);rewrite Kept,Old by lia;reflexivity. }
exists pre;refine(conj At(conj Sub(conj Mp(conj(YcfB s pre si pl M Si Obj At)(conj _(conj _ W)))))).
- exists base;exact(conj Hf(conj Below Fit)).
- apply(YqT s pre hdr hdr Table(N.le_refl _));[|rewrite(proj2 M),(proj2 Mp);reflexivity|exact W].
assert(Key:keeps_key(strlit "bs")YdE YgG=true)by(vm_compute;reflexivity).
exact(proj2(Yaf _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)Key At)).
Qed.
End Qafb.
Module Qafc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qep QcB QTP Qan QQ QT QN QU QJ Qaq SiteTracker Qae Qad QcN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qi3 Qe0 Qdd Qafb Qh7 QeS QS9 QfN Qii Qis Qaa Qhu QZ.
Import extra.
Local Example transaction_args_unique:allcalls(strlit "build_mpt_indexed")Yyu=[ [Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")] ].
Proof. vm_compute;reflexivity. Qed.
Lemma YdQs {F}(pre caller:state 64 F)site:lreach indexed_transactions pre site caller ->YJ site(strlit "build_mpt_indexed")YcVY ->caller=pre.
Proof.
intros R C;change(lreach(Seq(Call(Some(None,None))(strlit "build_mpt_indexed")YcVY)Yyu)pre site caller)in R;destruct(lreach_seq _ _ _ _ _ R)as[(-> &_)|[Left|(u&_&Tail)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_&E)|(p&s&Edge&_)];[exact E|inversion Edge].
- pose proof(Ygi _ _ _ _ _ _ Tail C)as In;rewrite transaction_args_unique in In;destruct In as[Impossible|[]];discriminate.
Qed.
Theorem YdQt {F}(start en caller:state 64 F)site hdr si pl st pad arr n ls:mapped en ->Ya en(strlit "si")si ->memory en si=panSem.Word pl ->Yn en hdr ->w2n hdr<=w2n Yy ->YcO en hdr ->Yb5 en st pad YG ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=panSem.Word arr ->memory en(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\YyM start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoT en arr hdr n ->lreach YgG en site caller ->YJ site(strlit "build_mpt_indexed")YcVY ->entry_call caller(strlit "build_mpt_indexed")YcVY(Yh guestFn_build_mpt_indexed)ls One ->YdQU start caller YcVY.
Proof.
intros M Si Obj Ptr Cap Table Layout Low Room Arr Count Bound Ord Size Values Lex Site(vs&Args&Look&Tick).
destruct(YdQr en caller site YcVY hdr si pl st pad M Si Obj Ptr ltac:(lia)Cap Table Layout Lex Site)as(pre&To&Sub&Mp&Pl& (mark&Hp&Grow&Limit) &T&Keep).
pose proof(YdQs pre caller site Sub Site)as ->.
assert(A:memory pre(pl+n2w 32)%w=panSem.Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=panSem.Word(n2w n))by(rewrite Keep;[exact Count|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(Vpre:YoT pre arr mark n).
{ intros j J;destruct(Values j J)as(ptr&len&Pj&Lj&Range&Nz);exists ptr,len;unfold Ynm in*.
destruct(Ord ltac:(lia))as(Base&_);rewrite !Keep by(rewrite Yq;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(YcgU hdr mark ptr len Grow Range)Nz))). }
change(extra.OPT_MMAP(eval pre)[YjY(strlit "pl")32;YjY(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(YjY(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(YjY(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(YgT _ _ _ X)as(wx& ->);destruct(YgT _ _ _ Y)as(wy& ->).
destruct(YMg _ _ _ _ X)as(px&Px&Ax);destruct(YMg _ _ _ _ Y)as(py&Py&Ay).
unfold Ya in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as<-;injection Py as<-;unfold Yl in Ax,Ay;rewrite A in Ax;rewrite N in Ay;injection Ax as<-;injection Ay as<-.
destruct(eval pre(Var Local(strlit "txr")))as[out|]eqn:O;[|discriminate].
exists hdr,mark,arr,n,out;split;[unfold YcVY;cbn[extra.OPT_MMAP];rewrite X,Y,O;reflexivity|].
split;[exact Hp|split;[exact Bound|split;[lia|split;[exact Vpre|split;[intro J;exact(proj2(Ord J))|auto]]]]].
Qed.
End Qafc.
Module Qafd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgP QaXK Qa6 QJ Qaf QG Qg1 QaN Qdb Qaj QT QN QU Qdd QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX QaZI.
Lemma route_after_seq {F} p q ds(s h:state 64 F)target:follows_route(seq_second::ds)(Seq p q)s target h ->p<>q ->exists u,evaluate(p,s)=(None,u) /\follows_route ds q u target h.
Proof.
intros(b&u&D&E&Rest)Diff;injection D as<-;inversion E;subst;try congruence;eauto.
Qed.
Lemma route_after_decl {F} k sh e p ds(s h:state 64 F)target:follows_route(declaration_tail::ds)(Dec k sh e p)s target h ->exists v,eval s e=Some v/\follows_route ds p(set_var k v s)target h.
Proof. intros(b&u&D&E&Rest);injection D as<-;inversion E;subst;eauto. Qed.
Theorem header_binding_scan_data {F}(s h:state 64 F)pl arr n:code s=Yi ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<9223372036854775808 ->follows_route Ycx5 Yev s Yy7 h ->Ycoi h arr n/\memory h=memory s/\globals h=globals s/\memaddrs h=memaddrs s/\be h=be s/\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold Ycon,Ycx5 in Path.
destruct(route_after_seq panLang.Skip _ _ _ _ _ Path ltac:(discriminate))as(s1&Skip&P1);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P1)as(v&Read&P2).
destruct(YgT _ _ _ Read)as(w& ->);pose proof(YlY _ _ _ _(Ybj _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
destruct(route_after_decl _ _ _ _ _ _ _ _ P2)as(v&ReadN&P3).
destruct(YgT _ _ _ ReadN)as(w& ->);pose proof(YlY _ _ _ _(Ybj _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P3)as(v& [= <-] &P4).
lazymatch type of P4 with follows_route _ _ ?en _ _=>set(entry:=en)in*end.
destruct(route_after_seq _ _ _ _ _ _ P4 ltac:(discriminate))as(mid&Scan&Suffix).
assert(Args:Ya entry(strlit "txs")arr/\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T&Nn&I);destruct(Ycol entry mid arr n Cap T Nn I Scan)as(Pos&Same).
destruct(route_after_seq _ _ _ _ _ _ Suffix ltac:(discriminate))as(last&End& [_ Eq]);rewrite evaluate_eqn in End;injection End as<-;subst h.
pose proof(YgH _(@Yh3 F)Y8a eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom&_&Byte&_).
split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybg(strlit "si")Y8a eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import SourceSemantics.
Import QaXJ QcN Qan Qae Qad QfN Qii QaXL.
Theorem YdQu input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yy7 h ->exists hdr si pl arr n,Yn h hdr/\w2n hdr<=w2n Yy/\YcO h hdr/\Ya h(strlit "si")si/\ memory h si=Word pl/\w2n YG<=w2n pl/\w2n pl+48<=w2n hdr/\ memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\ (0<n ->w2n YG<=w2n arr/\YyM start hdr arr) /\w2n arr+16*n<=w2n hdr/\YoT h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeX _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&Reach&Route).
destruct(YcU8 input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Ycoe input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room& (hp&Hp&Floor&_) &Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
unfold Yn in H;rewrite H in Hp;injection Hp as<-.
destruct(header_binding_scan_data st h pl arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(Pos&Mem&Gl&Dom&Byte&Loc).
exists hdr,si,pl,arr,n;split;[unfold Yn;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(YqT st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;lia].
- split;[lia|apply(Ycom st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End Qafd.
Module Qafe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qep Qan QQ QT QN QJ Qaq SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qe0 Qac Qh7 QS9.
Import extra.
Import SourceSemantics.
Import Qafc Qafd QiU QcT Qav Qg1 QaW Qaf QG Qah Qaw Qab.
Local Definition YdQv(f:funname):=bool_decide(f=strlit "payload_header").
Local Definition YdQw(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>YdQv f|_=>false end.
Local Example header_origins:forallb(Yrq YcV3 YdQv)(functions guestAst)=true/\ forallb(YaD(Yiw YcV3(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yiw YcV3(fun _=>false))(fun _=>true)QG.entry_call=true/\ Ye1 YdQw QG.entry_call=[Yy7].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdQx {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start YgG en ->exists h ls rt,reached QG.entry_call start Yy7 h/\ QJ.entry_call h(strlit "payload_header")[Var Local(strlit "si")]YgG ls rt/\en=set_locals ls(dec_clock h).
Proof.
intros C At;destruct header_origins as(D&Ps&X&Sites).
destruct(Ygm YcV3(fun _=>false)YdQv D Ps _ start en _ C X eq_refl At eq_refl)as(p&h&R&Edge& [Bad|(f&args&ls&rt&Name&Call&Enter&Eq)]);[discriminate|].
unfold YdQv in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:YdQw p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];reflexivity).
pose proof(Yc7 YdQw _ _ _ _ C R Mark)as Hit;rewrite Sites in Hit;destruct Hit as[<-|[]].
change(strlit "payload_header"=strlit "payload_header" /\[Var Local(strlit "si")]=args)in Call.
destruct Call as[_<-];exists h,ls,rt;auto.
Qed.
Local Opaque guestAst.
Theorem YdQy input ctxt s0 k en caller site ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgG en ->lreach YgG en site caller ->YJ site(strlit "build_mpt_indexed")YcVY ->QJ.entry_call caller(strlit "build_mpt_indexed")YcVY(Yh guestFn_build_mpt_indexed)ls One ->YdQU start caller YcVY.
Proof.
intros D start At Lex Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YcV5 start en M(Yaa _ _ _ D)At)as Layout.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdQx start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdQu input ctxt s0 k h D To)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo1 h _ _ _ _ _ _ _ _[ValWord si] (YN _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
eapply(YdQt start _ caller site hdr si pl YcZ YcY arr n ls);first[exact Me|reflexivity|exact Obj|exact Ptr|exact Cap|exact Table|exact Layout|exact Low|exact Room|exact Arr|exact Count|exact Bound|exact Ord|exact Size|exact Values|exact Lex|exact Site|exact Enter].
Qed.
End Qafe.
Module Qaff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QTP QaN QQ QT QN QU QJ Qaq SiteTracker Qae Qad QcN QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QafU Qe0 Qh7 QeS QS9 Qis.
Import extra.
Import SourceSemantics.
Import QG Qab.
Import lemmas.
Import QaSC QaSN QaSn QiR QaN QaSB QsI.
Local Opaque evaluate Yi guestAst.
Definition YdQz:list(exp 64):=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")].
Theorem YdR0 {F}(start s caller:state 64 F)site hdr n ls:mapped s ->YaJ(w2n hdr)(globals s) ->YcO s hdr ->eval s(YjY(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->lreach Yyu s site caller ->YJ site(strlit "build_mpt_indexed")YdQz ->QJ.entry_call caller(strlit "build_mpt_indexed")YdQz(Yh guestFn_build_mpt_indexed)ls One ->YdQU start caller YdQz.
Proof.
intros M(base&Hb&Before&Cap)Table Count Bound Path Here(vs&Args&Look&Tick).
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> &_)|(v&V&Rest)];[contradiction|].
change(eval s(YjY(strlit "pl")56)=Some v)in V.
rewrite Count in V;injection V as<-.
set(en:=set_var(strlit "nwd")(ValWord(n2w n))s)in*.
destruct(YdQW _ _ _ _ _ _ _ Rest Here eq_refl)as(u&Alloc&Tail).
assert(N:Ya en(strlit "nwd")(n2w n))by reflexivity.
destruct(YcdF en u base(n2w n) (proj1 M)Hb N Alloc)as(Gu&Lu&Mem&Limit&Room).
set(hp:=Yac base((n2w n*n2w 16)+n2w 16)%w)in*.
specialize(Room Cap);rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia).
destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> &_)|(i& [= <-] &Phase)];[contradiction|].
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
change(lreach(Seq YcdH YOs)head site caller)in Phase.
destruct(YdQW _ _ _ _ _ _ _ Phase Here eq_refl)as(b&Loop&B).
assert(Array:FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base))by(change(FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite Gu,FLOOKUP_UPDATE;reflexivity).
assert(Hp:Yn head hp)by(unfold head,Yn;cbn[set_var set_locals globals];rewrite Gu,!FLOOKUP_UPDATE;reflexivity).
assert(Nn:Ya head(strlit "nwd")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact N).
assert(Mh:mapped head)by exact(YI _ _ _ _ Alloc M).
assert(Prefix:Ycda head base n 0(w2n hp))by(intros j J;lia).
destruct(Ycf4 head b base hp 0 n Mh Hp Limit ltac:(lia)Array eq_refl Nn ltac:(lia)Bound Prefix Loop)as(top&Ht&TRange&Filled&Keys&Older).
change(lreach(Seq(Call(Some(None,None))(strlit "build_mpt_indexed")YdQz)YMQ)b site caller)in B.
destruct(lreach_seq _ _ _ _ _ B)as[(-> &_)|[At|(z&_&Suffix)]];[contradiction| |exact(False_rect _(Ygi _ _ _ _ _ _ Suffix Here))].
destruct(lreach_first _ _ _ _ At)as[(_& ->)|(p&st&Edge&_)];[|inversion Edge].
assert(Arr:FLOOKUP(globals b)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite Keys by discriminate;exact Array).
assert(Num:Ya b(strlit "nwd")(n2w n))by(unfold Ya;rewrite(Ybg(strlit "nwd")YcdH eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Tab:YcO b hdr).
{ apply(YqT s b hdr hdr Table(N.le_refl _)).
- rewrite Keys by discriminate;change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Gu,!FLOOKUP_UPDATE;reflexivity.
- rewrite(proj2(YI _ _ _ _ Loop Mh)),(proj2 M);reflexivity.
- intros a Bot Fit;rewrite Older by lia;change(memory u a=memory s a);rewrite Mem;reflexivity. }
unfold YdQz in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Num in Args.
destruct(FLOOKUP(locals b)(strlit "wr"))as[out|]eqn:Out;[|discriminate].
exists hdr,top,base,n,out;split;[unfold YdQz;cbn[extra.OPT_MMAP eval];rewrite Arr,Num,Out;reflexivity|].
split;[exact Ht|split;[exact Bound|split;[lia|split;[|split;[intro J;left;exact Before|split;[lia|split;[lia|exact Tab]]]]]]].
apply(YcgW b base top n Filled);[destruct Table as(bs&tab&_&_&Bot&Gap&Fit&_);lia|lia].
Qed.
End Qaff.
Module Qafg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf QG Qg1 QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX QaZI.
Import SourceSemantics.
Import QaXJ Qan Qae Qii Qafd QaZ3 Qaa QaZ5 Qgn.
Theorem YdR1 input ctxt s0 k h hdr si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yy7 h ->Yn h hdr ->Ya h(strlit "si")si ->memory h si=Word pl ->Yis start si/\ w2n si+96<=w2n pl/\ exists rows count,YMv h(pl+n2w 48)%w rows count/\w2n count<=2^32/\ w2n YG<=w2n(pl+n2w 48)%w/\w2n(pl+n2w 48)%w+16<=w2n hdr/\YyM start hdr(pl+n2w 48)%w.
Proof.
intros D start Site Ptr Si Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeX _ _ _ _ _ _(proj1 header_scan_checked)C Site)as(st&Reach&Route).
destruct(Ycoe input ctxt s0 k st D Reach)as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&Mem&G&_&_&Loc).
unfold Ya in Si,Si0;rewrite Loc,Si0 in Si;injection Si as<-.
rewrite Mem,Obj0 in Obj;injection Obj as<-.
destruct(Ycwc input ctxt s0 k st D Reach)as(si' &p' &fin' &bs&Digit&S&P&O&Bot&W&Top& (hp&Hp&Floor&Limit) & (rows&cnt&R&N&_&Small) &_).
unfold Ya in S,P;rewrite Si0 in S;injection S as<-;rewrite Obj0 in O;injection O as<-.
unfold Yn in Ptr;rewrite G,Hp in Ptr;injection Ptr as<-.
assert(F:w2n(p+n2w 48)%w=w2n p+48)by(apply Yq;pose proof(w2n_lt hp);lia).
split;[exact Digit|split;[exact W|]];exists rows,cnt;split.
- unfold YMv;rewrite Mem;split;[exact R|rewrite<-WORD_ADD_ASSOC,word_add_n2w;exact N].
- split;[change(2^32)with 4294967296;change(w2n hp<=2952790016)in Limit;lia|].
rewrite F;split;[lia|split;[lia|right;intros x Hx;unfold start in Hx;rewrite Key in Hx;injection Hx as<-;rewrite F;lia]].
Qed.
Theorem YdR2 input ctxt s0 k h hdr si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yy7 h ->Yn h hdr ->Ya h(strlit "si")si ->memory h si=Word pl ->exists rows count,YMv h(pl+n2w 48)%w rows count/\w2n count<=2^32/\ w2n YG<=w2n(pl+n2w 48)%w/\w2n(pl+n2w 48)%w+16<=w2n hdr/\YyM start hdr(pl+n2w 48)%w.
Proof. intros D start Site Ptr Si Obj;exact(proj2(proj2(YdR1 input ctxt s0 k h hdr si pl D Site Ptr Si Obj))). Qed.
End Qafg.
Module QXm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qep QQ QT QN QU QJ Qaq SiteTracker Qae Qad QhZ QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qi3 Qe0 Qac Qi8 QiJ QhI QaM QaSW Qax QsI Qfd Qqp Qav QhZ.
Definition literal32(sh:shape)(args:list(exp 64)):bool:=match sh,args with One,[panLang.Const z]=>bool_decide(z=n2w 32)|_,_=>false end.
Lemma YdR3 sh args:literal32 sh args=true ->sh=One/\args=[panLang.Const(n2w 32)].
Proof.
destruct sh,args as[|a rest];try discriminate;destruct a;try discriminate;destruct rest;try discriminate.
intro E;apply bool_decide_spec in E;subst;auto.
Qed.
Fixpoint reaches_alloc32(mark:prog 64->bool)key(p:prog 64):bool:=if mark p then false else match p with|Dec _ _ _ q|Seq _ q=>reaches_alloc32 mark key q|DecCall k sh f args q=>if(bool_decide(k=key/\f=strlit "alloc") &&literal32 sh args)%bool then byte_spine_slot mark key q else reaches_alloc32 mark key q|_=>false end.
Lemma YdR4 {F} mark target(pre:state 64 F)p s root(start:state 64 F)key low:caller_path mark target pre p s ->reaches_alloc32 mark key p=true ->reached root start p s ->mapped start -> (forall q t,reached root start(DecCall key One(strlit "alloc")[panLang.Const(n2w 32)]q)t ->YaJ low(globals t)) ->exists dst,Ya pre key dst/\low<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros Path;induction Path;intros Test At M Floor;cbn[reaches_alloc32]in Test.
- destruct target;cbn[reaches_alloc32]in Test;rewrite H in Test;discriminate.
- rewrite H in Test;eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply dec_run;eassumption]|exact M|exact Floor].
- rewrite H in Test;eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply seq_right_run;eassumption]|exact M|exact Floor].
- rewrite H in Test;destruct(_&&_)%bool eqn:B in Test.
+apply andb_true_iff in B as(Name&Lit);apply bool_decide_spec in Name;destruct Name as(-> & ->);apply YdR3 in Lit as(-> & ->).
destruct(Floor q s At)as(dst&Hp&Low&Cap).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yo1 s _ _ pc ls rt _ _ _[ValWord(n2w 32)] (proj1 Ms)Yey H0 eq_refl)as(-> & ->).
lazymatch type of H1 with evaluate(_,?en)=_=>destruct(Yd8 en mid(n2w 32)v(proj1 Ms)eq_refl H1)as(ptr&Ptr&Room&Limit& -> &Mem&G)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
exists dst;split;[unfold Ya;rewrite(YceY _ _ _ _ _ _ Path Test);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
specialize(Room Cap);change(w2n dst+32<=w2n(Yac dst(n2w 32)))in Room;lia.
+eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact M|exact Floor].
Qed.
Lemma YdR5 {F}(en pre:state 64 F)hdr:mapped en ->Yn en hdr ->w2n hdr<=w2n Yy ->reached YgG en Qi3.indexed_transactions pre ->exists dst,Ya pre(strlit "txr")dst/\w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M Hp Cap Site;destruct header_trie_single_site as(Closed&Spine).
pose proof(YX0 Ycd8 YcdB Closed YgG Spine en pre _(proj1 M)Site eq_refl)as Path.
assert(Test:reaches_alloc32 Ycd8(strlit "txr")YgG=true)by(vm_compute;reflexivity).
apply(YdR4 _ _ _ _ _ _ en _ _ Path Test(reached_root _ _)M).
intros q t At;destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(Yom YgG en(w2n hdr) (proj1 M)_ Ycd6(proj2(proj2 tx_root_steps))Marks Pure _ _ t At eq_refl).
- intros p y args Visit Here;pose proof(YaR _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj Hp(conj(N.le_refl _)Cap)).
Qed.
End QXm.
Module Qafh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QTP Qan QQ QT QN QU QJ SiteTracker Qae Qad QcN QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qi3 Qak Qe0 Qh7 QfN Qii Qis.
Import extra.
Import SourceSemantics.
Import Qaf QG Qah Qab QaZC QaZ5 QaUr QaTm Qh7 QgV QaY QaS9 Qai Qdi QaA.
Local Opaque evaluate Yi guestAst.
Theorem YdR6 input ctxt s0 k pre b hdr dst arr(n:N)mark lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start indexed_transactions pre ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")YcVY,pre)=(None,b) ->YaJ(w2n hdr)(globals pre) ->YcO pre hdr ->Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yy ->Yn pre mark ->eval pre(YjY(strlit "pl")32)=Some(ValWord arr) ->eval pre(YjY(strlit "pl")40)=Some(ValWord(n2w n)) -> (0<n ->YyM start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->YoT pre arr mark n ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YyM start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YMv pre slot first second ->lower<=clock b ->YaJ(w2n hdr)(globals b) /\locals b=locals pre/\YcO b hdr/\YMv b slot first second.
Proof.
intros D start At Call Floor Table Dest Low Fit Hp Ar Count Order Bound Room V Prior Saved SlotOrder Front SlotFit Pair Time;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
split;[exact(Ycd4 pre b YcVY(w2n hdr)C Floor Call)|].
split;[exact(Yil _ _ _ _ Call)|].
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|exact(seq_left_run(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YcVY)Yyu pre)]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[YjY(strlit "pl")32;YjY(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:Y7Q entry mark arr n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
split;[exact(YcgH input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved entry mark arr n Enter CallFields Order)Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia))|].
exact(Ycwz input ctxt s0 k entry mid hdr dst lower rv mark arr n slot first second D Enter Prior Saved CallFields Order SlotOrder Front SlotFit Pair Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End Qafh.
Module Qafi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qep QTP Qan QQ QT QN QU QJ Qaq SiteTracker QY Qae Qad QcN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qe0 Qdd Qac Qafb Qh7 QeS QS9 QfN Qii Qis Qaa Qhu QZ.
Import extra.
Import SourceSemantics.
Import QiU QG Qah Qaw Qab.
Import lemmas.
Import Qaff Qafh QXm QaZ5 Qcy Qb6 QaA QsI.
Local Opaque evaluate Yi guestAst.
Import QeS.
Theorem YdR7 input ctxt s0 k en caller site hdr si pl arr n rows count ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start YgG en ->Yn en hdr ->w2n hdr<=w2n Yy ->YcO en hdr ->Ya en(strlit "si")si ->memory en si=panSem.Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=panSem.Word arr ->memory en(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\YyM start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoT en arr hdr n ->YMv en(pl+n2w 48)%w rows count ->w2n count<=2^32 ->w2n YG<=w2n(pl+n2w 48)%w ->w2n(pl+n2w 48)%w+16<=w2n hdr ->YyM start hdr(pl+n2w 48)%w ->lreach YgG en site caller ->YJ site(strlit "build_mpt_indexed")YdQz ->QJ.entry_call caller(strlit "build_mpt_indexed")YdQz(Yh guestFn_build_mpt_indexed)ls One ->Ya caller(strlit "nwd")count/\ YdQU start caller YdQz.
Proof.
intros D start Sites ToEn Hp Cap Tbl Si Obj Bot Room Arr Num Bound Ord Size Values Pair CountBound Front Fit Order R Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M ToEn)as Me;pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb _(proj1 M)Sites))as[Prior Saved].
destruct(YdQr en caller site YdQz hdr si pl _ _ Me Si Obj Hp ltac:(lia)Cap Tbl(YcV5 start en M Base ToEn)R Here)as(pre&To&Sub&Mp&Pl& (mark&Hm&Grow&Limit) &T&Keep).
destruct(YdR5 en pre hdr Me Hp Cap To)as(dst&Dest&Low&End).
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YcVY)Yyu)pre site caller)in Sub.
destruct(lreach_seq _ _ _ _ _ Sub)as[(-> &_)|[Left|(post&Call&Tail)]];[contradiction| |].
{ destruct(lreach_first _ _ _ _ Left)as[(-> &_)|(p&st&Edge&_)];[destruct Here as[_ Bad];discriminate|inversion Edge]. }
assert(A:memory pre(pl+n2w 32)%w=panSem.Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=panSem.Word(n2w n))by(rewrite Keep;[exact Num|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(Vpre:YoT pre arr mark n).
{ intros j J;destruct(Values j J)as(ptr&len&Pj&Lj&Range&Nz);exists ptr,len;unfold Ynm in*.
destruct(Ord ltac:(lia))as(L&_);rewrite !Keep by(rewrite Yq;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(YcgU hdr mark ptr len Grow Range)Nz))). }
assert(P:YMv pre(pl+n2w 48)%w rows count).
{ destruct Pair as[P1 P2];split;[rewrite Keep;[exact P1|exact Front|lia]|rewrite Keep;[exact P2|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]]. }
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&bindings&rt&val&mid&Args&_).
change(extra.OPT_MMAP(eval pre)[YjY(strlit "pl")32;YjY(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(YjY(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(YjY(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(YgT _ _ _ X)as(wx& ->);destruct(YgT _ _ _ Y)as(wy& ->).
destruct(YMg _ _ _ _ X)as(px&Px&Ax);destruct(YMg _ _ _ _ Y)as(py&Py&Ay).
unfold Ya in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as<-;injection Py as<-;unfold Yl in Ax,Ay;rewrite A in Ax;rewrite N in Ay;injection Ax as<-;injection Ay as<-.
destruct(YdR6 input ctxt s0 k pre post hdr dst arr n mark 0(pl+n2w 48)%w rows count D(reached_trans _ _ _ _ _ _ ToEn To)Call ltac:(exists mark;auto)T Dest Low End Hm X Y(fun J=>proj2(Ord J))Bound ltac:(lia)Vpre Prior Saved Order Front Fit P(N.le_0_l _))as(Floor&Loc&Tp& [_ Cnt]).
assert(Seen:eval post(YjY(strlit "pl")56)=Some(ValWord count)).
{ destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> &_)|(w&Read&_)];[contradiction|].
change(eval post(YjY(strlit "pl")56)=Some w)in Read.
destruct(YgT _ _ _ Read)as(sw& ->);destruct(YMg _ _ _ _ Read)as(p&Pp&Cell).
unfold Ya in Pp;rewrite Loc,Pl in Pp;injection Pp as<-.
unfold Yl in Cell;rewrite<-WORD_ADD_ASSOC,word_add_n2w in Cnt;change(memory post(pl+n2w 56)%w=panSem.Word count)in Cnt;rewrite Cnt in Cell;injection Cell as<-;exact Read. }
split.
{ destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> &_)|(v&V&Rest)];[contradiction|].
change(eval post(YjY(strlit "pl")56)=Some v)in V;rewrite Seen in V;injection V as<-.
unfold Ya;lazymatch type of Rest with lreach ?body ?st _ _=>rewrite(YjI(strlit "nwd")body st site caller eq_refl Rest)end;reflexivity. }
apply(YdR0 start post caller site hdr(w2n count)ls(YI _ _ _ _ Call Mp)Floor Tp);try assumption.
rewrite n2w_w2n;exact Seen.
Qed.
End Qafi.
Module Qafj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qep Qan QQ QT QN QU QJ Qaq SiteTracker QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qe0 Qac QS9 Qaa.
Import extra.
Import SourceSemantics.
Import Qafd QiU Qaf QG Qah Qaw Qab Qafe Qaff Qafi Qafg Qb6.
Local Opaque guestAst.
Import Qcw Qgn QaZH Qcy.
Import lemmas.
Theorem YdR8 input ctxt s0 k en caller site ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start YgG en ->lreach YgG en site caller ->YJ site(strlit "build_mpt_indexed")YdQz ->QJ.entry_call caller(strlit "build_mpt_indexed")YdQz(Yh guestFn_build_mpt_indexed)ls One -> (exists si pl count(hdr:word 64),Ya en(strlit "si")si/\memory en si=Word pl/\memory en(pl+n2w 56)%w=Word count/\ Ya caller(strlit "nwd")count/\w2n count<=2^32/\w2n YG<=w2n(pl+n2w 56)%w/\ w2n(pl+n2w 56)%w+8<=w2n hdr/\Yis start(pl+n2w 56)%w/\ (forall rv fin,evaluate(YgG,en)=(Some(panSem.Return rv),fin) ->YaJ(w2n hdr)(globals fin) /\memory fin(pl+n2w 56)%w=Word count)) /\YdQU start caller YdQz.
Proof.
intros D start Sites At Lex Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YcV5 start en M(Yaa _ _ _ D)At)as Layout.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdQx start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdQu input ctxt s0 k h D To)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values).
destruct(YdR1 input ctxt s0 k h hdr si pl D To Ptr Si Obj)as(Digit&Gap&rows&count&Pair&CountBound&Front&Fit&Order).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo1 h _ _ _ _ _ _ _ _[ValWord si] (YN _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
destruct(YdR7 input ctxt s0 k _ caller site hdr si pl arr n rows count ls D Sites At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values Pair CountBound Front Fit Order Lex Site Enter)as(Num&Bounds).
destruct(Yfa start M(Yaa _ _ _ D)(Yfb _(proj1 M)Sites))as[Prior Saved].
assert(Eq56:((pl+n2w 48)+n2w 8)%w=(pl+n2w 56)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
split;[|exact Bounds];exists si,pl,count,hdr;split;[reflexivity|split;[exact Obj|split;[rewrite<-Eq56;exact(proj2 Pair)|]]].
split;[exact Num|split;[exact CountBound|split]].
- rewrite<-Eq56,Yq by(pose proof(w2n_lt hdr);lia);lia.
- assert(Off48:w2n(pl+n2w 48)%w=w2n pl+48)by(apply Yq;pose proof(w2n_lt hdr);lia).
pose proof Fit as Numeric;rewrite Off48 in Numeric.
assert(Slot:w2n(pl+n2w 56)%w=w2n pl+56)by(apply Yq;pose proof(w2n_lt hdr);lia).
split;[rewrite Slot;lia|split].
+intros ws W;specialize(Digit ws W);rewrite Slot;lia.
+intros rv fin Whole;split.
*eapply YcpA;[exact(proj1 Me)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact Whole].
*rewrite<-Eq56.
exact(proj2(Ycx4 input ctxt s0 k _ fin hdr si pl arr n rv 0(pl+n2w 48)%w rows count D At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values Pair Front Fit Order Prior Saved Whole(N.le_0_l _))).
Qed.
Theorem YdR9 input ctxt s0 k en caller site ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start YgG en ->lreach YgG en site caller ->YJ site(strlit "build_mpt_indexed")YdQz ->QJ.entry_call caller(strlit "build_mpt_indexed")YdQz(Yh guestFn_build_mpt_indexed)ls One ->YdQU start caller YdQz.
Proof.
intros D start Sites At Lex Here Enter;exact(proj2(YdR8 input ctxt s0 k en caller site ls D Sites At Lex Here Enter)).
Qed.
End Qafj.
Module Qafk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QafF QafG QafI QaTk QaTi QG SiteTracker QJ Qaq Qaf QT QN QU Qaw Qah Qab QafC Qe0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma root_handle_argument {F}(s:state 64 F)key dst ls h:code s=Yi ->QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](Yh guestFn_mpt_root)ls One ->Ya(set_locals ls(dec_clock s))(strlit "m")h ->Ya s key h.
Proof.
intros C Enter H;pose proof Enter as(vs&A&_).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as<-.
destruct(Yo1 s _ _ _ _ _ _ _ _[v;out]C(proj2(proj2 wrapper_decls))Enter ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_& ->).
unfold Ya in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.
Import QTl QafT QS9 Qafj Qafe QafJ Qcy Qb6 QQ.
Definition Y7y {F}(start:state 64 F):=forall en site caller args ls,reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller ->YJ site(strlit "build_mpt_indexed")args ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->In args Y5k ->YdQR start(set_locals ls(dec_clock caller)).
Theorem reached_builder_root_handle input ctxt s0 k entry site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->separated_index_rows start ->Y7y start ->reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YJ site(strlit "mpt_root")args ->exists mark,Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Proof.
intros D start Sites Rows Exec At Path Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdQT start entry(proj1 M)At)as(body0&u&q&c&xs&ls&To&Lex&Here&Enter&Eq&Cases).
destruct Cases as[(-> &Args)|(-> &A)].
- assert(Facts:YdQU start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(YdQy input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(YdR9 input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(YdQV start c xs ls(Ydb _ _ _ _(YN _ _(proj1 M)_ _ To)Lex)Enter Facts)as F.
rewrite<-Eq in F;destruct F as(hdr&mark&arr&n&Fields&Order&Low&Cap&Table).
destruct(Yfa start M(Yaa _ _ _ D)(Yfb _(proj1 M)Sites))as[Prior Saved].
exists mark;exact(indexed_root_caller_handle input ctxt s0 k entry site caller args hdr mark arr n 0 D At Path Call Prior Saved Fields Order Low Cap Table(N.le_0_l _)).
- pose proof(Exec u q c xs ls To Lex Here Enter A)as F;rewrite<-Eq in F.
destruct F as(mark&arr&n&Fields&Order&Cap);exists mark.
exact(execution_root_caller_handle input ctxt s0 k entry site caller args mark arr n D At Path Call Rows Fields Order Cap).
Qed.
Theorem mixed_fill_layout_cases input ctxt s0 k fill:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->separated_index_rows start ->Y7y start ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)fill ->exists h node,Ya fill(strlit "node")node/\node<>n2w 0/\ (typed_encoding_root fill h node \/exists en site caller args,reached QG.entry_call start(Yh guestFn_compute_state_root)en/\ lreach(Yh guestFn_compute_state_root)en site caller/\YJ site(strlit "mpt_root")args/\ ((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) /\ Yj caller=Yj fill/\memory caller h=panSem.Word node).
Proof.
intros D start Sites Rows Inputs Visit;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(fill_origin_layout start fill C Visit)as(root&h&node&Root&H&Dom&LoadNode&N&Nd&Frame&Typed).
exists h,node;split;[exact Nd|split;[exact N|]].
destruct(YdPa start root C Root)as(body&en&site&caller&args&ls&At&Path&Call&Enter& -> &Cases).
destruct Cases as[(-> & ->)|(-> &Cases)].
- left;apply Typed;destruct(reached_builder_root_handle input ctxt s0 k en site caller _ D Sites Rows Inputs At Path Call)as(mark&Mark&Handle).
pose proof(Ydb _ _ _ _(YN _ _ C _ _ At)Path)as Code.
pose proof(root_handle_argument caller _ _ ls h Code Enter H)as Bound.
unfold Ya in Bound;rewrite Mark in Bound;injection Bound as<-;exact Handle.
- right;exists en,site,caller,args;refine(conj At(conj Path(conj Call(conj _(conj(eq_sym Frame)LoadNode))))).
pose proof(Ydb _ _ _ _(YN _ _ C _ _ At)Path)as Code.
destruct Cases as[->| ->];[left|right];split;[reflexivity| |reflexivity|];exact(root_handle_argument caller _ _ ls h Code Enter H).
Qed.
End Qafk.
Module Qafl.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QafK Qaf8 QG QJ SiteTracker QT QN QU Qab QQ Qaw Qah Qcy Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QafF QafQ QafS Qafk QafT.
Theorem YdRA input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->separated_index_rows start ->Y7y start ->YdQQ start ->YdP2 QG.entry_call start.
Proof.
intros D start Pairs Row Entries Witness.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb _(proj1 M)Pairs))as[Prior Saved].
apply(YdQL start(proj1 M)).
{ intros fill At;destruct(YdPe start fill M Base Prior Saved At)as(Map&Arenas&_&Layout).
exact(conj Map(conj Arenas Layout)). }
intros fill At.
destruct(mixed_fill_layout_cases input ctxt s0 k fill D Pairs Row Entries At)as(h&node&Node&Non& [Typed|(en&site&caller&args&En&Path&Call&Args&Eq&Word)]).
- left;exists h,node;exact(conj Node Typed).
- right;right.
destruct(YdPW start fill(proj1 M)At)as(root&handle&n&_&_&_&_&_&N&_&_&Tag&_&Miss&_&Digest).
unfold Ya in N;rewrite Node in N;injection N as<-.
assert(Same:memory caller=memory fill)by exact(f_equal memory Eq).
destruct(Witness node h en site caller args En Path Call Args Word Non ltac:(now rewrite Same)ltac:(now rewrite Same)ltac:(now rewrite Same))as(hp&live&kinds&Pool&In).
exists node,hp,live,kinds;exact(conj Node(conj Tag(conj(YdQM caller fill hp live kinds Eq Pool)In))).
Qed.
Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import QT Qgr Qaw Qah Qb6 QQ QJ QN QG QmN.
Open Scope N_scope.
End Qafl.
Module Qafm.
Import Base.
Import words.
Import mlstring.
Import string.
Import panSem.
Import QaTw QaU1 QaTl QaTk Q8T QRE Q0k QU.
Open Scope N_scope.
Local Opaque evaluate.
Theorem tracked_publish_full_index_handle `{pair_check:DescriptorPairCheck} {F}
(s t:state 64 F)h root ret arr n:Ya s(strlit "m")h ->Ya s(strlit "root")root ->typed_returned_node s h root ->Yhv s arr h n ->w2n arr+16*n<=w2n h ->evaluate(YcIn,s)=(Some(panSem.Return ret),t) ->typed_root_handle t h/\Yhv t arr h n.
Proof.
intros M R Node Values Fit Run.
destruct(tracked_publish_typed_indexed_root s t h root ret arr n M R Node Values Fit Run)as[Fields Final].
split;[apply join_indexed_root_fields;[|exact Fields]|exact Final].
apply(path_store_result s t h ret);[|exact Run].
exists root;split;[exact M|split;[exact R|]].
apply(proj2(Y3Y s h root)).
destruct Node as(hp&live&kinds&Pool&_&In).
exists hp,live,kinds;exact(conj Pool In).
Qed.
End Qafm.
Module Qafn.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QvA Quz QaL3 QaOn Qah QG Qaw QaKu.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdi QaA Qa6P Qak QaOl QaL5 QaZ QbC.
Local Opaque guestAst Yi evaluate.
Import QaP0.
Import QaTx QaTz QaTl QgL QaTk QaOw QafT QaUq.
Local Opaque guestAst.
Definition separated_setter_effect `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(Yni h ptr len/\len<>n2w 0) ->Yhv s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->typed_root_handle t h/\Yhv t arr h n.
Theorem separated_rows_via_setter input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in @separated_setter_effect Ycgd _ start ->separated_index_rows start.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values(key&Key&Safe)Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
destruct(YcIg _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya5 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]YhA row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcIE _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcWi start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbP _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(Yal _ _ _ _ _ _ _ _ _ C Yb27 Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcIa setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkD;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_encoder_path(YN _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YN _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values Typed Path)as(Fst&Vst&Gl).
destruct(YcWz start row YhA M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(Ycgg st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcWk st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(Yc5 _ _ _ _ Inc)as(val&_& ->).
exact(Effect(set_locals ls(dec_clock st))mid h arr n ptr len v Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good Vst Room Ord Call).
Qed.
End Qafn.
Module Qafo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QaB QU QvA QaTw Qan QaL8 QaM0 QZr QgL QaTl QbN QaM QQ QaUq Qafm QaU1 Qaf Qwi QJ Qa1 Qafn QAr QaU3 QaU4 QKX QGF QG QaUG QaTk QaUm QgX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition internal_index_insertion `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall(s t:state 64 F)h node vp vl arr count,mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ys5 s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YL7 s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->Yni h vp vl ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ys5,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yhv t arr h count.
Theorem separated_typed_setter_arm `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YxP s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YL7 s h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->Yni h ptr len ->len<>n2w 0 ->Yhv s arr h n ->w2n arr+16*n<=w2n h ->internal_index_insertion start ->evaluate(YxP,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yhv t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Internal Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(tracked_typed_empty_path_arm start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YxP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YzH Ys5,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Ynk _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(tracked_typed_leaf_insert_update start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp&r&live&kinds& (_&_&_&_&_&_&_&_&_&_&_&_&Graph&_) & (_&_&Edges) &Stored&Member).
rewrite Cell in Stored;injection Stored as<-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[Ynl]in Tag;intuition congruence. }
exact(Internal s t h old ptr len arr n M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Run).
Qed.
Theorem separated_descriptor_setter `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->internal_index_insertion start ->separated_setter_effect start.
Proof.
intros M B Internal s t h arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size(out&dst&O&D&OL&DL)E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcIr _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcKi start s en h M B At H Own Edge)as(Hm&Data).
pose proof(Ycgj start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:Yg2 out<=w2n arr)by(unfold Yg2;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(Ymq _ _ _ _ _ _ _ _ _ _ setter_binding_path(YN _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YDA _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcGL en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaG p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YL7(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(separated_typed_setter_arm start row before h arr n old ptr len M B Site HH RR Cell Data' (join_indexed_root_fields row h(YcKh row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size Internal Step)as(r&Hafter&Rafter&Node&Vafter).
exact(tracked_publish_full_index_handle before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
End Qafo.
Module Qafp.
Import Base.
Import words.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafo Qafn QafT QaUo QaUl QaTw QN Qah Qaw QaOO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem execution_internal_index_insertion `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):internal_index_insertion start.
Proof.
intros s t h node vp vl arr count M B At H Old Own Cell Nz Tags Typed P L Range Values Room Run.
exact(framed_tracked_typed_internal_insert_update false start s t h node vp vl arr count(n2w 0)M B At H Old Own Cell Nz Tags Typed P L Range Values Room(N.le_0_l _)I(framed_tracked_typed_extension_rows_closed false start h(n2w 0)arr count M B)Run).
Qed.
Theorem initialized_execution_index_rows input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->separated_index_rows(set_clock k s0).
Proof.
intros D;apply(separated_rows_via_setter input ctxt s0 k D).
apply separated_descriptor_setter.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
- exact(Yaa _ _ _ D).
- apply execution_internal_index_insertion.
Qed.
End Qafp.
Module Qafq.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qag QJ QN Qa6 Qg1 QlY QaSC.
Definition Y0A:=strlit "wd_rlp_slices".
Local Definition YdRB f:=YdE f&&negb(bool_decide(f=strlit "payload_header")).
Local Example withdrawals_closed:forallb(entry_ok Y0A YdRB)(functions guestAst)=true/\ keeps_key Y0A YdRB YOs=true/\ keeps_key Y0A YdRB(YbDY Yy7)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdRC {F}(header last resumed caller:state 64 F)r site:code header=Yi ->code resumed=Yi ->evaluate(YOs,header)=(r,last) ->FLOOKUP(globals resumed)Y0A=FLOOKUP(globals last)Y0A ->reached(YbDY Yy7)resumed site caller ->FLOOKUP(globals caller)Y0A=FLOOKUP(globals header)Y0A.
Proof.
intros C C' Run Resume Path. destruct withdrawals_closed as(Closed&Tail&Cont).
rewrite(proj2(Yaf _ _ Closed _ _ _ _ C' Cont Path)),Resume.
exact(Yao _ _ Closed(_,header)C Tail _ _ Run).
Qed.
End Qafq.
Module Qafr.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qbd QaZI QaW Qg1 QN QG QaB Qav Qafq QeV Qep Qaf Qhp.
Local Definition YdRD(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example header_before_execute:Ye1 Ycx6 QG.entry_call=[Yy7] /\ forallb(cut_entry Ycx6 YdRD(fun _=>true))(functions guestAst)=true/\ YfA Ycx6 YdRD(fun _=>true)QG.entry_call=true/\ YfA Ycx6 YdRD(fun _=>true)YpB=false/\ forallb(YaD YdRD YY7)(functions guestAst)=true/\ excludes_site YdRD YY7 YgG=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QfX QhI QaSC QiJ Qaj.
Local Definition YdRE(p:prog 64):=match p with|Seq(Call _ f(Var Global k::_))_=>bool_decide(f=strlit "build_mpt_indexed" /\k=strlit "wd_rlp_slices") |_=>false end.
Local Definition YdRF f:=YcdB f&&negb(bool_decide(f=strlit "execute_block")).
Local Example withdrawals_spine:forallb(YaD YdRE YdRF)(functions guestAst)=true/\ checked_spine YdRE YdRF YgG=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdRG {F}(en rows caller h fin:state 64 F)ret site:code en=Yi ->reached YgG en YOs rows ->evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))site caller ->FLOOKUP(globals caller)Y0A=FLOOKUP(globals rows)Y0A.
Proof.
intros C At Run Path. destruct withdrawals_spine as(Closed&Spine).
pose proof(YX0 YdRE YdRF Closed YgG Spine en rows YOs C At eq_refl)as P.
destruct(evaluate(YOs,rows))as[result last]eqn:E.
destruct(YsJ _ _ _ _ _ P _ _ E)as(t&Whole&Same).
rewrite Run in Whole;injection Whole as<- <-.
unfold Yx in Same;injection Same as Mem G.
eapply(YdRC rows last(set_var(strlit "hdr")ret(set_locals(locals h)fin))caller _ site);[exact(YN _ _ C _ _ At)|exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|exact E| |exact Path].
change(FLOOKUP(globals fin)Y0A=FLOOKUP(globals last)Y0A);rewrite G;reflexivity.
Qed.
Import QB3 Qd0 QaA.
Fixpoint returned_tail(mark:prog 64->bool)(p:prog 64):option(prog 64):=if mark p then Some p else match p with|Dec _ _ _ q|DecCall _ _ _ _ q=>returned_tail mark q|Seq a q=>if ordinary_with_bytes a then returned_tail mark q else None|_=>None end.
Lemma YdRH {F} mark p target:returned_tail mark p=Some target ->forall root(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u/\ evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Check root start st fin ret Path Run;cbn[returned_tail]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Test in Check end;try solve[injection Check as<-;eauto];try discriminate.
- destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v&last&_&_&R&E&_).
eapply IHp;eassumption.
- destruct(ordinary_with_bytes p1)eqn:Fall;[|discriminate].
destruct(QaA.YdO p1 p2 st fin ret(fun x y v E=>YfU p1 Fall x y _ E)Run)as(mid&A&B).
eapply IHp2;[exact Check|eapply reached_child;[exact Path|eapply seq_right_run;exact A]|exact B].
- destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs&b&ls&rt&val&z&last&_&_&_&_&R&E&_).
eapply IHp;eassumption.
Qed.
Local Example withdrawals_on_return:returned_tail YdRE YgG=Some YOs.
Proof. vm_compute;reflexivity. Qed.
Import QbY.
End Qafr.
Module Qafs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbY QJ SiteTracker QaM QhI QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YdRI {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->forall root st,lreach root st p s ->lreach root st target u.
Proof.
induction 1;intros root st Hit;try exact Hit.
all:apply IHcaller_path;eapply lrs;[exact Hit|];econstructor;eassumption.
Qed.
End Qafs.
Module Qaft.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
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
Import QaM Qwt Qav Qlc Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav QY Qae Qad.
Import alignment.
Import QaS Qqp Qfd.
Import QaO3 QaM Qh7 QhZ Qep Qac QhI Qja QaSp Qafr QdC Qfm Qdc QaSC QU.
Local Definition YdRJ(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example withdrawal_count_path:prefix_target YdRJ[strlit "wr"]YceP=Some Yyu/\ YFd YceP=true/\ forallb(YaD YdRJ Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdRK {F}(s t rows:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(YgG,s)=(Some(panSem.Return ret),t) ->reached YgG s YOs rows ->exists dst arr,Ya rows(strlit "wr")dst/\ FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\ w2n hdr<=w2n dst/\ w2n dst+32<=w2n arr/\ w2n arr<=w2n Yy.
Proof.
intros M H Cap Run Hit;destruct withdrawal_root_steps as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb9Y _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached YgG s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaJ(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(Yom YgG s(w2n hdr) (proj1 M)_ YceO Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaR _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcUr s entry z YgG(strlit "wr")YceP 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&Globals&Room&Limit&Tail).
destruct withdrawal_count_path as(WP&Flow&Obs).
destruct(checked_prefix _ _ _ _ WP YceP bound bound fin ret(reached_root _ _)Tail)as(post&last&Path&Slots&E).
assert(W:Ya post(strlit "wr")dst)by(unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity).
set(next:=Yac dst(n2w 32)).
assert(Hp:Yn bound next)by(unfold Yn;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(Yqf YdRJ YceP bound post Yyu(w2n next)Obs(proj1 Mb)Flow(ex_intro _ next(conj Hp(conj(N.le_refl _)Limit)))Path eq_refl)as HpPost.
destruct(Ycf6 post last next dst ret(path_mapped _ _ _ _ Mb Path)HpPost W E)as(arr&top&count&u&end_&Pub&Phase&Count&Arr&Nwd&Wr&_&Fits&CapTop&_).
assert(U:u=rows).
{ destruct Qafr.withdrawals_spine as(Cl&Sp).
apply(YcdA _ _ Cl YgG s u rows YOs Sp(proj1 M)eq_refl); [exact(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Pub))|exact Hit]. }
subst u;exists dst,arr;split;[exact Wr|split;[exact Arr|unfold next in*;lia]].
Qed.
End Qaft.
Module Qafu.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QU.
Import Ast.
Import SourceSemantics.
Import QaZC Qis QT QJ QG Qai Qii QcN QaS Qan QfN Qhu Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdRL input ctxt s0 k s t hdr dst lower ret mark arr n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Y7Q s mark arr n ->(0<n ->YyM start hdr arr) -> (0<n ->w2n YG<=w2n arr) ->YaJ(w2n hdr)(globals s) ->YcO s hdr ->Ya s(strlit "out")dst -> (w2n arr+16*n<=w2n dst \/w2n dst+32<=w2n arr) ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YoT t arr mark n.
Proof.
intros D start At Prior Saved Call Order Floor Alloc Tab Out Apart Fit Run Time j J.
pose proof Call as(_&_&_&_&Room&Values).
destruct(Values j J)as(ptr&len&P&L&R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply Yq;pose proof(w2n_lt mark);lia).
assert(Len:(slot+n2w 8)%w=Ynm arr j).
{ unfold Ynm,slot;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
assert(Ord:YyM start hdr slot).
{ destruct(Order ltac:(lia))as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]. }
destruct(Ycwy input ctxt s0 k s t hdr dst lower ret mark arr n slot ptr len D At Prior Saved Call Order Ord ltac:(specialize(Floor ltac:(lia));lia)ltac:(lia) (conj P(eq_ind_r(fun a=>memory s a=Word len)L Len))Alloc Tab Out ltac:(lia)Fit Run Time)as(P2&L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
End Qafu.
Module Qafv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafq Qafr QaSC Qaff Qafj QS9 QbY QQ Qah Qaw Qaf QJ QG SiteTracker QaM QhI Qb6 QaA QaB Qdi QiR Qep QY QT QN Qan Qae Qad QfN Qii QcN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qafs Qaft Qafu Qafd Qafe Qcy QfX Qis Qe0 Qac Qah Qaw QU.
Theorem YdRM input ctxt s0 k en rows ret last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start YgG en ->reached YgG en YOs rows ->evaluate(YOs,rows)=(Some(panSem.Return ret),last) ->exists after hdr mark arr n,reached QG.entry_call start YOs rows/\ FLOOKUP(globals rows)Y0A=Some(ValWord arr) /\ evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YdQz,rows)=(None,after) /\ reached QG.entry_call start YMQ after/\Yn rows mark/\ Ya rows(strlit "nwd")(n2w n) /\ w2n YG<=w2n arr/\ n<=2^32/\w2n arr+16*n<=w2n mark/\YoT after arr mark n/\ (0<n ->YyM start hdr arr) /\YcO rows hdr/\w2n mark<=w2n Yy.
Proof.
intros D start Sites En Hit Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ En)as Ce.
destruct Qafr.withdrawals_spine as(Closed&Spine).
pose proof(YX0 _ _ Closed _ Spine en rows YOs Ce Hit eq_refl)as P.
destruct(YsJ _ _ _ _ _ P _ _ Run)as(fin&Whole&Same).
destruct(YdQx start en(proj1 M)En)as(h&bindings&rt&To&Act&Eq).
destruct(YdQu input ctxt s0 k h D To)as(base&si&pl&tx&count&Base&Cap0&Tab0&_).
assert(BaseEn:Yn en base)by(rewrite Eq;exact Base).
destruct(YdRK en fin rows base ret(path_mapped _ _ _ _ M En)BaseEn Cap0 Whole Hit)as(dst&array&Dest&Array&Dlow&Apart&End).
pose proof(YdRI _ _ _ _ _ P _ _(lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YdQz).
change(evaluate(Seq call YMQ,rows)=(Some(panSem.Return ret),last))in Run.
destruct(YaG call _ rows last ret eq_refl Run)as(mid&Called&_).
destruct(YbP _ _ _ _ _ Called Logic.I)as(vs&b&ls&sh&v&u&Args&Look&Body&_&Mid).
assert(Cr:code rows=Yi)by exact(YN _ _ Ce _ _ Hit).
assert(Entry:QJ.entry_call rows(strlit "build_mpt_indexed")YdQz(Yh guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(YkD _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_&&_)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex(l_seql call YMQ rows))as CallSite.
destruct(YdR9 input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity)Entry)as(hdr&mark&arr&n&out&A&Hp&Bound&Room&Values&Order&Low&Cap&Table).
assert(ArgVals:arr=array/\out=ValWord dst/\ Ya rows(strlit "nwd")(n2w n)).
{ unfold YdQz in A;cbn[OPT_MMAP eval]in A;rewrite Array,Dest in A.
unfold Ya;destruct(FLOOKUP(locals rows)(strlit "nwd"));[injection A;intros;subst;auto|discriminate]. }
destruct ArgVals as[-> [->Nwd]].
pose proof(reached_trans _ _ _ _ _ _ En Hit)as Rows.
assert(Site:reached QG.entry_call start call rows)by(eapply reached_child;[exact Rows|apply seq_left_run]).
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)(set_locals ls(dec_clock rows))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=One);exact Entry]. }
assert(B:b=Yh guestFn_build_mpt_indexed/\sh=One).
{ unfold lookup_code in Look;rewrite Cr,builder_decl in Look;destruct(_&&_)%bool;split;congruence. }
destruct B as[-> ->].
destruct(Yo1 rows _ _ _ _ _ _ _ _ _ Cr builder_decl Entry A)as(_&EqLs);subst ls.
destruct(Yfa start M(Yaa _ _ _ D)(Yfb _(proj1 M)Sites))as[Pr Sv].
assert(Front:w2n YG<=w2n array)by(destruct Tab0 as(bs&tab&_&_&Bot&Gap&Fit&_);lia).
exists mid,hdr,mark,array,n;split;[exact Rows|split;[exact Array|split;[exact Called|]]].
split;[eapply reached_child;[exact Rows|apply seq_right_run;exact Called]|].
split;[exact Hp|];split;[exact Nwd|];split;[exact Front|];split;[exact Bound|split;[exact Room|split;[|auto]]].
subst mid;unfold YoT;cbn[set_locals memory].
eapply(YdRL input ctxt s0 k _ u hdr dst 0 v mark array n D Enter Pr Sv).
- unfold Y7Q;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
- exact Order.
- auto.
- exists mark;exact(conj Hp(conj Low Cap)).
- exact Table.
- reflexivity.
- right;exact Apart.
- pose proof(w2n_lt Yy);lia.
- exact Body.
- lia.
Qed.
End Qafv.
Module Qafw.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QaB QQ Qbe Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSO QaSU QC4 QDf Qan Qdd QaY Qad QaIw.
Import list.
Import QaSa Qae QaSO QaSU QC4 QDf Qan Qdd QaY Qad QaIw.
Import QcB QaM ProtectedGlobal QTP QaA.
Import QaXQ QaSb QVE QaQ Qfe QgF.
Theorem YdRN {F}(s t:state 64 F)base hp n dst hdr:mapped s ->YMC s YSj YUX ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n dst+32<=dimword 64 ->Ycdd s base n(w2n hp) ->w2n YG<=w2n base ->evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s/\forall a,YceF hdr a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Fit Prefix Before E.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
Ltac param st:=unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(Yceg entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)Small Before Room ltac:(lia)Fit Prefix Run)as(G&W).
exact(conj G W).
Qed.
Theorem YdRO {F}(s t:state 64 F)dst ret:mapped s ->Yb5 s YcZ YcY YG ->Ya s(strlit "bh")dst ->w2n dst+32<=dimword 64 ->evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->FLOOKUP(locals s)(strlit "h")=Some ret/\forall a,w2n YG<=w2n a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M(St&Pad&As&Ap&Rs&Rp)Dst Fit E.
destruct(YaG(discard "keccak256" header_keccak_args)_ _ _ _ eq_refl E)as(u&Hash&End).
pose proof(Yil _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(YjY(strlit "pl")72)=Some(ValWord n)).
{ destruct(YbP _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&sh&rv&z&Args&_).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(YjY(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(YjY(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(YgT s _ _ V)as(w&Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n&Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[exact H|intros a Above Apart].
apply(Ybng s u(YjY(strlit "pl")64)(YjY(strlit "pl")72)(loc "bh")_ _ dst n(proj1 M)St Pad Dst Len As Ap ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt YG);lia)Fit Hash(Yjx a(memory s a))).
- unfold YzR,YiR,Yok;cbn[Yjx cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End Qafw.
Module Qafx.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Qan QcB QaQ Qaa QaS.
Import Parameters.
Import QoR QgM.
Import QaX QAT QY QaS Qan QQ QbX QaY QaT Qac.
Import SourceSemantics.
Import QaB.
Local Opaque guestAst Yi evaluate.
Import QAr Qpy QZH QLW Qak QgV QiR QaSs.
Definition after_request_encoding:=match YMQ with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qafw QaSb QaXQ QaXN QaXO QcB QfN Qhu Qaa.
Theorem YdRP {F}(start s t:state 64 F)mark arr nwd rh bh ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YMQ s ->YaJ(w2n mark)(globals s) ->w2n YG<=w2n arr ->w2n arr+16*nwd<=w2n mark ->Ya s(strlit "rh")rh ->Ya s(strlit "bh")bh ->w2n rh+32<=w2n arr ->w2n bh+32<=w2n arr ->YoT s arr mark nwd ->evaluate(YMQ,s)=(Some(panSem.Return ret),t) ->YoT t arr mark nwd.
Proof.
intros M0 Base At(base&Hp&Low&Limit)Front Room Rh Bh Rfit Bfit Values E.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(Ysj _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Enter&Call&X&Site&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ycf9 en z base val M Hp Limit Call)as(n&top&Bound& -> &Hz&Range&Pref&Keys&Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Pub.
pose proof(Ycov start u M0 Base Pub)as SG.
pose proof(Ycow start u M0 Base Pub)as Layout.
assert(R:Ya u(strlit "rh")rh)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Rh).
assert(B:Ya u(strlit "bh")bh)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bh).
destruct(YaG(discard "compute_requests_hash" header_request_args)header_final_keccak u fin ret eq_refl Tail)as(y&SHA&Kec).
destruct(YdRN u y base top n rh mark(path_mapped _ _ _ _ M0 Pub)SG Hz(proj2 Range)eq_refl R Bound Low(proj1 Range)ltac:(pose proof(w2n_lt arr);lia)Pref ltac:(lia)SHA)as(G&Wsha).
assert(By:Ya y(strlit "bh")bh)by(unfold Ya;rewrite(Yil _ _ _ _ SHA);exact B).
assert(Ly:Yb5 y YcZ YcY YG)by(unfold Yb5;rewrite G;exact Layout).
destruct(YdRO y fin bh ret(YI _ _ _ _ SHA(path_mapped _ _ _ _ M0 Pub))Ly By ltac:(pose proof(w2n_lt arr);lia)Kec)as(_&Wkeccak).
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory fin a=memory s a).
{ intros a Lo Hi;rewrite Wkeccak by(try right;lia);rewrite Wsha by(first[split;lia|right;lia]);apply Older;lia. }
change(YoT fin arr mark nwd).
intros j J;destruct(Values j J)as(ptr&len&P&L&Rest).
exists ptr,len;split;[rewrite Same;try exact P|split;[rewrite Same;try exact L|exact Rest]];unfold Ynm;rewrite Yq by(pose proof(w2n_lt mark);lia);lia.
Qed.
End Qafx.
Module Qafy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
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
Import QaM Qwt Qav Qlc Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav QY Qae Qad.
Import alignment.
Import QaS Qqp Qfd.
Import QaO3 QaM Qh7 QhZ Qep Qac QhI QaSp Qafr QdC Qfm Qdc QaSC QU.
Import Qaft QaXS Qc0 QeS Qafs SiteTracker.
Local Definition at_count(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example digest_count_path which:prefix_target at_count[Ycp2 which] (Ycp4 which)=Some Yyu/\ YFd(Ycp4 which)=true/\ forallb(YaD at_count Qdc.writer_family)(functions guestAst)=true/\ returned_tail Qafr.YdRE Yyu=Some YOs/\ checked_spine Qafr.YdRE Qafr.YdRF Yyu=true/\ keeps_local(Ycp2 which)Yyu&&nobind(Ycp2 which)Yyu=true/\ keeps_local(strlit "wr")Yyu&&nobind(strlit "wr")Yyu=true.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.
Theorem YdRQ {F} which(s t rows:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(YgG,s)=(Some(panSem.Return ret),t) ->reached YgG s YOs rows ->exists dst arr,Ya rows(Ycp2 which)dst/\ FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\ w2n hdr<=w2n dst/\ w2n dst+32<=w2n arr/\ w2n arr<=w2n Yy.
Proof.
intros M H Cap Run Hit;destruct(digest_steps which)as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb9Y _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached YgG s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaJ(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(Yom YgG s(w2n hdr) (proj1 M)_(Ycp3 which)Closed Marks Pure _ _ entry At ltac:(destruct which;reflexivity)).
- intros q y args Visit Here;pose proof(YaR _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcUr s entry z YgG(Ycp2 which) (Ycp4 which)32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&Globals&Room&Limit&Tail).
destruct(digest_count_path which)as(WP&Flow&Obs&RP&Sp0&Keep&KeepWr).
destruct(checked_prefix _ _ _ _ WP(Ycp4 which)bound bound fin ret(reached_root _ _)Tail)as(post&last&Path&Slots&E).
assert(W:Ya post(Ycp2 which)dst)by(unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;destruct which;reflexivity).
set(next:=Yac dst(n2w 32)).
assert(Hp:Yn bound next)by(unfold Yn;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(Yqf at_count(Ycp4 which)bound post Yyu(w2n next)Obs(proj1 Mb)Flow(ex_intro _ next(conj Hp(conj(N.le_refl _)Limit)))Path eq_refl)as HpPost.
destruct Qafr.withdrawals_spine as(Cl&Sp).
assert(Unique:forall u,reached Yyu post YOs u ->u=rows).
{ intros u Pub;apply(YcdA _ _ Cl YgG s u rows YOs Sp(proj1 M)eq_refl); [exact(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Pub))|exact Hit]. }
destruct(YdRH _ _ _ RP _ post post last ret(reached_root _ _)E)as(again&fin2&Pub&_).
pose proof(YX0 _ _ Cl Yyu Sp0 post again YOs(proj1(path_mapped _ _ _ _ Mb Path))Pub eq_refl)as P.
pose proof(YdRI _ _ _ _ _ P _ _(lr0 _ _))as Lex.
pose proof(YjI _ _ _ _ _ Keep Lex)as KeyEq.
pose proof(YjI _ _ _ _ _ KeepWr Lex)as WrEq.
pose proof(Unique again Pub)as U1;subst again.
destruct(YdRK s t rows hdr ret M H Cap Run Hit)as(wd&arr&Wr&Arr&Dlow&Apart&End).
assert(Wpost:Ya post(strlit "wr")wd)by(unfold Ya in*;rewrite<-WrEq;exact Wr).
destruct(Ycf6 post last next wd ret(path_mapped _ _ _ _ Mb Path)HpPost Wpost E)as(arr2&top&count&u&end_&Pub2&_&_&Arr2&_&_&_&Fits&_).
pose proof(Unique u Pub2)as U2;subst u;rewrite Arr in Arr2;injection Arr2 as<-.
exists dst,arr;split;[unfold Ya;rewrite KeyEq;exact W|split;[exact Arr|unfold next in*;lia]].
Qed.
End Qafy.
Module Qafz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafr QaSC Qaff Qafj QS9 QbY Qaf QJ QG SiteTracker QaM QhI Qb6 QaA Qdi QiR Qep QT QN Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qafs Qe0 QU QaS Qgn.
Definition YdRR {F}(start en fin:state 64 F)(n:N):=exists si pl(hdr:word 64),Ya en(strlit "si")si/\memory en si=Word pl/\memory en(pl+n2w 56)%w=Word(n2w n) /\ w2n YG<=w2n(pl+n2w 56)%w/\w2n(pl+n2w 56)%w+8<=w2n hdr/\Yis start(pl+n2w 56)%w/\ YaJ(w2n hdr)(globals fin) /\memory fin(pl+n2w 56)%w=Word(n2w n).
Theorem YdRS input ctxt s0 k en fin ret rows after n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start YgG en ->reached YgG en YOs rows ->evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YdQz,rows)=(None,after) ->Ya rows(strlit "nwd")(n2w n) ->YdRR start en fin n.
Proof.
intros D start Sites En Hit Whole Called Num.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ En)as Ce.
destruct Qafr.withdrawals_spine as(Closed&Spine).
pose proof(YX0 _ _ Closed _ Spine en rows YOs Ce Hit eq_refl)as P.
pose proof(YdRI _ _ _ _ _ P _ _(lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YdQz).
destruct(YbP _ _ _ _ _ Called Logic.I)as(vs&b&ls&sh&v&u&Args&Look&Body&_&Mid).
assert(Cr:code rows=Yi)by exact(YN _ _ Ce _ _ Hit).
assert(Entry:QJ.entry_call rows(strlit "build_mpt_indexed")YdQz(Yh guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(YkD _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_&&_)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex(l_seql call YMQ rows))as CallSite.
destruct(YdR8 input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity)Entry)as[(si&pl&count&hdr&Si&Obj&Original&Nwd&_&Front&Room&Digit&Kept)_].
unfold Ya in Num,Nwd;rewrite Num in Nwd;injection Nwd as<-.
exists si,pl,hdr;exact(conj Si(conj Obj(conj Original(conj Front(conj Room(conj Digit(Kept ret fin Whole))))))).
Qed.
End Qafz.
Module Qag0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafq Qafr QaSC Qaff QbY QQ Qah Qaw Qaf QJ QG SiteTracker QaM QhI Qb6 QiR Qep QT QN Qan Qae Qad QfN Qii QcN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qafe QfX Qe0 Qac Qah Qaw QU Qafv Qafx Qafy QdC Qdc QaS QaY Qcw QgP Qag Qfm Qaj Qav Qafd.
Local Definition YdRT(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_execution_requests")|_=>false end.
Local Example withdrawals_heap_returns:forallb(YaD YdRT Qdc.writer_family)(functions guestAst)=true/\ YFd YOs=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qafz.
Theorem YdRU input ctxt s0 k en fin ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start YgG en ->evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->exists rows arr n hdr mark,reached YgG en YOs rows/\ FLOOKUP(globals rows)Y0A=Some(ValWord arr) /\ Ya rows(strlit "nwd")(n2w n) /\n<=2^32/\w2n YG<=w2n arr/\ w2n arr+16*n<=w2n mark/\w2n mark<=w2n Yy/\ (0<n ->YyM start hdr arr) /\YcO rows hdr/\(exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\YaJ(w2n mark)(globals fin) /\(YoT fin arr mark n/\ YdRR start en fin n).
Proof.
intros D start Sites En Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M En)as Me.
destruct(YdRH _ _ _ Qafr.withdrawals_on_return _ en en fin ret(reached_root _ _)Run)as(rows&last&Hit&E).
destruct(YdRM input ctxt s0 k en rows ret last D Sites En Hit E)as(after&hdr&mark&arr&n&Rows&Addr&Called&After&Hp&Num&Front&Bound&Room&Values&Order&Table&Cap).
destruct Qafr.withdrawals_spine as(Closed&Spine).
pose proof(YX0 _ _ Closed _ Spine en rows YOs(proj1 Me)Hit eq_refl)as P.
destruct(YsJ _ _ _ _ _ P _ _ E)as(z&Whole&Same);rewrite Run in Whole;injection Whole as<-.
unfold Yx in Same;injection Same as Mem G.
destruct(YdQx start en(proj1 M)En)as(h&bindings&rt&To&Act&Eq).
destruct(YdQu input ctxt s0 k h D To)as(base&si&pl&tx&count&Base&Cap0&Tab0&_).
assert(BaseEn:Yn en base)by(rewrite Eq;exact Base).
destruct(YdRQ true en fin rows base ret Me BaseEn Cap0 Run Hit)as(rh&arr1&R&A1&RhBase&Rlow&_).
destruct(YdRQ false en fin rows base ret Me BaseEn Cap0 Run Hit)as(bh&arr2&B&A2&_&Blow&_).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr))in Addr;rewrite Addr in A1,A2;injection A1 as<-;injection A2 as<-.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YdQz)in*.
assert(FinHeap:YaJ(w2n mark)(globals fin)).
{ rewrite G;eapply(Yie YOs rows last(w2n mark)ret(YN _ _(proj1 Me)_ _ Hit));[reflexivity|reflexivity|reflexivity|exists mark;exact(conj Hp(conj(N.le_refl _)Cap))|exact E]. }
change(evaluate(Seq call YMQ,rows)=(Some(panSem.Return ret),last))in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Called in E.
assert(Visit:reached YOs rows YMQ after)by(eapply reached_child;[apply reached_root|eapply seq_right_run;exact Called]).
destruct withdrawals_heap_returns as(Obs&Flow).
pose proof(Yqf YdRT YOs rows after YMQ(w2n mark)Obs(YN _ _(proj1 Me)_ _ Hit)Flow(ex_intro _ mark(conj Hp(conj(N.le_refl _)Cap)))Visit eq_refl)as Floor.
assert(Local:locals after=locals rows)by exact(Yil _ _ _ _ Called).
assert(Rh:Ya after(strlit "rh")rh)by(unfold Ya;rewrite Local;exact R).
assert(Bh:Ya after(strlit "bh")bh)by(unfold Ya;rewrite Local;exact B).
assert(Bs:exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr).
{ destruct Tab0 as(bs&tab&B0&_&_&Gap&Fit&_).
exists bs;split;[|lia].
rewrite(Yao _ _(proj1 block_pointer_after_init)(YgG,en)(proj1 Me)eq_refl _ _ Run).
rewrite Eq;exact B0. }
exists rows,arr,n,hdr,mark;split;[exact Hit|split;[exact Addr|split;[exact Num|split;[exact Bound|split;[exact Front|split;[exact Room|split;[exact Cap|split;[exact Order|split;[exact Table|split;[exact Bs|];split;[exact FinHeap|]]]]]]]]]].
split.
2:{ exact(YdRS input ctxt s0 k en fin ret rows after n D Sites En Hit Run Called Num). }
unfold YoT;rewrite Mem;exact(YdRP start after last mark arr n rh bh ret M(Yaa _ _ _ D)After Floor Front Room Rh Bh Rlow Blow Values E).
Qed.
End Qag0.
Module Qag1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QgW Qhy QbN QaX QG.
Import SourceSemantics.
Import QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbs.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeV QhL QaX Q71.
Local Definition YdRV(p:prog 64):=match p with Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example outside_constructor:forallb(YaD YdRV YY7)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdRW(ds:list lexical_edge)(from target:prog 64):=forall F(s sys:state 64 F),code s=Yi ->reached from s YpB sys ->exists t,follows_route ds from s target t/\reached target t YpB sys.
Lemma YdRX ds a b target:YdRV(Seq a b)=false ->excludes_site YdRV YY7 a=true ->YdRW ds b target ->YdRW(seq_second::ds)(Seq a b)target.
Proof.
intros Off Ex Next F s sys C R;destruct(Ya3 _ _ _ _ R)as[(Eq&_)|(q&t&Edge&Tail)].
{ assert(M:YdRV YpB=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(YaR _ _ outside_constructor _ _ _ _ C Ex Tail);discriminate|].
destruct(Next F _ sys(YfE _ _ _ _ C Edge)Tail)as(last&Path&Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma YdRY ds key sh f args q target:YY7 f=true ->YdRW ds q target ->YdRW(binding_tail::ds)(DecCall key sh f args q)target.
Proof.
intros Allowed Next F s sys C R;destruct(Ya3 _ _ _ _ R)as[(Eq&_)|(cmd&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ outside_constructor _ _ _ _ _ _ C E Allowed)as No end.
pose proof(YaR _ _ outside_constructor _ _ _ _(YfE _ _ _ _ C Edge)No Tail);discriminate.
- destruct(Next F _ sys(YfE _ _ _ _ C Edge)Tail)as(last&Path&Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma YdRZ p:YdRW[]p p.
Proof. intros F s sys C R;exists s;split;[split;reflexivity|exact R]. Qed.
Theorem YdRa:YdRW Ycqg YqJ YsF.
Proof. unfold Ycqg;repeat first[apply YdRZ|apply YdRX;[reflexivity|vm_compute;reflexivity|]|apply YdRY;[reflexivity|]]. Qed.
Theorem YdRb:YdRW Ycqd YsF Yn2.
Proof. unfold Ycqd;repeat first[apply YdRZ|apply YdRX;[reflexivity|vm_compute;reflexivity|]|apply YdRY;[reflexivity|]]. Qed.
End Qag1.
Module Qag2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad QN QT QU QQ Qac QG QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaI QaP.
Open Scope N_scope.
Import QbN QaQ QaS Qad QaB QcA QeT QaM Qaj QaX QU Qda Qa4 QaY Q71 QaXl QcB QaXk Qiw Qac.
Import extra.
Import QY ProtectedGlobal Qan QhL QaXm Qai QCl QaI.
Import Qag1 QaB.
Theorem YdRc {F}(start s sys:state 64 F)(hdr:word 64)lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YqJ s ->reached YqJ s YpB sys ->YaJ(w2n hdr)(globals s) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->exists t,reached QG.entry_call start YsF t/\reached YqJ s YsF t/\reached YsF t YpB sys/\ YZ t/\YaJ(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) .
Proof.
intros M Base At Sys(floor&Ptr&Low&Cap)Prior Saved Cut.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YdRa F s sys(proj1 Ms)Sys)as(t&Path&End).
assert(To:reached YqJ s YsF t).
{ destruct Path as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&q5&t5&_&E5&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(Ycqo start s lower M Base Prior Saved At ltac:(pose proof(Yas _ _ _ _ Sys);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
pose proof(Ycqn start s M Base At)as Scratch.
destruct allocated_hash_route as(U&Slot&Check&Pure).
pose proof(YnB _ _ _ _(strlit "si")s t U eq_refl(proj1 Ms)Path)as Si.
destruct Path as(q&b& [= <-] &Al&q2&u& [= <-] &Ha&Steps).
destruct(Ymq[seq_second;binding_tail;seq_second;seq_second]Ycqi _ _ _ _ _ YsF s b U(proj1 Ms)Al)as(pc&ls&rt&ret&mid& (vs&Args&L&_) &Run& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ms)in L.
destruct(YAE _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in*end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YI _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:Yb5 b YcZ YcY YG).
{ destruct Scratch as(S&Pa&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid); [rewrite(Qa4.YbM(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S|rewrite(Qa4.YbM(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yac hp(n2w 32))in*;change(w2n hp+32<=w2n next)in Fit.
destruct(Ycqf b u(loc "hdr")(loc "bh")next fp sp YcZ YcY YG hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu&Su&W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]Ycqi Ycqh YsF)by(exact(proj2(proj2 U))).
pose proof(YI _ _ _ _ Hash Mb)as Mu.
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_&Prefix&Mg).
assert(Same:Yx t=Yx u)by(rewrite<-Mg;exact(YgH _ YcqZ _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
exists t;split;[exact(reached_trans _ _ _ _ _ _ At To)|split;[exact To|split;[exact End|split]]].
- exists next,fp,sp;split;[unfold YaH;rewrite Gt;exact Pu|exact Om].
- split.
+exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]].
+exact(conj Si Keep).
Qed.
End Qag2.
Module Qag3.
Import Qan QbN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QQ Qac QG QJ Qak Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QbN Qb6 QaQ QaS QaB QcA QeT QaM Qaj Qdb QaX Q71 QaXk Qac.
Import extra.
Import QY ProtectedGlobal.
Import Qag1 QhL Qbs Qag2 QaB Qhp.
Theorem YdRd {F}(start b sys:state 64 F)(hdr:word 64):mapped start ->reached QG.entry_call start YsF b ->reached YsF b YpB sys ->YZ b ->YaJ(w2n hdr)(globals b) ->exists s,reached QG.entry_call start Yn2 s/\reached YsF b Yn2 s/\reached Yn2 s YpB sys/\ YZ s/\YaJ(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) .
Proof.
intros M V Sys(hp&fp&sp&Ptr&Order) (floor&Hp&Low&High);rewrite(proj1 Ptr)in Hp;injection Hp as<-.
pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct(YdRb F b sys(proj1 Mb)Sys)as(s&Steps&End).
assert(To:reached YsF b Yn2 s).
{ destruct Steps as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct count_validation_path as(_&U&Slot&Spine&Pure).
pose proof(YnB _ _ _ _(strlit "si")b s U eq_refl(proj1 Mb)Steps)as Si.
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Ymq[seq_second;seq_second;seq_second] (Ylo "validate_header")_ _ _ _ _ Yn2 b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yal b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Init:YcqS entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(Ycqa entry entry mid hp fp sp _ Init Run Logic.I)as(_&fin&Pf&Ofn&Gr&Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YI _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (Ylo "validate_header")Ycqe Yn2)by(exact(proj2 U)).
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yx s=Yx mid)by(rewrite<-Mg;exact(YgH no_reads Yh3 _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists s;split;[exact(reached_trans _ _ _ _ _ _ V To)|split;[exact To|split;[exact End|split]]].
- exists fin,fp,sp;split;[unfold YaH;rewrite Gl;exact Pf|exact Ofn].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[exact Si|intros;rewrite Mem;apply Cells;lia].
Qed.
Import Qcy Qb6.
Import Qai.
Theorem YdRe {F}(start resumed before:state 64 F)(floor:word 64)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock before ->reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed YpB before ->YaJ(w2n floor)(globals resumed) ->exists v,reached QG.entry_call start Yn2 v/\reached constructor_tail resumed Yn2 v/\reached Yn2 v YpB before/\ YZ v/\YaJ(w2n floor)(globals v) /\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Pr Sv Cut At Path Heap.
change(reached(Seq Skip YqJ)resumed YpB before)in Path.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(? & ? &Impossible&_)];[discriminate Bad|inversion Impossible].
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
assert(S:reached QG.entry_call start YqJ resumed)by(eapply reached_child;[exact At|exact Edge]).
destruct(YdRc start resumed before floor lower M Base S Tail Heap Pr Sv Cut)as(b&V&ToB&Next&A&H&_&W).
destruct(YdRd start b before floor M V Next A H)as(v&Valid&ToV&Path' &Av&Hv&_&W').
assert(From:reached constructor_tail resumed YqJ resumed)by(eapply reached_child;[apply reached_root|exact Edge]).
exists v;split;[exact Valid|];split;[exact(reached_trans _ _ _ _ _ _ From(reached_trans _ _ _ _ _ _ ToB ToV))|split;[exact Path'|split;[exact Av|split;[exact Hv|]]]].
intros a L U;rewrite W',W by assumption;reflexivity.
Qed.
Theorem YdRf {F}(start resumed before:state 64 F)(floor:word 64):mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed YpB before ->YaJ(w2n floor)(globals resumed) ->exists v,reached QG.entry_call start Yn2 v/\reached constructor_tail resumed Yn2 v/\reached Yn2 v YpB before/\ YZ v/\YaJ(w2n floor)(globals v) /\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Sites At Path Heap.
destruct(Yfa start M Base(Yfb _(proj1 M)Sites))as[Prior Saved].
exact(YdRe start resumed before floor 0 M Base Prior Saved(N.le_0_l _)At Path Heap).
Qed.
End Qag3.
Module Qag4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QaA Qak QQ Qdi QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qbs Qac Qak QhI Qan Qar Qjn QcY QiO QaA Qag1 QaB QaYE QeI.
Theorem YdRg input ctxt s0 k v before floor low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yn2 v ->reached Yn2 v YpB before ->YZ v ->YaJ(w2n(floor:word 64))(globals v) -> (exists ws,FLOOKUP(globals v)Yiu=Some(ValWord ws) /\w2n ws+640<=low) ->exists env,reached QG.entry_call start Ypi env/\reached Ypi env YpB before/\ YaJ(w2n floor)(globals env) /\ forall a,low<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n floor ->memory env a=memory v a.
Proof.
intros D start Visit Next(hp&fp&sp&P&O) (top&Hp&Low&High) (ws&W&Region).
rewrite(proj1 P)in Hp;injection Hp as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YcrW start v M(Yaa _ _ _ D)Visit)as Sc.
change(reached(Seq YKf Ypi)v YpB before)in Next.
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaR _ _ Qag1.outside_constructor YKf _ _ before(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YKf,v)=(None,_) |- _=>pose proof E as Normal;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YyA,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock v))in*.
assert(At:reached QG.entry_call start YyA en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Normal)]]. }
destruct(YcrS en mid floor ws hp fp sp rv Ms P O Low Sc(YctT start en ws M At W)Body)as(H&Keep).
eexists;split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|split;[exact H|]]].
intros a A S U;apply Keep;lia.
Qed.
Theorem YdRh input ctxt s0 k v before floor low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yn2 v ->reached Yn2 v YpB before ->YZ v ->YaJ(w2n(floor:word 64))(globals v) -> (exists bs,FLOOKUP(globals v)(strlit "bs")=Some(ValWord bs) /\w2n bs<=low) ->exists env,reached QG.entry_call start Ypi env/\reached Ypi env YpB before/\ YaJ(w2n floor)(globals env) /\ forall a,low<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n floor ->memory env a=memory v a.
Proof.
intros D start Visit Next Arenas Floor(bs&B&Low).
destruct(YcrP input ctxt s0 k v D Visit)as(bb&ws&Bs&W&Room).
rewrite B in Bs;injection Bs as<-.
eapply(YdRg input ctxt s0 k v before floor low D Visit Next Arenas Floor).
exists ws;split;[exact W|lia].
Qed.
End Qag4.
Module Qag5.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qa6 QQ Qbw QbN QaX QG.
Import SourceSemantics.
Import Qac QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbs Qac QhI QaI Qi7 QiC Qbl QcA QeT Qbw Qc6 Qag1 Qa6 Qiz QaB Qcy Qb6.
Local Example outside_execute_call:forallb(YaD Qag1.YdRV YdE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdRi {F}(s t:state 64 F):code s=Yi ->reached YAn s YpB t ->s=t.
Proof.
intros C At;destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya3 _ _ _ _ Tail)as[(_&Eq)|(child&child_state&E&Rest)];[congruence|].
inversion E;subst.
match goal with A:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ outside_execute_call _ _ _ _ _ _ C A eq_refl)as No end.
pose proof(YaR _ _ outside_execute_call _ _ _ _(YfE _ _ _ _ C E)No Rest)as Bad;discriminate Bad.
- pose proof(YaR _ _ outside_execute_call YavI u YpB t(YfE _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
Local Lemma YdRj:YdRW Ycpr Ypi YAn.
Proof. unfold Ycpr;repeat first[apply YdRZ|apply YdRX;[reflexivity|vm_compute;reflexivity|]]. Qed.
Import Qai.
Theorem YdRk {F}(start s before:state 64 F)(floor:word 64)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock before ->reached QG.entry_call start Ypi s ->reached Ypi s YpB before ->YaJ(w2n floor)(globals s) ->YaJ(w2n floor)(globals before) /\ forall a,w2n a+8<=w2n floor ->memory before a=memory s a.
Proof.
intros M Base Prior Saved Cut Site Next(ptr&Ptr&Low&High).
pose proof(Yas _ _ _ _ Next)as Time.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YctX start s lower M Base Prior Saved Site ltac:(lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YdRj _ s before(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdD _ _ _ _ _ Path)as At.
pose proof(YdRi t before(YN _ _(proj1 Ms)_ _ At)Rest)as ->.
destruct execute_from_setup as(_&U&Ch&_).
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg).
split.
- rewrite<-(f_equal snd Mg:globals last=globals before);refine(Yqo _(Yts _)_(YbJo _) (before_mark(Ylo "execute_block")Ypi)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))].
- intros a Bound;rewrite<-(f_equal fst Mg:memory last=memory before);apply(Ycpl s last hp fp sp Ms P O Run);lia.
Qed.
Theorem YdRl {F}(start s before:state 64 F)(floor:word 64):mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start Ypi s ->reached Ypi s YpB before ->YaJ(w2n floor)(globals s) ->YaJ(w2n floor)(globals before) /\ forall a,w2n a+8<=w2n floor ->memory before a=memory s a.
Proof.
intros M Base Sites Site Next H.
destruct(Yfa start M Base(Yfb _(proj1 M)Sites))as[Prior Saved].
exact(YdRk start s before floor 0 M Base Prior Saved(N.le_0_l _)Site Next H).
Qed.
End Qag5.
Module Qag6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import SourceSemantics.
Import QaB Qag3 Qag4 Qag5 QQ QG QJ Qb6 Qhp Qan QaS Qah Qaw Qgn QaZL Qmf QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdRm input ctxt s0 k resumed before(floor slot:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed YpB before ->Yis start slot ->w2n YG<=w2n slot ->w2n slot+8<=w2n floor ->YaJ(w2n floor)(globals resumed) ->memory before slot=memory resumed slot.
Proof.
intros D start Sites At Path Digit Front Fit Heap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YdRf start resumed before floor M Base Sites At Path Heap)as(v&Root&_&Next&Arenas&Floor&Earlier).
destruct(YcxD start v Yn2 M Base(YHD _ _ D)eq_refl Root)as(ws&HpW&W).
destruct(YdRg input ctxt s0 k v before floor(w2n slot)D Root Next Arenas Floor(ex_intro _ ws(conj W(Digit ws HpW))))as(env&E&Rest&Ae&Words).
destruct(YdRl start env before floor M Base Sites E Rest Ae)as(_&End).
rewrite(End slot Fit),(Words slot(N.le_refl _)Front Fit);apply Earlier;assumption.
Qed.
End Qag6.
Module Qag7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf QG Qg1 QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX QaZI.
Import SourceSemantics.
Import QaXJ Qan Qah Qafd QaZ3 Qaa Qgn Qd4.
Lemma YdRn input ctxt s0 k h si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yy7 h ->Ya h(strlit "si")si ->memory h si=Word pl ->w2n YG<=w2n si/\ w2n si+96<=w2n pl/\Yis start si/\ (forall x,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord x) ->w2n x+16<=w2n si).
Proof.
intros D start Site Si Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeX _ _ _ _ _ _(proj1 header_scan_checked)C Site)as(st&Reach&Route).
destruct(Ycoe input ctxt s0 k st D Reach)as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&Mem&G&_&_&Loc).
unfold Ya in Si,Si0;rewrite Loc,Si0 in Si;injection Si as<-.
rewrite Mem,Obj0 in Obj;injection Obj as<-.
destruct(Ycwc input ctxt s0 k st D Reach)as(si' &p' &fin' &bs&Digit&S&P&O&Bot&W&Top& (hp&Hp&Floor&Limit) & (rows&cnt&R&N&_&Small) &_).
unfold Ya in S,P;rewrite Si0 in S;injection S as<-;rewrite Obj0 in O;injection O as<-.
split;[lia|split;[exact W|split;[exact Digit|]]].
intros x X;unfold start in X;rewrite Key in X;injection X as<-;lia.
Qed.
Import QaZH Qep QaS QQ Qac Qaw Qafd Qafe Qe0 Qcw Qb6 Qcy QU.
Import extra.
Theorem YdRo input ctxt s0 k en fin ret si0 pl0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start YgG en ->Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->exists(hdr:word 64),Yis start si0/\w2n YG<=w2n si0/\w2n si0+16<=w2n hdr/\ YaJ(w2n hdr)(globals fin) /\memory fin si0=Word pl0.
Proof.
intros D start Sites At Input Payload Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdQx start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdQu input ctxt s0 k h D To)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo1 h _ _ _ _ _ _ _ _[ValWord si] (YN _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as<-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as<-.
destruct(YdRn input ctxt s0 k h si pl D To Si Obj)as(Front&Gap&Digit&Keys).
destruct(Yfa start M(Yaa _ _ _ D)(Yfb _(proj1 M)Sites))as[Prior Saved].
exists hdr;split;[exact Digit|split;[exact Front|split;[lia|split]]].
- eapply YcpA;[exact(proj1 Me)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact Run].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(Ycx4 input ctxt s0 k _ fin hdr si pl arr n ret 0 si pl other D At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values(conj Obj Other)Front ltac:(lia) (or_intror Keys)Prior Saved Run(N.le_0_l _))).
Qed.
Import Qaft QaSC Qafg Qafq.
Theorem YdRp input ctxt s0 k en fin ret rows si0 pl0 arr0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgG en ->Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->reached YgG en YOs rows ->FLOOKUP(globals rows)Y0A=Some(ValWord arr0) ->w2n(pl0+n2w 56)%w+8<=w2n arr0.
Proof.
intros D start At Input Payload Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdQx start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdQu input ctxt s0 k h D To)as(hdr&si&pl&tx&n&Ptr&Cap&Table&Si&Obj&Low&Room&_).
destruct(YdR2 input ctxt s0 k h hdr si pl D To Ptr Si Obj)as(wr&count&_&_&_&Fit&_).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo1 h _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as<-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as<-.
destruct(YdRK _ fin rows hdr ret Me Ptr Cap Run Hit)as(dst&a&_&Published&Before&Apart&_).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr0))in Array;rewrite Array in Published;injection Published as<-.
rewrite Yq in Fit by(pose proof(w2n_lt hdr);lia).
rewrite Yq by(pose proof(w2n_lt hdr);lia);lia.
Qed.
End Qag7.
Module Qag8.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qbd QaZI QaW Qg1 QN QG QaB Qav Qak Qep Qaf Qhp Qbs.
Import extra.
Import Qafr Qe0.
Theorem YdRq {F}(start caller:state 64 F):code start=Yi ->reached QG.entry_call start YpB caller ->exists h en ret fin,reached QG.entry_call start Yy7 h/\ reached QG.entry_call start YgG en/\ evaluate(YgG,en)=(Some(panSem.Return ret),fin) /\ reached QG.entry_call start constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin)) /\ reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))YpB caller/\ FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals h)(strlit "si").
Proof.
intros C At. destruct Qafr.header_before_execute as(Unique&Closed&Good&Bad&Outside&Safe).
destruct(Yfu _ _ _ Closed _ _ _ _ C Good Bad At)as(q&h&Mark&H&Path).
pose proof(Yc7 Ycx6 _ _ _ _ C H Mark)as Member.
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(YN _ _ C _ _ H)as Ch.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h YpB caller)in Path.
destruct(Ya3 _ _ _ _ Path)as[(BadEq&_)|(q&b&Edge&Tail)];[discriminate BadEq|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Ch Fn L)as ->end.
pose proof(YaR _ _ Outside YgG(set_locals ls(dec_clock h))YpB caller Ch Safe Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Ch Fn L)as ->end.
do 4 eexists;split;[exact H|split;[eapply reached_child;[exact H|eapply bound_run;exact Origin]|split;[eassumption|split;[eapply reached_child;[exact H|exact Edge]|split;[exact Tail|]]]]].
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals h)(strlit "si"))as[value|]eqn:Si;[injection Args as<-|discriminate].
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[value])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo1 h _ _ _ _ _ _ _ _ _ Ch Fn Origin A)as(_& ->);reflexivity.
Qed.
Import Qda QU QbY.
Lemma YdRr {F}(s block:state 64 F)si:code s=Yi ->child_run YpB s Yjs block ->Ya s(strlit "si")si ->Ya block(strlit "si")si.
Proof.
intros C Edge Si;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&Look&Tick)end.
change(OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[hdr|]eqn:H;[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yjs,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some[ValWord si;hdr])by(cbn[OPT_MMAP eval loc];rewrite Si,H;reflexivity).
destruct(Yo1 _ _ _ _ _ _ _ _ _ _ C Fn Origin A)as(_& ->);reflexivity.
Qed.
End Qag8.
Module Qag9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qiz Qag1 QbN Qbs Qe0 Qag5 QeV QJ Qav QaB Qc0 Qhp QN QT QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition YdRs(p:prog 64):=forall F(s caller:state 64 F),code s=Yi ->reached p s YpB caller ->FLOOKUP(locals caller)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Local Lemma YdRt p q:excludes_site Qag1.YdRV YY7 p=true ->keeps_local(strlit "si")p=true ->YdRs q ->YdRs(Seq p q).
Proof.
intros Ex Frame Next F s caller C R.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst.
- pose proof(YaR _ _ Qag1.outside_constructor _ _ _ _ C Ex Tail)as Bad;discriminate Bad.
- match goal with W:evaluate(p,s)=(None,_) |- _=>rewrite(Next F _ caller(YfE _ _ _ _ C E)Tail);exact(YeO _(p,s)Frame _ _ W(or_introl eq_refl))end.
Qed.
Local Lemma YdRu key sh f args q:YY7 f=true ->key<>strlit "si" ->YdRs q ->YdRs(DecCall key sh f args q).
Proof.
intros Allowed Ne Next F s caller C R.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst.
- match goal with Call:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ Qag1.outside_constructor _ _ _ _ _ _ C Call Allowed)as No end.
pose proof(YaR _ _ Qag1.outside_constructor _ _ _ _(YfE _ _ _ _ C E)No Tail)as Bad;discriminate Bad.
- rewrite(Next F _ caller(YfE _ _ _ _ C E)Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Lemma input_decl key sh exp q:key<>strlit "si" ->YdRs q ->YdRs(Dec key sh exp q).
Proof.
intros Ne Next F s caller C R.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst;rewrite(Next F _ caller(YfE _ _ _ _ C E)Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem YdRv:YdRs constructor_tail.
Proof.
assert(Stop:YdRs YAn)by(intros F s caller C Path;rewrite(YdRi s caller C Path);reflexivity).
repeat first[exact Stop|apply YdRt;[vm_compute;reflexivity|vm_compute;reflexivity|]|apply YdRu;[vm_compute;reflexivity|discriminate|]|apply input_decl;[discriminate|]].
Qed.
End Qag9.
Module QagA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad QN QT QU QQ QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import QcT Qav QbY Qdk QaB QaX QaXX Qafr Qag0 QG Qb6 Qii QfN QcN QaS Qan Qaf Qhp QY Qah Qep QaSC Qafq.
Import SourceSemantics.
Import Qag6 Qag7 Qag8 Qag9.
Lemma YdRw {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yjs en ->exists u,reached QG.entry_call start YpB u/\child_run YpB u Yjs en.
Proof.
intros M Site;destruct execute_entry_origins as(Decl&Parents&Calls).
destruct(Ygm Ycpm Ymx Ycpn Decl Parents QG.entry_call start en Yjs(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&At&Edge& [Impossible|(f&args&ls&rt&Name&Actual& (vs&A&L&_) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(YaR Ycpo(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(Ycpp p args Actual Good)as(-> & ->).
exists u;exact(conj At Edge).
Qed.
Theorem YdRx input ctxt s0 k block site caller:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start Yjs block ->reached Yjs block site caller ->exists resumed before rows arr n hdr mark,reached QG.entry_call start constructor_tail resumed/\ reached constructor_tail resumed YpB before/\ reached YpB before site caller/\ FLOOKUP(globals caller)Y0A=Some(ValWord arr) /\ Ya rows(strlit "nwd")(n2w n) /\n<=2^32/\w2n YG<=w2n arr/\ w2n arr+16*n<=w2n mark/\w2n mark<=w2n Yy/\ reached QG.entry_call start YOs rows/\(0<n ->YyM start hdr arr) /\ YcO rows hdr/\(exists bs,FLOOKUP(globals resumed)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\YaJ(w2n mark)(globals resumed) /\YoT resumed arr mark n/\ child_run YpB before Yjs block/\ (exists en si pl,reached QG.entry_call start YgG en/\Ya en(strlit "si")si/\ memory en si=Word pl/\memory en(pl+n2w 56)%w=Word(n2w n) /\memory before(pl+n2w 56)%w=Word(n2w n) /\Ya block(strlit "si")si/\memory block si=Word pl/\w2n(pl+n2w 56)%w+8<=w2n arr).
Proof.
intros D start Sites At Inside.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdRw start block M At)as(before&A&Edge).
destruct(YdRq start before(proj1 M)A)as(h&en&ret&fin&H&En&Whole&Resume&To&SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ To Edge)Inside)as Rest.
destruct(YdRU input ctxt s0 k en fin ret D Sites En Whole)as(rows&arr&n&hdr&mark&Hit&Addr&Num&Bound&Front&Room&Cap&Order&Table&Bs&Heap&Values&Payload).
assert(Ptr:FLOOKUP(globals caller)Y0A=FLOOKUP(globals rows)Y0A)by(exact(YdRG en rows caller h fin ret site(YN _ _(proj1 M)_ _ En)Hit Whole Rest)).
destruct Payload as(si&pl&initial&Si&Obj&Count&FrontCell&Fits&Digit&InitialFloor&FinalCount).
assert(CountBefore:memory before(pl+n2w 56)%w=Word(n2w n)).
{ rewrite(YdRm input ctxt s0 k resumed before initial(pl+n2w 56)%w D Sites Resume To Digit FrontCell Fits InitialFloor);exact FinalCount. }
destruct(YdRo input ctxt s0 k en fin ret si pl D Sites En Si Obj Whole)as(orig&SiDigit&SiFront&SiFit&SiFloor&SiValue).
assert(PtrBefore:memory before si=Word pl).
{ rewrite(YdRm input ctxt s0 k resumed before orig si D Sites Resume To SiDigit SiFront ltac:(lia)SiFloor);exact SiValue. }
assert(SiBefore:Ya before(strlit "si")si).
{ unfold Ya in*;rewrite(YdRv _ resumed before(YN _ _(proj1 M)_ _ Resume)To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite<-SiCall;exact Si. }
pose proof(YdRr before block si(YN _ _(proj1 M)_ _ A)Edge SiBefore)as SiBlock.
assert(PtrBlock:memory block si=Word pl)by(inversion Edge;subst;exact PtrBefore).
pose proof(YdRp input ctxt s0 k en fin ret rows si pl arr D En Si Obj Whole Hit Addr)as CountRoom.
exists resumed,before,rows,arr,n,hdr,mark;split;[exact Resume|];split;[exact To|].
split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact Inside]|].
split;[rewrite Ptr;exact Addr|];split;[exact Num|];split;[exact Bound|];split;[exact Front|];split;[exact Room|];split;[exact Cap|].
split;[exact(reached_trans _ _ _ _ _ _ En Hit)|];split;[exact Order|];split;[exact Table|];split;[exact Bs|];split;[exact Heap|];split;[exact Values|];split;[exact Edge|].
exists en,si,pl;repeat first[assumption|split].
Qed.
End QagA.
Module QagB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad QN QT QU QQ QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import QbY QaB QaX QG Qb6 Qii QfN QaS Qan Qaf Qhp Qah Qaw Qep QaSC Qafq.
Import SourceSemantics.
Import Qag3 Qag4 Qag5 QcY Qaa Qag Qdf Qhu QMK Qbd QaW Qd4.
Theorem YdRy input ctxt s0 k resumed before arr(mark:word 64)n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed YpB before ->w2n YG<=w2n arr ->w2n arr+16*n<=w2n mark ->(exists bs,FLOOKUP(globals resumed)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) ->YaJ(w2n mark)(globals resumed) ->YoT resumed arr mark n -> (forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ YaJ(w2n mark)(globals before) /\ YoT before arr mark n.
Proof.
intros D start Sites At Path Front Room(bs&B&Low)Alloc Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YdRf start resumed before mark M Base Sites At Path Alloc)as(v&V&From&Next&Arenas&Av&Wv).
assert(Bv:FLOOKUP(globals v)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)constructor_tail resumed _ v(YN _ _(proj1 M)_ _ At)eq_refl From));exact B. }
destruct(YdRh input ctxt s0 k v before mark(w2n arr)D V Next Arenas Av(ex_intro _ bs(conj Bv Low)))as(env&E&Rest&Ae&We).
destruct(YdRl start env before mark M Base Sites E Rest Ae)as(A&W).
split.
{ intros key K;destruct validation_after_init_checked as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Init Bad V)as(q&st&Q&R&T).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)R Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcW1 input ctxt s0 k st _ v D R T)as(kk&bb&KR&BR&Order).
fold start in KR;rewrite K in KR;injection KR as<-;rewrite Bv in BR;injection BR as<-;lia. }
split;[exact A|].
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory before a=memory resumed a).
{ intros a Lo Hi;rewrite W,We,Wv;auto;lia. }
intros j J;destruct(Rows j J)as(ptr&len&P&L&R);exists ptr,len.
assert(Poff:w2n(arr+n2w(16*j))%w=w2n arr+16*j)by(apply Yq;pose proof(w2n_lt mark);lia).
assert(Loff:w2n(Ynm arr j)=w2n arr+(16*j+8))by(unfold Ynm;apply Yq;pose proof(w2n_lt mark);lia).
rewrite !Same by lia;auto.
Qed.
Import QagA.
Theorem YdRz input ctxt s0 k block site caller:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start Yjs block ->reached Yjs block site caller ->exists rows arr n hdr mark,reached QG.entry_call start YOs rows/\ FLOOKUP(globals caller)Y0A=Some(ValWord arr) /\ Ya rows(strlit "nwd")(n2w n) /\n<=2^32/\w2n YG<=w2n arr/\ w2n arr+16*n<=w2n mark/\w2n mark<=w2n Yy/\(0<n ->YyM start hdr arr) /\ (forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ YaJ(w2n mark)(globals block) /\YoT block arr mark n/\ (exists en si pl,reached QG.entry_call start YgG en/\Ya en(strlit "si")si/\ memory en si=Word pl/\memory en(pl+n2w 56)%w=Word(n2w n) /\memory block(pl+n2w 56)%w=Word(n2w n) /\Ya block(strlit "si")si/\memory block si=Word pl/\w2n(pl+n2w 56)%w+8<=w2n arr).
Proof.
intros D start Sites At Path.
destruct(YdRx input ctxt s0 k block site caller D Sites At Path)as(resumed&before&rows&arr&n&hdr&mark&A&To&_&Ptr&Count&Bound&Front&Room&Cap&Hit&Order&_&Bs&Alloc&Values&Edge&Source).
destruct(YdRy input ctxt s0 k resumed before arr mark n D Sites A To Front Room Bs Alloc Values)as(Key&Heap&Rows).
exists rows,arr,n,hdr,mark;split;[exact Hit|];split;[exact Ptr|];split;[exact Count|];split;[exact Bound|];split;[exact Front|];split;[exact Room|];split;[exact Cap|];split;[exact Order|].
split;[exact Key|];inversion Edge;subst;exact(conj Heap(conj Rows Source)).
Qed.
End QagB.
Module QagC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb9 Qi5 QaYF QhY QaQ QaS QQ Qam QJ SiteTracker Qe0 QdV Qaa QT QN QY Qaq QeS ProtectedGlobal QaO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YdS0(p:prog 64):=forall F(s caller:state 64 F)target args bo frame,mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YaJ(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->lreach p s target caller ->YJ target(strlit "build_mpt_indexed")args ->exists t,reached p s YwC t/\lreach YwC t target caller/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaJ(w2n bo+88)(globals t) /\holds frame(memory t).
Lemma YdS1 off val q:off<88 ->YdS0 q ->YdS0(Seq(Store(YfP(strlit "bo")off)val)q).
Proof.
intros O Next F s caller target args bo frame M Bo Floor Below Held Path Here.
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(u&W&Right)]];[contradiction| |].
{ exact(False_rect _(Ygi _ _ _ _ _ _ Left Here)). }
destruct(Ybr _ _ _ _ W)as(_&G).
assert(Word:w2n(bo+n2w off)%w=w2n bo+off).
{ destruct Floor as(h&_&Hi&_);apply Yq;pose proof(w2n_lt h);lia. }
assert(Keep:holds frame(memory u)).
{ apply(YbCO frame bo(memory s)(memory u));[|exact Below|exact Held].
intros a A;apply(YtE s u(YfP(strlit "bo")off)val(bo+n2w off)%w(w2n bo)M(YdQ s _ bo off Bo));[lia|exact W|lia]. }
destruct(Next F u caller target args bo frame(YI _ _ _ _ W M)ltac:(rewrite G;exact Bo)ltac:(rewrite G;exact Floor)Below Keep Right Here)as(t&R&Rest).
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact W]|exact R]|exact Rest].
Qed.
Lemma YdS2 kind key sh args q:YPt kind<>strlit "build_mpt_indexed" ->YdS0 q ->YdS0(DecCall key sh(YPt kind)args q).
Proof.
intros Ne Next F s caller target xs bo frame M Bo Floor Below Held Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(a&u&Edge&Tail)].
{ destruct Here as[Eq _];congruence. }
pose proof(Ys6 _ _ _ _ Edge)as Step;inversion Edge;subst.
match goal with C:QJ.entry_call _ _ _ _ _ _|- _=>rename C into Call end.
match goal with W:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename W into Run end.
assert(Fits:forall a,cells frame a ->w2n a+8<=w2n bo+88)by(intros addr Cell;specialize(Below addr Cell);lia).
destruct(Yctb kind _ _ _ _ _ _ _(w2n bo+88)frame M Call Floor Fits Held Run)as(Floor' &Held').
pose proof(Yctd kind _ _ _ _ _ _ _(proj1 M)Call Run(strlit "bo")(or_introl eq_refl))as B.
pose proof(YI _ _ _ _ Run M)as Map.
lazymatch type of Tail with lreach _ ?st _ _=>set(resume:=st)in*end.
destruct(Next F resume caller target xs bo frame Map(eq_trans B Bo)Floor' Below Held' Tail Here)as(t&R&Rest).
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Step]|exact R]|exact Rest].
Qed.
Theorem YdS3:YdS0 Ytm.
Proof.
assert(Stop:YdS0 YwC).
{ intros F s caller target args bo frame M Bo Floor Below Held Path Here;exists s;split;[apply reached_root|auto]. }
repeat first[exact Stop|apply YdS1;[vm_compute;reflexivity|]|apply(YdS2 BlockAllocate);[discriminate|]|apply(YdS2 BlockList);[discriminate|]].
Qed.
End QagC.
Module QagD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb9 Qi5 QaYF QaQ QaS QQ QJ SiteTracker Qe0 QT QN QY Qad Qaq QeS ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QagC Qac QbY QY QG QQw Qcc Qcy Qb6 QaXW QaZP Qar QsI.
Import SourceSemantics Parameters.
Lemma YdS4 {F}(en caller:state 64 F)target args:lreach Yjs en target caller ->YJ target(strlit "build_mpt_indexed")args ->exists s,reached Yjs en Yaq s/\lreach Yaq s target caller/\ memory s=memory en/\globals s=globals en.
Proof.
intros Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q&t&E&Rest)];[contradiction|].
pose proof(Ys6 _ _ _ _ E)as First;inversion E;subst.
destruct(lreach_first _ _ _ _ Rest)as[(-> &_)|(q&s&E2&More)];[contradiction|].
pose proof(Ys6 _ _ _ _ E2)as Second;inversion E2;subst.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact First]|exact Second]|split;[exact More|split;reflexivity]].
Qed.
Theorem YdS5 {F}(start en caller:state 64 F)target args(mark:word 64)frame:mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start Yjs en ->lreach Yjs en target caller ->YJ target(strlit "build_mpt_indexed")args ->YaJ(w2n mark)(globals en) ->owned_below frame mark ->holds frame(memory en) ->exists t bo,reached Yjs en YwC t/\lreach YwC t target caller/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n mark<=w2n bo/\YaJ(w2n bo+88)(globals t) /\holds frame(memory t).
Proof.
intros M Base Sites At Path Here Floor Below Held.
destruct(YdS4 _ _ _ _ Path Here)as(s&Out&Rest&Mem&G).
pose proof(reached_trans _ _ _ _ _ _ At Out)as Begin.
destruct(Yfa _ M Base(Yfb _(proj1 M)Sites))as(Stand&Pair).
assert(Arenas:YZ s).
{ refine(Yld YiI start s Yaq 0 output_observer_external output_observer_init eq_refl eq_refl _ _ _ M Base Stand Pair eq_refl Begin(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo&fp&sp&P&O).
pose proof(path_mapped _ _ _ _ M Begin)as Ms.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Left|(a&Alloc&R1)]];[contradiction|exact(False_rect _(Ygi _ _ _ _ _ _ Left Here))|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> &_)|[Left|(u&Clear&R2)]];[contradiction|exact(False_rect _(Ygi _ _ _ _ _ _ Left Here))|].
destruct Floor as(h&H&Lo&Cap);rewrite<-G in H;rewrite(proj1 P)in H;injection H as<-.
destruct(YcxP s a u mark bo fp sp Ms P O Lo Alloc Clear)as(_&_&Keep).
assert(Fu:holds frame(memory u))by(eapply(YbCO frame mark(memory s));[exact Keep|exact Below|rewrite Mem;exact Held]).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo&Pa&Oa&Space).
pose proof(YI _ _ _ _ Alloc Ms)as Ma.
assert(Gu:globals u=globals a)by(exact(Ycpb a u bo(proj1 Ma)Bo(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yac bo(n2w 88)));lia)Clear)).
assert(Au:YaJ(w2n bo+88)(globals u))by(rewrite Gu;exists(Yac bo(n2w 88));exact(conj(proj1 Pa)(conj Space(proj1(proj2 Oa))))).
destruct(YdS3 F u caller target args bo frame(YI _ _ _ _ Clear Ma)ltac:(rewrite Gu;exact Bo)Au ltac:(intros x X;specialize(Below x X);lia)Fu R2 Here)as(t&R&T&B&Fl&Fh).
exists t,bo;split;[|exact(conj T(conj B(conj Lo(conj Fl Fh))))].
eapply reached_trans;[exact Out|];eapply reached_trans;[|exact R];eapply reached_child;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Alloc]|eapply seq_right_run;exact Clear].
Qed.
End QagD.
Module QagE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qi5 QaYF QaQ QaS QQ QJ SiteTracker Qe0 QT QN Qak Qaq QeS ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qb8 QfS QaA Qag Qfn Qac QG Qb6 Qcy.
Import SourceSemantics Parameters.
Theorem YdS6 {F}(start s caller:state 64 F)target args bo frame:mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start YwC s ->lreach YwC s target caller ->YJ target(strlit "build_mpt_indexed")args ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YaJ(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->exists t,reached YwC s YaM t/\lreach YaM t target caller/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaJ(w2n bo+88)(globals t) /\holds frame(memory t).
Proof.
intros M Base Sites At Path Here Bo Floor Below Held.
destruct(Yfa _ M Base(Yfb _(proj1 M)Sites))as(Prior&Saved).
destruct(Yctu start s 0 M Base Prior Saved At(N.le_0_l _))as(hp&fp&sp&P&O).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Floor as(h&H&Low&High);rewrite(proj1 P)in H;injection H as<-.
rewrite bal_site_shape in Path.
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(u&Run&R1)]];[contradiction|exact(False_rect _(Ygi _ _ _ _ _ _ Left Here))|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> &_)|[Left|(t&Skip&R2)]];[contradiction|exact(False_rect _(Ygi _ _ _ _ _ _ Left Here))|].
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Visit:reached YwC s YaM u).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Yctt entry mid hp rv Ms(proj1 P)(proj1 O)High(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&_&Lo&_&Space&_&_&Mem).
assert(Kept:FLOOKUP(globals mid)(strlit "bo")=FLOOKUP(globals s)(strlit "bo")).
{ refine(Yao _ YVF _(Yh guestFn_bal_init,entry) (proj1 Ms)_ _ _ Body);vm_compute;reflexivity. }
eexists;split;[exact Visit|split;[exact R2|split;[exact(eq_trans Kept Bo)|split]]].
- exists stop;split;[exact Stop|lia].
- apply(YbCO frame bo(memory s)(memory mid));[intros a Bound;apply Mem;lia|exact Below|exact Held].
Qed.
End QagE.
Module QV5.
Import Base Classical.
Import words.
Import panSem.
Import QaQ QgL QfN Qhu Qaa.
Open Scope N_scope.
Definition YdS7(arr h:word 64)(count:N):heap_assertion.
Proof.
refine {|cells:=fun a=>exists j,j<count/\(a=(arr+n2w(16*j))%w \/a=Ynm arr j);holds:=fun m=>forall j,j<count ->exists ptr len,m(arr+n2w(16*j))%w=Word ptr/\ m(Ynm arr j)=Word len/\Yni h ptr len/\len<>n2w 0|}.
intros m next Same Old j J;destruct(Old j J)as(ptr&len&P&L&R).
exists ptr,len;rewrite !Same;[auto|exists j;auto|exists j;auto].
Defined.
Theorem YdS8 {F}(s t:state 64 F)arr h i ptr len:w2n arr+16*(i+1)<=w2n h ->YoT s arr h i ->Yni h ptr len ->len<>n2w 0 ->memory t(arr+n2w(16*i))%w=Word ptr ->memory t(Ynm arr i)=Word len -> (forall a,a<>(arr+n2w(16*i))%w ->a<>Ynm arr i ->memory t a=memory s a) ->YoT t arr h(i+1).
Proof.
intros Room Old R Nz Ptr Len Keep.
set(written:=fun a=>a=(arr+n2w(16*i))%w \/a=Ynm arr i).
assert(W:Ywz written(memory s)(memory t))by(intros a N;apply Keep;unfold written in N;tauto).
assert(Apart:YiR(cells(YdS7 arr h i))written).
{ intros a(j&J& [->| ->])[Eq|Eq];apply(f_equal w2n)in Eq;unfold Ynm in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt h);lia);lia. }
pose proof(Y7K(YdS7 arr h i)written(memory s)(memory t)W Apart Old)as Prior.
intros j J;destruct(N.eq_dec j i)as[->|Ne];[exists ptr,len;auto|apply Prior;lia].
Qed.
End QV5.
Module QagF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QagB QagD QagE Qb8 QV5 QaQ Qaa Qhu Qafq Qd4 QY QJ Qaq SiteTracker QbY Qb6 QQ QG QaS Qah Qaw QU QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QeS Qdd Qep QsI QZ QY.
Import lemmas.
Lemma YdS9 {F}(en caller:state 64 F)site args si pl:Ya en(strlit "si")si ->memory en si=Word pl ->lreach Yjs en site caller ->YJ site(strlit "build_mpt_indexed")args ->Ya caller(strlit "pl")pl.
Proof.
intros Si Obj Path Here.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> &_)|(v&Read&Rest)];[contradiction|].
destruct(YgT _ _ _ Read)as(w& ->);destruct(YMg _ _ _ _ Read)as(x&X&W).
unfold Ya in X;rewrite Si in X;injection X as<-.
unfold Yl in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<-.
unfold Ya;lazymatch type of Rest with lreach ?body ?st _ _=>rewrite(YjI(strlit "pl")body st site caller eq_refl Rest)end;reflexivity.
Qed.
Definition YdSA pl arr mark n:=YbCM(Yjx(pl+n2w 56)%w(Word(n2w n))) (YdS7 arr mark n).
Theorem YdSB input ctxt s0 k block site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start Yjs block ->lreach Yjs block site caller ->YJ site(strlit "build_mpt_indexed")args ->exists t bo pl arr n mark,reached Yjs block YaM t/\lreach YaM t site caller/\ Ya caller(strlit "pl")pl/\FLOOKUP(globals caller)Y0A=Some(ValWord arr) /\ n<=2^32/\w2n(pl+n2w 56)%w+8<=w2n arr/\w2n arr+16*n<=w2n mark/\ w2n mark<=w2n bo/\ (forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaJ(w2n bo+88)(globals t) /\ owned_below(YdSA pl arr mark n)mark/\ holds(YdSA pl arr mark n)(memory t).
Proof.
intros D start Sites At Path Here.
destruct(YdRz input ctxt s0 k block site caller D Sites At(Y8 _ _ _ _ Path))as(rows&arr&n&hdr&mark&Hit&Ptr&Count&Bound&Front&Room&Cap&Order&Key&Alloc&Values&en&si&pl&_&_&_&_&Cnt&Si&Obj&Fits).
pose proof(YdS9 block caller site args si pl Si Obj Path Here)as Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
set(frame:=YdSA pl arr mark n).
assert(Geometry:forall a,cells(YdS7 arr mark n)a ->w2n arr<=w2n a/\w2n a+8<=w2n mark).
{ intros a(j&J& [->| ->]);unfold Ynm;rewrite Yq by(pose proof(w2n_lt mark);lia);lia. }
assert(Held:holds frame(memory block)).
{ split;[|exact(conj Cnt Values)];intros a Eq Cell;change(a=(pl+n2w 56)%w)in Eq;subst a;specialize(Geometry _ Cell);lia. }
assert(Below:owned_below frame mark).
{ intros a[Eq|Cell];[change(a=(pl+n2w 56)%w)in Eq;subst a;lia|exact(proj2(Geometry _ Cell))]. }
destruct(YdS5 start block caller site args mark frame M(Yaa _ _ _ D)Sites At Path Here Alloc Below Held)as(mid&bo&Reach&Tail&Bo&Before&Fl&F).
destruct(YdS6 start mid caller site args bo frame M(Yaa _ _ _ D)Sites(reached_trans _ _ _ _ _ _ At Reach)Tail Here Bo Fl ltac:(intros a Cell;specialize(Below a Cell);lia)F)as(t&Next&To&Bt&Ft&V).
exists t,bo,pl,arr,n,mark;split;[exact(reached_trans _ _ _ _ _ _ Reach Next)|];repeat first[assumption|split].
Qed.
End QagF.
Module QagG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb8 QaQ QJ SiteTracker QbY QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qdc Qfm Qav Qe0 QT.
Local Definition YdSC(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example frontier_checks:forallb(YaD YdSC writer_family)(functions guestAst)=true/\ YFd YaM=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YdSD {A B}(f:A->option B)x y z a b vs:f x=Some a ->f y=Some b ->OPT_MMAP f[x;y;z]=Some vs ->exists c,OPT_MMAP f[x;y;z]=Some[a;b;c].
Proof. intros X Y;cbn[OPT_MMAP];rewrite X,Y;destruct(f z)as[c|];[intros _;exists c;reflexivity|discriminate]. Qed.
End QagG.
Module QWo.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SiteTracker Qe0 QJ Qaq QT QnG QeS QY.
Fixpoint prefix_before_calls(depth:nat)(name:mlstring)(p:prog 64):option(prog 64):=match depth with|O=>Some p|S n=>match p with|Dec _ _ _ q=>prefix_before_calls n name q|DecCall _ _ f _ q=>if bool_decide(f=name)then None else prefix_before_calls n name q|Seq a b=>match allcalls name a with[]=>prefix_before_calls n name b|_=>None end|_=>None end end.
Lemma YdSE {F} depth name p q(s u:state 64 F)target args:prefix_before_calls depth name p=Some q ->lreach p s target u ->YJ target name args ->exists mid,reached p s q mid/\lreach q mid target u.
Proof.
revert p s;induction depth as[|d IH];intros p s Pr Path Here.
- injection Pr as ->;exists s;split;[apply reached_root|exact Path].
- destruct p;cbn[prefix_before_calls]in Pr;try discriminate Pr.
+destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&st&Edge&Rest)];[contradiction|].
pose proof(Ys6 _ _ _ _ Edge)as Step;inversion Edge;subst.
destruct(IH _ _ Pr Rest Here)as(mid&At&Final);exists mid;split;[|exact Final].
eapply reached_trans;[eapply reached_child;[apply reached_root|exact Step]|exact At].
+lazymatch type of Pr with context[allcalls name ?a]=>destruct(allcalls name a)eqn:No in Pr end;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(v&Run&Rest)]];[contradiction| |].
*pose proof(Ygi _ _ _ _ _ _ Left Here)as Bad;rewrite No in Bad;contradiction.
*destruct(IH _ _ Pr Rest Here)as(mid&At&Final);exists mid;split;[|exact Final].
eapply reached_trans;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|exact At].
+destruct(bool_decide _)eqn:N in Pr;[discriminate|].
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&st&Edge&Rest)].
*destruct Here as[Same _];subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate.
*pose proof(Ys6 _ _ _ _ Edge)as Step;inversion Edge;subst.
destruct(IH _ _ Pr Rest Here)as(mid&At&Final);exists mid;split;[|exact Final].
eapply reached_trans;[eapply reached_child;[apply reached_root|exact Step]|exact At].
Qed.
Example receipt_binding_before_builders:prefix_before_calls 6(strlit "build_mpt_indexed")(Yh guestFn_execute_block)=Some YuL.
Proof. reflexivity. Qed.
End QWo.
Module QagH.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbY Qdh Qaq Qe0 Qda QaY QN SiteTracker QJ QU.
Open Scope N_scope.
Local Definition binding name:=match find_binding(strlit name)Yjs with Some p=>p|None=>Skip end.
Definition tx_root_allocation:=binding "txroot".
Definition YdSF:=binding "rroot".
Definition Yyg:=binding "bloom".
Definition withdrawal_root_allocation:=binding "wroot".
Definition YdSG key size next:=DecCall(strlit key)One(strlit "alloc")[Const(n2w size)]next:prog 64.
Definition YdSH args:=discard "build_mpt_indexed" args.
Example final_execution_builder_shapes:tx_root_allocation=YdSG "txroot" 32(Seq(YdSH[loc "txs";loc "ntx";loc "txroot"])YdSF) /\ YdSF=YdSG "rroot" 32(Seq(YdSH[loc "rcs";loc "ntx";loc "rroot"])Yyg) /\ Yyg=YdSG "bloom" 256(Seq(discard "logs_bloom"[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"])withdrawal_root_allocation).
Proof. repeat split;reflexivity. Qed.
Local Fixpoint tx_allocation_depth(p:prog 64):nat:=match p with DecCall k _ _ _ q=>if decide(k=strlit "txroot")then O else S(tx_allocation_depth q) |Dec _ _ _ q|Seq _ q=>S(tx_allocation_depth q)|_=>O end.
Import finite_map.
Import extra.
Import Qad QaQ Qae QT Qax QeS.
Lemma YdSI {F}(s caller:state 64 F)key size tail site args hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->lreach(YdSG key size tail)s site caller ->YJ site(strlit "build_mpt_indexed")args ->exists u,lreach(YdSG key size tail)s tail u/\lreach tail u site caller/\ Ya u(strlit key)hp/\memory u=memory s/\Yn u(Yac hp(n2w size)) /\ w2n hp+w2n(n2w size:word 64)<=w2n(Yac hp(n2w size)) /\w2n(Yac hp(n2w size))<=w2n Yy.
Proof.
intros C Hp Cap Path Here.
destruct(YmD _ _ _ _ _ _ _ _ Path)as[(-> &_)|(body&ls&rt&val&z&Entry&Run&Shape&Rest)]; [destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w size)]=Some[ValWord(n2w size)])by reflexivity.
assert(Rt:rt=One).
{ destruct Entry as(vs&Ar&L&_);rewrite A in Ar;injection Ar as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L;auto|discriminate]. }
subst rt.
destruct(Yo1 s _ _ _ _ _ _ _ _ _ C Yey Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Yd8 en z _ val C eq_refl Run)as(ptr&P&Space&Limit& -> &Mem&G)end.
change(Yn s ptr)in P;unfold Yn in Hp,P;rewrite Hp in P;injection P as<-.
lazymatch type of Rest with lreach _ ?next _ _=>exists next end.
split;[eapply lrs;[apply lr0|eapply l_cont;[exact Entry|exact Run|reflexivity|reflexivity]]|].
split;[exact Rest|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit key=strlit key));congruence|split;[exact Mem|split;[|auto]]]].
unfold Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YdSJ {F}(s caller:state 64 F)call tail site args: ~In args(allcalls(strlit "build_mpt_indexed")call) ->lreach(Seq call tail)s site caller ->YJ site(strlit "build_mpt_indexed")args ->exists u,evaluate(call,s)=(None,u) /\lreach(Seq call tail)s tail u/\lreach tail u site caller.
Proof.
intros Ex Path Here;destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(u&Run&Rest)]].
- contradiction.
- exact(False_rect _(Ex(Ygi _ _ _ _ _ _ Left Here))).
- exists u;split;[exact Run|split;[eapply lrs;[apply lr0|apply l_seqr;exact Run]|exact Rest]].
Qed.
Lemma YdSK {F} p(s:state 64 F)q u r v:lreach p s q u ->lreach q u r v ->lreach p s r v.
Proof. intros H R;induction R;[exact H|eapply lrs;eassumption]. Qed.
End QagH.
Module QagI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QagH QaQ Qae QN QT QJ SiteTracker Qaq Qad QU QeS Qe0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YdSL {F}(s caller:state 64 F)key actual site args next hp frame:let call:=YdSH actual in let tail:=Seq call next in let root:=YdSG key 32 tail in code s=Yi ->lreach root s site caller ->YJ site(strlit "build_mpt_indexed")args -> ~In args(allcalls(strlit "build_mpt_indexed")call) ->Yn s hp ->w2n hp<=w2n Yy ->holds frame(memory s) -> (forall u z,lreach root s call u ->Ya u(strlit key)hp ->Yn u(Yac hp(n2w 32)) ->w2n hp+32<=w2n(Yac hp(n2w 32)) ->w2n(Yac hp(n2w 32))<=w2n Yy ->holds frame(memory u) ->evaluate(call,u)=(None,z) ->holds frame(memory z) /\Yn z(Yac hp(n2w 32))) ->exists z,lreach root s next z/\lreach next z site caller/\holds frame(memory z) /\ Yn z(Yac hp(n2w 32)) /\w2n hp+32<=w2n(Yac hp(n2w 32)) /\w2n(Yac hp(n2w 32))<=w2n Yy.
Proof.
intros call tail root C Path Here Apart Hp Cap Held Preserve.
destruct(YdSI s caller key 32 tail site args hp C Hp Cap Path Here)as(u&Step&Rest&Out&Mem&H&Room&Limit).
destruct(YdSJ u caller call next site args Apart Rest Here)as(z&Run&Edge&Fin).
assert(Call:lreach root s call u)by(eapply lrs;[exact Step|apply l_seql]).
assert(HeldU:holds frame(memory u))by(now rewrite Mem).
destruct(Preserve u z Call Out H Room Limit HeldU Run)as(Kept&Hafter).
exists z;split;[exact(YdSK _ _ _ _ _ _ Step Edge)|auto 8].
Qed.
End QagI.
Module QagJ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QagH QagI QbY Qda QaQ Qae QN QT QJ SiteTracker Qaq Qad QU Qe0 QS9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdSM {F}(block s caller:state 64 F)site args hp frame:code block=Yi ->lreach Yjs block tx_root_allocation s ->lreach tx_root_allocation s site caller ->YJ site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y5k 2 ->Yn s hp ->w2n hp<=w2n Yy ->holds frame(memory s) -> (forall u z key x y dest mark,let actual:=[x;y;Var Local(strlit key)]in(Some actual=List.nth_error Y5k 0 \/Some actual=List.nth_error Y5k 1) ->lreach Yjs block(YdSH actual)u ->Ya u(strlit key)dest ->Yn u mark ->w2n hp<=w2n dest ->w2n dest+32<=w2n mark ->w2n mark<=w2n Yy ->holds frame(memory u) ->evaluate(YdSH actual,u)=(None,z) ->holds frame(memory z) /\Yn z mark) ->exists b top,lreach Yjs block Yyg b/\lreach Yyg b site caller/\ Yn b top/\w2n hp+64<=w2n top/\w2n top<=w2n Yy/\holds frame(memory b).
Proof.
intros C Start Trail Here Which Hp Bound Held Preserve.
destruct final_execution_builder_shapes as(Tx&Rc&_).
assert(C0:=Ydb _ _ _ _ C Start).
rewrite Tx in Start,Trail.
destruct(YdSL s caller "txroot" [loc "txs";loc "ntx";loc "txroot"]site args YdSF hp frame C0 Trail Here ltac:(injection Which as ->;cbn;intros[Eq|[]];discriminate Eq)Hp Bound Held ltac:(intros u z P O H Room Limit F0 Run;eapply Preserve;[left;reflexivity|exact(YdSK _ _ _ _ _ _ Start P)|exact O|exact H|lia|exact Room|exact Limit|exact F0|exact Run]))as(r&Step&Rest&Fr&Hr&Grow&Cap).
pose proof(YdSK _ _ _ _ _ _ Start Step)as AtR.
assert(Cr:=Ydb _ _ _ _ C AtR).
rewrite Rc in AtR,Rest.
destruct(YdSL r caller "rroot" [loc "rcs";loc "ntx";loc "rroot"]site args Yyg _ frame Cr Rest Here ltac:(injection Which as ->;cbn;intros[Eq|[]];discriminate Eq)Hr Cap Fr ltac:(intros u z P O H Room Limit F0 Run;eapply Preserve;[right;reflexivity|exact(YdSK _ _ _ _ _ _ AtR P)|exact O|exact H|lia|exact Room|exact Limit|exact F0|exact Run]))as(b&StepB&RestB&Fb&Hb&GrowB&CapB).
exists b,(Yac(Yac hp(n2w 32))(n2w 32));split;[exact(YdSK _ _ _ _ _ _ AtR StepB)|];repeat first[assumption|split|lia].
Qed.
End QagJ.
Module QagK.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Qan QcB QaQ QaS.
Import Parameters.
Import QoR QgM.
Import QaX QAT QaS Qan QQ QbX QaT Qac.
Import SourceSemantics.
Import Qc6.
Local Opaque guestAst Yi evaluate.
Import QAr Qae Qpy QZH QaOb.
Import Qlc Qc6 ProtectedGlobal Qa4.
Import QaSi QaTj.
Definition YdSN {F}(s:state 64 F)(hdr:word 64):=exists hp,Yn s hp/\ w2n hdr<=w2n hp/\ w2n hp<=w2n Yy/\ Yb5 s YcZ YcY YG.
Lemma YdSO {F}(s t:state 64 F)hdr:globals t=globals s ->YdSN s hdr ->YdSN t hdr.
Proof. unfold YdSN,Yn,Yb5;intros ->;auto. Qed.
Lemma YdSP {F}(s t:state 64 F)hdr ret:mapped s ->YdSN s hdr ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->YdSN t hdr.
Proof.
intros M(hp&Hp&Low&Fit&St&Pad&A&P&H&H2)E.
assert(Floor:YaJ(w2n hdr)(globals s))by(exists hp;auto).
destruct(Yqo _(Yts _)_(Yceu _)_ Ycet s t _ M Floor E Logic.I)as(next&Next&L&Bound).
exists next;split;[exact Next|split;[exact L|split;[exact Bound|]]].
split;[|split;[|auto]].
- rewrite(YbU _ _(YbM(strlit "keccak_st")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact St.
- rewrite(YbU _ _(YbM(strlit "keccak_pad")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact Pad.
Qed.
Theorem YdSQ {F} root(start s t:state 64 F)hp hdr node ret:mapped start ->Ycg8 root start ->reached root start(Yh guestFn_node_rlp)s ->Yn s hp ->w2n hdr<=w2n hp ->Ya s(strlit "node")node ->evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\YdSN t hdr.
Proof.
intros M(Runtime&_)At Hp Low Nd E.
destruct(YcWR root start s t node ret M At Nd E)as(ptr&len& -> &Arms).
destruct(Runtime s hp At Hp)as(Cap&Layout).
assert(Initial:YdSN s hdr)by(exists hp;auto).
exists ptr,len;split;[reflexivity|].
destruct Arms as[(_&G&_)|(en&z&rv&Ent&_&Same&_&Run&_&G&_)].
- exact(YdSO s t hdr G Initial).
- apply(YdSO z t hdr G).
eapply YdSP;[exact(path_mapped _ _ _ _ M Ent)| |exact Run].
apply(YdSO s en hdr);[rewrite Same;reflexivity|exact Initial].
Qed.
End QagK.
Module QagL.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ Qfe Qaa QKX.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QQ QbX Qgh QaT.
Import SourceSemantics.
Import Qfe QKX Qgh QaB.
Local Opaque guestAst Yi evaluate.
Import QaON QRE QB3 Qdi QpL QaA QaOd Qak.
Import QLW QaTj QaOX QaSz QaZ7 QaTk QagK QaZB QaZA.
Theorem YdSR {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:mapped start ->w2n hdr<=w2n h ->Ycg8 root start ->reached root start YcWL s ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->evaluate(YcWL,s)=(Some(panSem.Return ret),t) ->Ycwj s t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd E.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Ycwl root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N Run)as First.
pose proof Pool as(_&_&_&Hp0&_&_&Floor&_).
destruct(YdSQ root start en z hp hdr node val M Runtime Enter Hp0 ltac:(lia)N Run)as(ptr&len& -> &next&Hp&Base&Cap&Scratch).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out&dst&sec&_&_&_&_&_&_&High&_&Blocks&_).
specialize(High node In).
destruct Blocks as(Bounds&_);specialize(Bounds node In).
rewrite Yq;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
pose proof(Ycwr after last hdr node next ptr len ret(YN _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tail)as K.
intros addr Lo Top;change(memory last addr=memory en addr);rewrite(K addr Lo Top);apply First;assumption.
Qed.
Theorem YdSS {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:mapped start ->w2n hdr<=w2n h ->Ycg8 root start ->reached root start(Yh guestFn_node_hash)s ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->Ycwj s t hdr.
Proof.
intros M Low Runtime At P Data In Nd E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(YxK s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in*;set(test:=p)in*end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YcWL en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(Ycwj en last hdr);apply(YdSR root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _<-;intros a _ _;reflexivity.
Qed.
Theorem YdST {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:mapped start ->w2n hdr<=w2n h ->Ycg8 root start ->reached root start nonempty_root_hash s ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->Ycwu s t hdr dst.
Proof.
intros M Hlow Runtime At Pool Data In R Out Fit E.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:Ycwj en z hdr).
{ exact(YdSS root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in*;destruct(YaG copy p after last ret eq_refl Tail)as(u&Copy&Return)end.
destruct(YmR u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YN _ _(proj1 M)_ _ Site)as C.
pose proof(Qfe.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
intros a A B Apart;change(memory u a=memory s a);rewrite Away by exact Apart;apply Tz;assumption.
Qed.
Theorem YdSU {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:mapped start ->w2n hdr<=w2n h ->Ycg8 origin start ->reached origin start(Yh guestFn_mpt_root)s ->typed_root_handle s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->Ycwu s t hdr dst.
Proof.
intros M Hlow Runtime At(hp&root&live&kinds&Pool&Data&Cell&Valid)H O Fit E.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_around s t h dst ret C H Cell O Fit E)as(G&Before).
intros a A B Apart;apply Before;exact Apart.
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(YcGL s v Read)as(m&old&Key&Stored& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-;rewrite Cell in Stored;injection Stored as<-.
set(en:=set_var(strlit "root")(ValWord root)s)in*.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in*end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(Ynk _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(YdST origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Fit Run).
Qed.
Theorem YdSV {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:mapped start ->w2n hdr<=w2n h ->Ycg8 origin start ->reached origin start index_root_tail s ->typed_root_handle s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->w2n dst+32<=dimword 64 ->evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->Ycwu s t hdr dst.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Fit E.
destruct(YaG(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ s t ret eq_refl E)as(after&Root&Rest).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YbP _ _ _ _ _ Root Logic.I)as(args&root&rs&shape&value&mid&A&Find&Call&_& ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(Yh guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(YkD _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <-.
pose proof(YdSU origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Fit Call)as Tmid.
destruct(YaG(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released&Release&End).
destruct(YbVx(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(YmR released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
intros a A B Apart;change(memory released a=memory s a);rewrite Mem;apply Tmid;assumption.
Qed.
End QagL.
Module QagM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import Qd0 QoR.
Import Parameters.
Import QoR QaQ Qd4.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QbX QY Qd4 Quz QaL3 QaKz.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qd0.
Import QaM QfN QAr QcQ QaTk QaKz QQ QafT QaQ.
Theorem YdSW {F}(start head t:state 64 F)mark arr n frame:mapped start ->base_addr start=n2w sourceBase ->separated_index_rows start ->reached QG.entry_call start YtR head ->Ya head(strlit "m")mark ->typed_root_handle head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->YoT head arr mark n -> (0<n ->forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->holds frame(memory head) -> (forall s u i,reached QG.entry_call start YhA s ->Ya s(strlit "m")mark ->typed_root_handle s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<n ->YoT s arr mark n ->holds frame(memory s) ->evaluate(YhA,s)=(None,u) ->holds frame(memory u)) ->evaluate(YtR,head)=(None,t) ->typed_root_handle t mark/\holds frame(memory t).
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Held RowFrame Loop.
assert(All:forall fuel s,clock s=fuel ->reached YtR head YtR s ->Ya s(strlit "m")mark ->typed_root_handle s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->YoT s arr mark n ->holds frame(memory s) ->evaluate(YtR,s)=(None,t) ->typed_root_handle t mark/\holds frame(memory t)).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values Fs E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))YhA,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact(conj Typed Fs)].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(YhA,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfU YhA eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(YcIS start(dec_clock s)YhA M Base eq_refl Row)as(key&K&Kr&_).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Room Values(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(Tu&Vu).
pose proof(RowFrame(dec_clock s)u(w2n ix)Row Tree Typed A N Iw Lt Values Fs B)as Fu.
assert(TreeU:Ya u(strlit "m")mark)by(unfold Ya;rewrite(Ybg(strlit "m")YhA eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybg(strlit "slice_arr")YhA eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybg(strlit "n")YhA eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Hm Initial Arr Count V Held Loop).
Qed.
End QagM.
Module QagN.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QvA Quz QaL3 QaOn Qah QG Qaw QaKu.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdi QaA Qa6P Qak QaOl QaL5 QaZ QbC.
Local Opaque guestAst Yi evaluate.
Import QaP0.
Import QaTx QaTz QaTk QfN QaOw QaTl QaTw QaUq QaZ5 Qafo Qafp.
Theorem YdSX input ctxt s0 k row t h arr n i key slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhA row ->typed_root_handle row h ->Ya row(strlit "m")h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->YoT row arr h n ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr ->w2n key+16<=w2n slot ->w2n slot+16<=w2n h ->YMv row slot first second ->evaluate(YhA,row)=(None,t) ->YMv t slot first second.
Proof.
intros D start Seen Typed Hr Ar Count Ix LT Bound Room Values Key Safe Before Fits W Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
destruct(YcIg _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya5 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]YhA row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcIE _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcWi start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbP _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(Yal _ _ _ _ _ _ _ _ _ C Yb27 Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcIa setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkD;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_encoder_path(YN _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YN _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values Typed Path)as(Fst&Vst&Gl).
destruct(YcWz start row YhA M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Wst:YMv st slot first second)by(apply(Ycwg row st key(n2w i)slot first second(YN _ _(proj1 M)_ _ Seen)Ix Key Before);[pose proof(w2n_lt h);lia|exact W|exact Path]).
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n slot)by(exists out,key;rewrite Gl;auto).
destruct(Ycgg st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcWk st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(Yc5 _ _ _ _ Inc)as(val&_& ->).
pose proof(separated_descriptor_setter(pair_check:=Ycwe first second)start M Base(execution_internal_index_insertion start))as Effect.
destruct(Effect(set_locals ls(dec_clock st))mid h slot 1 ptr len v Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good(proj1(Ycwf st slot h first second)Wst)ltac:(lia)Ord Call)as(_&After).
exact(proj2(Ycwf mid slot h first second)After).
Qed.
End QagN.
Module QagO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QagM QagN Qafp QaQ QaKz Qd4 QT QU QaL3 Quz QfN QaTk QG QQ QN QJ Qah Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdSY input ctxt s0 k head t mark arr n frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YtR head ->Ya head(strlit "m")mark ->typed_root_handle head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->YoT head arr mark n -> (0<n ->forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) -> (forall a,cells frame a ->w2n a+16<=w2n mark/\ (forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n a)) ->holds frame(memory head) ->evaluate(YtR,head)=(None,t) ->typed_root_handle t mark/\holds frame(memory t).
Proof.
intros D start Site H Typed Arr Count Bound Room Values Order Cells Held Loop.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
apply(YdSW start head t mark arr n frame M Base(initialized_execution_index_rows input ctxt s0 k D)Site H Typed Arr Count Bound Room Values Order Held);[|exact Loop].
intros row u i Row Tree Tr A N Ix Lt V Keep Run.
destruct(YcIS start row YhA M Base eq_refl Row)as(key&K&Kr&_).
apply(holds_local frame(memory row)(memory u));[|exact Keep].
intros slot Read;destruct(Cells slot Read)as(Fit&Low).
destruct(memory row slot)as[first]eqn:P;destruct(memory row(slot+n2w 8)%w)as[second]eqn:S.
exact(proj1(YdSX input ctxt s0 k row u mark arr n i key slot first second D Row Tr Tree A N Ix Lt Bound Room V Kr(Order ltac:(lia)key K) (Low key K)Fit(conj P S)Run)).
Qed.
End QagO.
Module QagP.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import Qd0 QoR.
Import Parameters.
Import QoR Qan QaQ Qwp.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QY Qwp QaL1 QaL3 Qan QQ QbX Qaw Qgh QaT Qah Qac.
Import SourceSemantics.
Import Qgh.
Local Opaque guestAst Yi evaluate.
Import QB3 QAr Qpy QZH QaOd QaL3 QLW Qak QWU QaL1 Qwp Qex.
Import QaTl QaTk Qai QgV QaZB QaTm Qis QaTv QagL QagO QTl QaQ.
Theorem YdSZ input ctxt s0 k s t mark dst lower ret arr n frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Y7Q s mark arr n ->(0<n ->Y2w start arr) ->w2n mark<=w2n Yy ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 -> (forall a,cells frame a ->w2n YG<=w2n a/\ w2n a+16<=w2n mark/\ Y2w start a/\ (w2n a+8<=w2n dst \/w2n dst+32<=w2n a)) ->holds frame(memory s) ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->holds frame(memory t).
Proof.
intros D start At Prior Saved Call Order Fit Out Dfit Cells Held E Time.
pose proof(proj1 Call)as Hp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ysj _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&X&Site&Tail& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YPK Look)as ->.
destruct(YmR(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ Site Tail)as(av&body&ps&sh&h&fin&end_&A&L&Ent&New&_&Init&Body& ->).
cbn in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcGH inside fin mark _ _ h C Hp Fit R S New)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(YcIY start u M B(reached_trans _ _ _ _ _ _ At Init))as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v&final&Read&_&To&Phase& ->).
set(head:=set_var(strlit "i")v u)in*.
change(evaluate(Seq YtR index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(YtR,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfU YtR eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(LocalHead:reached(Yh guestFn_build_mpt_indexed)s YtR head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply reached_trans;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya head(strlit "i")(n2w 0))by(injection Read as<-;unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)by(intros key[<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
destruct Call as(_&Arr0&N0&Bound&Size&V0).
destruct(YcgX s head mark arr n(conj Hp(conj Arr0(conj N0(conj Bound(conj Size V0)))))Keys Old)as(Ah&Nh&Vh).
assert(Hm:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:typed_root_handle head mark)by(apply join_indexed_root_fields;[exact(YcKc u mark Owned)|exact(empty_index_root_fields head mark Owned)]).
assert(HeldHead:holds frame(memory head)).
{ apply(holds_local frame(memory s)(memory head));[|exact Held];intros a Cell;apply Old;destruct(Cells a Cell)as(_&Small&_);lia. }
destruct(YdSY input ctxt s0 k head post mark arr n frame D Head Hm Typed Ah Nh Bound Size Vh Order ltac:(intros a Cell;destruct(Cells a Cell)as(_&Small&KeyBefore&_);exact(conj Small KeyBefore))HeldHead Loop)as(Tree&HeldPost).
assert(Handle:Ya post(strlit "m")mark)by(unfold Ya;rewrite(Ybg(strlit "m")YtR eq_refl head post None Loop Logic.I);exact Hm).
assert(EndFrame:Ycwu post final mark dst).
{ apply(YdSV index_root_tail post post final mark mark dst mark ret(path_mapped _ _ _ _ M Post) (N.le_refl _) (YcgG start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _)Tree Handle);try assumption.
- unfold Ya;rewrite(Ybg(strlit "out")YtR eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybg(strlit "mark")YtR eq_refl head post None Loop Logic.I);exact Mark. }
change(holds frame(memory final));apply(holds_local frame(memory post)(memory final));[|exact HeldPost].
intros a Cell;destruct(Cells a Cell)as(Base&Small&_&Apart);apply EndFrame;try assumption;lia.
Qed.
End QagP.
Module QagQ.
Import Base Classical.
Import finite_map.
Import extra.
Import panSem.
Import Ast.
Import QN.
Lemma YdSa {F}(s:state 64 F)f(vs:list(panSem.v 64))ps fn sh b ls rt:code s=Yi ->FLOOKUP Yi f=Some(ps,(fn,sh)) ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->b=fn/\ls=FEMPTY|++list.ZIP(List.map fst ps,vs) /\rt=sh.
Proof.
intros C Decl L;unfold lookup_code in L;rewrite C,Decl in L;destruct(_&&_)%bool in L;[injection L;auto|discriminate L].
Qed.
End QagQ.
Module QagR.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QagP QTl Qaf QN QT QJ QU Qe0 QaA Qdi QaS9 Qae QaQ QG QQ Qb6 Qcy Qaw QaY Qan Qah QS9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QagQ.
Local Lemma YdSb {A B}(f:A->option B)x y z c vs:f z=Some c ->OPT_MMAP f[x;y;z]=Some vs ->exists a b,vs=[a;b;c].
Proof. intros Z;cbn[OPT_MMAP];rewrite Z;destruct(f x), (f y);try discriminate;intros[= <-];eauto. Qed.
Theorem YdSc input ctxt s0 k s t x y out dst hp frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->let args:=[x;y;Var Local out]in reached QG.entry_call start(discard "build_mpt_indexed" args)s -> (forall ls,QJ.entry_call s(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->YdQR start(set_locals ls(dec_clock s))) ->Ya s out dst ->Yn s hp ->w2n dst+32<=dimword 64 -> (forall a,cells frame a ->w2n YG<=w2n a/\w2n a+16<=w2n hp/\ Y2w start a/\ (w2n a+8<=w2n dst \/w2n dst+32<=w2n a)) ->holds frame(memory s) ->evaluate(discard "build_mpt_indexed" args,s)=(None,t) ->holds frame(memory t) /\Yn t hp.
Proof.
intros D start Sites args Site Inputs Out Hp Dest Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(Yfa _ M(Yaa _ _ _ D)(Yfb _(proj1 M)Sites))as(Prior&Saved).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&body&ls&rt&val&z&A&Look&Body&_& ->).
destruct(YdSb(eval s)x y(Var Local out)_ _ Out A)as(v&w& ->).
assert(E:QJ.entry_call s(strlit "build_mpt_indexed")args body ls rt)by(exists[v;w;ValWord dst];exact(conj A(conj Look(YkD _ _ _ _ Run)))).
destruct(YdSa s _ _ _ _ _ _ _ _ C builder_decl Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Inputs _ E)as(mark&arr&n&Call&Order&Cap).
pose proof(proj1 Call)as H;change(Yn s mark)in H;unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(At:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry)by(eapply reached_child;[exact Site|apply called_run with(rt:=One);exact E]).
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[|exact(Ycd3 entry z hp val C Hp Body)].
exact(YdSZ input ctxt s0 k entry z hp dst 0 val arr n frame D At Prior Saved Call Order Cap O Dest Cells Held Body(N.le_0_l _)).
Qed.
End QagR.
Module QagS.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QaB QQ Qbe Qgh Qaa Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qfe QaY QaD1 Qeu Ql3 QaA Qix Qgh.
Definition finish_list_tail:=match Yh guestFn_rlp_finish_list with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition finish_copy_dst:exp 64:=Op asm.Add[loc "dst";loc "hl"].
Definition finish_copy_source:exp 64:=Op asm.Add[loc "dst";Const(n2w 9)].
Import QaSF Q8l Qa7x Qa1.
Theorem YdSd {F}(s t:state 64 F)dst h n ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "hl")(n2w h) ->Ya s(strlit "payload")(n2w n) ->1<=h<=9 ->w2n dst+9+n+32<dimword 64 ->evaluate(finish_list_tail,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(h+n)) /\globals t=globals s/\Yeh s t(w2n dst)(9+n).
Proof.
intros M D H P B Fit E.
set(copy:=discard "memcpy"[finish_copy_dst;finish_copy_source;loc "payload"]).
set(header:=discard "rlp_encode_list_header"[loc "dst";loc "payload"]).
change(evaluate(Seq copy(Seq header(panLang.Return(Op asm.Add[loc "hl";loc "payload"]))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaG copy _ _ _ _ eq_refl E)as(u&Copy&R).
destruct(YaG header _ _ _ _ eq_refl R)as(v&Header&End).
assert(A:eval s finish_copy_dst=Some(ValWord(dst+n2w h)%w))by(unfold finish_copy_dst;cbn[eval OPT_MMAP loc];rewrite D,H;change(Some(ValWord(dst+(n2w h+n2w 0))%w)=Some(ValWord(dst+n2w h)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Pos:w2n(dst+n2w h)%w=w2n dst+h)by(apply Yq;lia).
destruct(Qix.copy_call_range s u finish_copy_dst finish_copy_source(loc "payload")_ n(proj1 M)A P ltac:(lia)ltac:(lia)Copy)as(Lu&W).
assert(Gu:globals u=globals s)by(exact(globals_check_sound _ YC2 copy eq_refl s u _(proj1 M)Copy)).
pose proof(YI _ _ _ _ Copy M)as Mu.
destruct(YbP _ _ _ _ _ Header Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval u)[loc "dst";loc "payload"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Lu,D,P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>destruct(Ybgk entry z dst val(proj1 Mu)eq_refl ltac:(lia)Call)as(k&K&_&Gz&Z)end.
assert(Rv:eval(set_locals(locals u)z)(Op asm.Add[loc "hl";loc "payload"])=Some(ValWord(n2w(h+n)))).
{ cbn[eval OPT_MMAP loc set_locals locals];rewrite Lu,H,P;change(Some(@ValWord 64(n2w h+(n2w n+n2w 0))%w)=Some(ValWord(n2w(h+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(YmR _ _ _ _ _ Rv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans Gz Gu)|intros a Outside;change(memory z a=memory s a);rewrite Z by(cbn[set_locals dec_clock]in*;lia);apply W;lia]].
Qed.
Theorem YdSe {F}(s t:state 64 F)dst n ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_end")(dst+n2w(9+n))%w ->w2n dst+9+n+32<dimword 64 ->evaluate(Yh guestFn_rlp_finish_list,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(YkZ(n2w n)+n)) /\globals t=globals s/\Yeh s t(w2n dst)(9+n).
Proof.
intros M D P Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&V&E& ->).
cbn[eval OPT_MMAP]in V;rewrite P,D in V.
change(Some(ValWord((dst+n2w(9+n))-(dst+n2w 9))%w)=Some v)in V.
rewrite<-word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_SUB2 in V;injection V as<-.
set(st:=set_var(strlit "payload")(ValWord(n2w n))s)in E.
assert(Pay:Ya st(strlit "payload")(n2w n))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcdO st z(n2w n)finish_list_tail ret M Pay E)as(entry&fin&Tail&Mem&Gl&L&Me&Ge&We&_).
assert(Ds:Ya entry(strlit "dst")dst)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(H:Ya entry(strlit "hl")(n2w(YkZ(n2w n))))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pn:Ya entry(strlit "payload")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Pay).
destruct(YdSd entry fin dst _ n ret Me Ds H Pn(YbHf _)Fit Tail)as(R&G&Out).
split;[exact R|split;[exact(eq_trans Gl(eq_trans G Ge))|intros a Outside;change(memory z a=memory s a);rewrite Mem,Out by exact Outside;exact(f_equal(fun m=>m a)We)]].
Qed.
End QagS.
Module QagT.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbe Q1N.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qa7x QagS Q8l.
Definition older_words {F}(s t:state 64 F)floor:=forall a,w2n a+8<=floor ->memory t a=memory s a.
Lemma YdSf {F}(s u:state 64 F)a b dst endp:mapped s ->eval s a=Some(ValWord dst) ->eval s b=Some(ValWord endp) ->w2n dst+9<=w2n endp ->w2n endp+32<dimword 64 ->evaluate(YQj(strlit "rlp_finish_list")[a;b],s)=(None,u) ->exists size,Ya u(strlit "w")(n2w size) /\1<=size/\w2n dst+size<=w2n endp/\ globals u=globals s/\older_words s u(w2n dst) /\ forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M A B Lo Fit Call;destruct(YbFD _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;rewrite A,B in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yh guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(n:=w2n endp-(w2n dst+9)).
assert(Off:9+n+w2n dst=w2n endp)by(unfold n;lia).
assert(V:(dst+n2w(9+n))%w=endp)by(rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(E:Ya entry(strlit "payload_end")(dst+n2w(9+n))%w)by(rewrite V;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdSe entry z dst n val M D E ltac:(lia)Run)as(-> &G&Mem).
pose proof(YbHf(n2w n))as Size.
exists(YkZ(n2w n)+n);split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[lia|split;[lia|split;[exact G|split;[intros addr Low;apply Mem;left;lia|]]]].
intros k K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QagT.
Module QagU.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbe Q1N.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QRl Q3O.
Import Parameters.
Import QagT.
Lemma YdSg {F} (s u:state 64 F)dest src size p:mapped s ->eval s dest=Some(ValWord p) ->w2n p+128<dimword 64 ->evaluate(YQj(strlit "rlp_encode_bytes")[dest;src;size],s)=(None,u) ->exists bytes,Ya u(strlit "w")(n2w bytes) /\1<=bytes/\w2n p+bytes<=YbHn p/\ globals u=globals s/\older_words s u(w2n p) /\ forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Fit Call;destruct(YbFD _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[w|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YOL,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of w=One)by(repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end;cbn in*;auto).
destruct w as[[n]| |];try discriminate Sh.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")n)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbHq entry z p n val M Base Nn Fit Run)as(k&Lo&Bound& -> &G&Mem).
exists k;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Lo|split;[exact Bound|split;[exact G|split;[intros a Low;apply Mem;left;exact Low|]]]].
intros key K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QagU.
Module QagV.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbe Q1N.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QRl.
Import Parameters.
Import QaCz.
Lemma YdSh {F} (s u:state 64 F)dest src width p:mapped s ->eval s dest=Some(ValWord p) ->9<=width<=55 ->w2n p+128<dimword 64 ->evaluate(YQj(strlit "rlp_encode_bytes")[dest;src;Const(n2w width)],s)=(None,u) ->Ya u(strlit "w")(n2w(1+width)) /\w2n p+(1+width)<=heapEnd+31/\ globals u=globals s/\Yeh s u(w2n p)(1+width) /\ forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Width Fit Call;destruct(YbFD _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YOL,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w width))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Id:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;lia).
destruct(Ybgd entry z p _ val M Base Nn ltac:(rewrite Id;exact Width)Fit Run)as(R&Bound&G&Mem).
rewrite Id in R,Bound,Mem;subst val;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Bound|split;[exact G|split;[exact Mem|]]];intros k K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) ;congruence.
Qed.
End QagV.
Module QagW.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbe Q1N Qaa Qda QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaZ QagV QdH QBk.
Definition YdSi:=match first_loop(Yh guestFn_encode_logs)with Some(_,p)=>p|None=>Skip end.
Definition YdSj:exp 64:=Op asm.Add[panLang.Load One(Op asm.Add[loc "log";Const(n2w 8)]);Panop Mul[loc "j";Const(n2w 32)]].
Definition YdSk:=YQj(strlit "rlp_encode_bytes")[loc "t";YdSj;Const(n2w 32)].
Definition topic_step:=Seq YdSk(Seq(Assign Local(strlit "t")(Op asm.Add[loc "t";loc "w"]))(Assign Local(strlit "j")(increment(strlit "j")(n2w 1)))).
Definition YdSl:=Cmp asm.Less(loc "j")(loc "nt").
Definition YdSm {F}(start s:state 64 F)base limit:=mapped s/\ exists ptr,Ya s(strlit "t")ptr/\ base<=w2n ptr<=limit/\ globals s=globals start/\(forall a,w2n a+8<=base ->memory s a=memory start a) /\ forall k,k<>strlit "t" ->k<>strlit "j" ->k<>strlit "w" ->FLOOKUP(locals s)k=FLOOKUP(locals start)k.
Lemma YdSn {F}(start s u:state 64 F)base limit:heapEnd+31<=limit ->limit+128<dimword 64 ->YdSm start s base limit ->evaluate(topic_step,s)=(None,u) ->YdSm start u base limit.
Proof.
intros Max Fit(M&p&P&Bound&G&Mem&Local)Run.
destruct(Ya5 _ _ _ _ Run)as(x&Call&Tail);destruct(Ya5 _ _ _ _ Tail)as(y&Advance&Inc).
destruct(YdSh s x(loc "t")YdSj 32 p M P ltac:(lia)ltac:(lia)Call)as(W&End&Gx&Writes&Kept).
assert(Px:Ya x(strlit "t")p)by(unfold Ya;rewrite Kept by discriminate;exact P).
destruct(Yc5 _ _ _ _ Advance)as(v&Read& ->);cbn[eval OPT_MMAP loc]in Read;rewrite Px,W in Read.
change(Some(ValWord(p+(n2w 33+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-.
destruct(Yc5 _ _ _ _ Inc)as(z&_& ->).
split;[exact(YI _ _ _ _ Run M)|exists(p+n2w 33)%w].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Yq by lia;lia|split;[exact(eq_trans Gx G)|split]].
- intros a A;change(memory x a=memory start a);rewrite Writes by(left;lia);apply Mem,A.
- intros k Kt Kj Kw;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with|- context[if ?test then _ else _]=>destruct test;try congruence end;rewrite Kept by assumption;apply Local;assumption.
Qed.
Theorem YdSo {F}(s t:state 64 F)p limit:mapped s ->Ya s(strlit "t")p ->w2n p<=limit ->heapEnd+31<=limit ->limit+128<dimword 64 ->evaluate(While YdSl topic_step,s)=(None,t) ->YdSm s t(w2n p)limit.
Proof.
intros M P Bound Max Fit;apply(Ybnu(fun u=>YdSm s u(w2n p)limit)YdSl topic_step).
- reflexivity.
- intros;assumption.
- intros;eapply YdSn;eassumption.
- split;[exact M|exists p;repeat split;try assumption;try lia;intros;reflexivity].
Qed.
End QagW.
Module QagX.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbe Q1N Qaa Qda QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q3O.
Import Parameters.
Import QaZ Q3O QagT QagU QdH.
Definition YdSp k src:prog 64:=Assign Local(strlit k)(Op asm.Add[loc src;loc "w"]).
Lemma YdSq {F} k src(s t:state 64 F)p n:Ya s(strlit src)p ->Ya s(strlit "w")(n2w n) ->evaluate(YdSp k src,s)=(None,t) ->t=set_var(strlit k)(ValWord(p+n2w n)%w)s.
Proof.
intros P W E;destruct(Yc5 _ _ _ _ E)as(v&Read& ->);cbn[eval OPT_MMAP loc]in Read;rewrite P,W in Read.
change(Some(ValWord(p+(n2w n+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-;reflexivity.
Qed.
Definition Y5L n:=panLang.Load One(Op asm.Add[loc "log";Const(n2w n)]).
Definition YdSr a b:=YQj(strlit "rlp_finish_list")[loc a;loc b].
Definition YdSs:=YQj(strlit "rlp_encode_bytes")[loc "r";Y5L 24;Y5L 32].
Definition YdSt:=Seq(YdSr "tstart" "t")(Seq(YdSp "r" "tstart") (Seq YdSs(Seq(YdSp "r" "r")(Seq(YdSr "q" "r")(Seq(YdSp "q" "q") (Assign Local(strlit "i")(increment(strlit "i")(n2w 1)))))))).
Fixpoint YaPU(p:prog 64):option(prog 64):=match p with|Dec _ _ _ q|DecCall _ _ _ _ q=>YaPU q|Seq(While _ _)q=>Some q|Seq _ q=>YaPU q|_=>None end.
Theorem YdSu {F}(s t:state 64 F)row topics endp:mapped s ->Ya s(strlit "q")row ->Ya s(strlit "tstart")topics ->Ya s(strlit "t")endp ->w2n row+9<=w2n topics ->w2n topics+9<=w2n endp ->w2n endp<=heapEnd+40 ->evaluate(YdSt,s)=(None,t) ->exists q,Ya t(strlit "q")q/\w2n row<=w2n q<=heapEnd+49/\globals t=globals s/\older_words s t(w2n row).
Proof.
intros M Q T E R0 R1 Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ Run)as(a&Finish&Tail);destruct(Ya5 _ _ _ _ Tail)as(b&Inc&Tail2).
destruct(YdSf s a(loc "tstart")(loc "t")topics endp M T E R1 ltac:(lia)Finish)as(n&Wa&N&End&Ga&A&La).
assert(Ta:Ya a(strlit "tstart")topics)by(unfold Ya;rewrite La by discriminate;exact T).
pose proof(YdSq "r" "tstart" _ _ _ _ Ta Wa Inc)as ->;set(pa:=(topics+n2w n)%w);set(b:=set_var(strlit "r")(ValWord pa)a)in*.
assert(B:Ya b(strlit "r")pa)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pa:w2n pa=w2n topics+n)by(unfold pa;apply Yq;lia).
assert(Qb:Ya b(strlit "q")row)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact Q).
destruct(Ya5 _ _ _ _ Tail2)as(c&Data&Tail3);destruct(Ya5 _ _ _ _ Tail3)as(d&Inc2&Tail4).
assert(Ma:mapped a)by exact(YI _ _ _ _ Finish M).
destruct(YdSg b c(loc "r")(Y5L 24)(Y5L 32)pa Ma B ltac:(lia)Data)as(k&Wc&K&Bound&Gc&C&Lc).
unfold YbHn in Bound.
assert(Rc:Ya c(strlit "r")pa)by(unfold Ya;rewrite Lc by discriminate;exact B).
pose proof(YdSq "r" "r" _ _ _ _ Rc Wc Inc2)as ->;set(pc:=(pa+n2w k)%w);set(d:=set_var(strlit "r")(ValWord pc)c)in*.
assert(Pc:w2n pc=w2n pa+k)by(unfold pc;apply Yq;lia).
assert(Rd:Ya d(strlit "r")pc)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Qd:Ya d(strlit "q")row)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Qb).
destruct(Ya5 _ _ _ _ Tail4)as(e&Compact&Tail5);destruct(Ya5 _ _ _ _ Tail5)as(f&Inc3&Inc4).
destruct(YdSf d e(loc "q")(loc "r")row pc(YI _ _ _ _ Data Ma)Qd Rd ltac:(lia)ltac:(lia)Compact)as(h&We&H&Ce&Ge&Keep&Le).
assert(Qe:Ya e(strlit "q")row)by(unfold Ya;rewrite Le by discriminate;exact Qd).
pose proof(YdSq "q" "q" _ _ _ _ Qe We Inc3)as ->;destruct(Yc5 _ _ _ _ Inc4)as(z&_& ->).
exists(row+n2w h)%w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Yq by lia;lia|split;[exact(eq_trans Ge(eq_trans Gc Ga))|]].
intros addr Low;change(memory e addr=memory s addr);rewrite Keep by lia;change(memory c addr=memory s addr);rewrite C by lia;apply A;lia.
Qed.
End QagX.
Module QagY.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbe Qaa Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QRl.
Import Parameters.
Import QaZ QRl QagT QdH QaC QagX QagW QaCz.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Theorem YdSv {F}(s t:state 64 F)q:mapped s ->Ya s(strlit "q")q ->w2n q<=heapEnd+49 ->evaluate(YdSi,s)=(None,t) ->exists next,Ya t(strlit "q")next/\w2n q<=w2n next<=heapEnd+49/\globals t=globals s/\older_words s t(w2n q).
Proof.
intros M Q Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(Yd3 _ _ _ _ _ _ Run)as(logval&z&_&Run1& ->).
destruct(Yd3 _ _ _ _ _ _ Run1)as(r&z1&Read&Run2& ->).
set(u:=set_var(strlit "log")logval s)in*.
assert(Qu:Ya u(strlit "q")q)by(unfold u;at_words).
change(eval u(increment(strlit "q")(n2w 9))=Some r)in Read;rewrite(Ybj _ _ _ _ Qu)in Read;injection Read as<-.
set(r:=(q+n2w 9)%w);set(b:=set_var(strlit "r")(ValWord r)u)in*.
assert(R:w2n r=w2n q+9)by(unfold r;apply Yq;lia).
destruct(Yhn _ _ _ _ _ _ _ Run2)as(vs&pc&ls&sh&val&mid&last&Args&Look&Call&Tail& ->).
change(OPT_MMAP(eval b)[loc "r";Y5L 0;Const(n2w 20)]=Some vs)in Args.
assert(Rb:Ya b(strlit "r")r)by(unfold b;at_words).
cbn[OPT_MMAP]in Args;change(eval b(loc "r")=Some(ValWord r))in Rb;rewrite Rb in Args;destruct(eval b(Y5L 0))as[src|]in Args;[|discriminate Args];injection Args as<-.
assert(Mb:mapped b)by exact M.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YOL,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code ?cd _ _=_=>change cd with(code b)in Look end;unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")r)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybgd entry mid r(n2w 20)val M D Nn ltac:(change(9<=20<=55);lia)ltac:(lia)Call)as(Val&Fit&G&W).
change(val=ValWord(n2w 21))in Val;subst val;change(w2n r+21<=heapEnd+31)in Fit.
set(c:=set_var(strlit "w")(ValWord(n2w 21))(set_locals(locals b)mid))in*.
destruct(Ya5 _ _ _ _ Tail)as(d&Advance&Decl).
assert(Rc:Ya c(strlit "r")r)by(unfold c,b;at_words).
assert(Wc:Ya c(strlit "w")(n2w 21))by(unfold c;at_words).
pose proof(YdSq "r" "r" c d r 21 Rc Wc Advance)as ->.
set(ts:=(r+n2w 21)%w);set(d:=set_var(strlit "r")(ValWord ts)c)in*.
assert(Ts:w2n ts=w2n r+21)by(unfold ts;apply Yq;lia).
destruct(Yd3 _ _ _ _ _ _ Decl)as(v&z2&V&Decl2& ->);assert(Vr:Ya d(strlit "r")ts)by(unfold d;at_words).
change(FLOOKUP(locals d)(strlit "r")=Some v)in V;rewrite Vr in V;injection V as<-.
set(e:=set_var(strlit "tstart")(ValWord ts)d)in*.
destruct(Yd3 _ _ _ _ _ _ Decl2)as(v&z3&V&Decl3& ->).
assert(Re:Ya e(strlit "r")ts)by(unfold e;at_words).
change(eval e(increment(strlit "r")(n2w 9))=Some v)in V;rewrite(Ybj _ _ _ _ Re)in V;injection V as<-.
set(ptr:=(ts+n2w 9)%w);set(f:=set_var(strlit "t")(ValWord ptr)e)in*.
destruct(Yd3 _ _ _ _ _ _ Decl3)as(nt&z4&_&Decl4& ->).
destruct(Yd3 _ _ _ _ _ _ Decl4)as(j&z5&_&Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq(While YdSl topic_step)YdSt,head)=(None,z5))in Both.
destruct(Ya5 _ _ _ _ Both)as(v&Loop&Finish).
assert(Ptr:w2n ptr=w2n ts+9)by(unfold ptr;apply Yq;lia).
assert(Hp:Ya head(strlit "t")ptr)by(unfold head,f;at_words).
assert(Ht:Ya head(strlit "tstart")ts)by(unfold head,f,e;at_words).
assert(Hq:Ya head(strlit "q")q)by(unfold head,f,e,d,c,b,u;at_words).
assert(Mh:mapped head)by exact(YI _ _ _ _ Call M).
destruct(YdSo head v ptr(heapEnd+40)Mh Hp ltac:(lia)ltac:(lia)ltac:(lia)Loop)as(Mv&endp&End&Interval&Gv&Mem&Local).
assert(Qv:Ya v(strlit "q")q)by(unfold Ya;rewrite Local by discriminate;exact Hq).
assert(Tv:Ya v(strlit "tstart")ts)by(unfold Ya;rewrite Local by discriminate;exact Ht).
destruct(YdSu v z5 q ts endp Mv Qv Tv End ltac:(lia)ltac:(lia)ltac:(lia)Finish)as(next&Result&Bound&Gz&Old).
exists next;split;[repeat(apply YcJ;[discriminate|]);exact Result|split;[exact Bound|split;[exact(eq_trans Gz(eq_trans Gv G))|]]].
intros a Low;change(memory z5 a=memory s a);rewrite Old,Mem by lia;change(memory mid a=memory s a);apply W;left;lia.
Qed.
End QagY.
Module QagZ.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qbe Qaa Qda QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaZ QagT QdH QaC QBk.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagY.
Import ast.
Definition YdSw:=match first_loop(Yh guestFn_add_to_bloom)with Some(_,p)=>p|None=>Skip end.
Definition YdSx:=Cmp asm.Less(loc "idx")(Const(n2w 6)).
Lemma YdSy {F}(s t:state 64 F)bloom:Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->evaluate(YdSw,s)=(None,t) ->Ya t(strlit "bloom")bloom/\older_words s t(w2n bloom).
Proof.
intros B Fit Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(bit&z&_&Run1& ->).
destruct(Yd3 _ _ _ _ _ _ Run1)as(index&z1&_&Run2& ->).
destruct(Yd3 _ _ _ _ _ _ Run2)as(byte&z2&Shift&Run3& ->).
lazymatch type of Shift with eval ?st _=_=>set(u:=st)in*end.
change(eval u(panLang.Shift ast.Lsr(loc "bit_index")(Const(n2w 3)))=Some byte)in Shift.
cbn[eval loc]in Shift;unfold u in Shift;cbn[set_var set_locals locals]in Shift;rewrite FLOOKUP_UPDATE in Shift.
destruct index as[[w]| |];try discriminate Shift;injection Shift as<-.
set(offset:=word_lsr w 3).
assert(Range:w2n offset<=2305843009213693951)by(unfold offset;rewrite w2n_lsr;change(w2n w/8<=2305843009213693951);pose proof(w2n_lt w)as Bound;change(w2n w<18446744073709551616)in Bound;lia).
destruct(Yd3 _ _ _ _ _ _ Run3)as(bv&z3&_&Stage& ->).
lazymatch type of Stage with evaluate(_,?st)=_=>set(head:=st)in*end.
destruct(Ya5 _ _ _ _ Stage)as(a&Store&Advance);destruct(Yc5 _ _ _ _ Advance)as(v&_& ->).
assert(Bh:Ya head(strlit "bloom")bloom)by(unfold head,u;at_words).
assert(Off:Ya head(strlit "byte_index")offset)by(unfold head,u,offset;at_words).
assert(Addr:eval head(Op asm.Add[loc "bloom";loc "byte_index"])=Some(ValWord(bloom+offset)%w))by(cbn[eval loc OPT_MMAP];rewrite Bh,Off;change(Some(ValWord(bloom+(offset+n2w 0))%w)=Some(ValWord(bloom+offset)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Room:w2n bloom+w2n offset<dimword 64)by(assert(Phys:heapEnd+2305843009213693951<dimword 64)by(vm_compute;reflexivity);lia).
assert(Pos:w2n(bloom+offset)%w=w2n bloom+w2n offset)by(rewrite<-(n2w_w2n offset)at 1;apply Yq;lia).
destruct(YG3 _ _ _ _ _(w2n bloom+w2n offset)1 Addr ltac:(lia)Store)as(L&_&W).
split;[repeat(apply YcJ;[discriminate|]);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Bh|].
intros a' Low;change(memory a a'=memory s a');apply W;left;lia.
Qed.
Theorem YdSz {F}(s t:state 64 F)bloom:Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->evaluate(While YdSx YdSw,s)=(None,t) ->older_words s t(w2n bloom).
Proof.
intros B Fit Run;assert(Inv:Ya t(strlit "bloom")bloom/\older_words s t(w2n bloom)).
{ refine(Ybnu(fun u=>Ya u(strlit "bloom")bloom/\older_words s u(w2n bloom))YdSx YdSw eq_refl(fun _ H=>H)_ s t _ Run).
- intros u v(U&Old)E;destruct(YdSy u v bloom U Fit E)as(V&W);split;[exact V|intros a Low;rewrite W by exact Low;apply Old,Low].
- split;[exact B|intros a _;reflexivity]. }
exact(proj2 Inv).
Qed.
End QagZ.
Module Qaga.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QaB QQ Qbe Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qfe QaY QaA.
Import Parameters.
Import QdH.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagY Qd0 QaN QaA Qa1.
Import ast.
Import Qae QagZ QaIF QaSJ Qad QaID QDB QgF QcB QaQ QaY Qvb.
Definition YdT0:=discard "keccak256"[loc "entry";loc "n";loc "h"].
Lemma YdT1 {F}(s t:state 64 F)st pad front dst n:mapped s ->Yb5 s st pad front ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "h")dst ->n<dimword 64 ->w2n dst+32<=dimword 64 ->evaluate(YdT0,s)=(None,t) ->forall a,w2n front<=w2n a ->w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M(St&Pad&Al&Ap&Sp&Pf)Nn Out Fit Room Call.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
change(OPT_MMAP(eval s)[loc "entry";loc "n";loc "h"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Nn,Out in Args.
destruct(FLOOKUP(locals s)(strlit "entry"))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
intros a High Low;lazymatch type of Run with evaluate(_,?entry)=_=>apply(Ybnf entry z st pad dst n val(proj1 M)St Pad eq_refl eq_refl Fit Al Ap ltac:(pose proof(w2n_lt front);lia)ltac:(pose proof(w2n_lt front);lia)Room Run(Yjx a(memory entry a)))end.
- unfold YzR,YiR,Yok;cbn[Yjx cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem YdT2 {F}(s t:state 64 F)hp bloom st pad front n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s st pad front ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->evaluate(Yh guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->forall a,w2n front<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n bloom ->memory t a=memory s a.
Proof.
intros M Heap Fit Layout Nn Small B Cap Run.
destruct(Yc5z _ _ _ hp ret M Heap Run)as(b&fin&Mb&Lb&Data&Alloc&End).
assert(Gb:globals b=globals s)by exact(f_equal snd Data).
assert(Hb:Yn b hp)by(unfold Yn;rewrite Gb;exact Heap).
destruct(YcdU b fin(strlit "h")(Const(n2w 32))_ 32 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity)eq_refl Alloc)as(c&last&Mc&Lc&Mem&Hc&Room&Top&Body&Last&_&Gc).
destruct(YaG YdT0 _ _ _ _ eq_refl Body)as(u&Hash&Tail).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact Nn).
assert(Bc:Ya c(strlit "bloom")bloom)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact B).
assert(Dst:Ya c(strlit "h")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(LayoutC:Yb5 c st pad front)by(unfold Yb5 in*;rewrite Gc,Gb,!FLOOKUP_UPDATE;exact Layout).
pose proof(YdT1 c u st pad front hp n Mc LayoutC Nc Dst Small ltac:(change(w2n(n2w 32:word 64))with 32 in*;pose proof(w2n_lt Yy);lia)Hash)as W.
assert(Bu:Ya u(strlit "bloom")bloom)by(unfold Ya;rewrite(Ybg(strlit "bloom")YdT0 eq_refl _ _ _ Hash Logic.I);exact Bc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx&z&_&Both& ->).
set(head:=set_var(strlit "idx")idx u)in*;assert(Bh:Ya head(strlit "bloom")bloom)by(unfold head;at_words).
destruct(YdO(While YdSx YdSw)_ head z ret(fun a b w E=>YfU(While YdSx YdSw)eq_refl a b _ E)Both)as(v&Loop&Tail2).
destruct(YaG Yc5q _ _ _ _ eq_refl Tail2)as(e&Release&R).
pose proof(YI _ _ _ _ Hash Mc)as Mu;pose proof(YI _ head _ _ Loop Mu)as Mv.
pose proof(Yc5s v e(proj1 Mv)Release)as Rel;pose proof(return_state _ _ _ _ R)as ->.
intros a High Low Older;rewrite End,Last;change(memory e a=memory s a);rewrite Rel,(YdSz head v bloom Bh Cap Loop a Older);change(memory u a=memory s a);rewrite W,Mem by assumption;exact(f_equal(fun x=>fst x a)Data).
Qed.
End Qaga.
Module Qagb.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QaB QQ Qbe Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import Parameters.
Import QdH QBk.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagY Qd0 QaN QaA Qa1.
Import ast.
Import Qae QagZ QaSJ Qad QaID QcB QaQ Qvb Qaga QpL Qag QmQ.
Lemma YdT3 {F}(s t:state 64 F)hp:Ya s(strlit "mark")hp ->evaluate(While YdSx YdSw,s)=(None,t) ->Ya t(strlit "mark")hp.
Proof.
intros H;apply(Ybnu(fun u=>Ya u(strlit "mark")hp)YdSx YdSw eq_refl(fun _ I=>I));[|exact H].
intros u v U E;pose proof(YqD(strlit "mark")YdSw 0 eq_refl u hp U)as Keep;rewrite E in Keep;cbn[Ywl]in Keep;rewrite(proj1 WORD_ADD_0)in Keep;exact Keep.
Qed.
Theorem YdT4 {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->Yn t hp.
Proof.
intros M H Fit Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&mid&last&Args&Look&Mark&Alloc& ->).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Mark with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),en)=(Some(panSem.Return val),mid))in Mark end.
rewrite evaluate_eqn in Mark;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Mark;unfold Yn in H;rewrite H in Mark;destruct(_<=?_)in Mark;[injection Mark as<- <-|discriminate Mark].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mk:Ya b(strlit "mark")hp)by(unfold b;at_words).
destruct(YcdU b last(strlit "h")(Const(n2w 32))_ 32 hp ret M H Fit ltac:(vm_compute;reflexivity)eq_refl Alloc)as(c&fin&Mc&Lc&_&_&_&_&Body&_&G&_).
assert(Kc:Ya c(strlit "mark")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;exact Mk).
destruct(YaG YdT0 _ _ _ _ eq_refl Body)as(u&Hash&Tail).
assert(Ku:Ya u(strlit "mark")hp)by(unfold Ya;rewrite(Ybg(strlit "mark")YdT0 eq_refl _ _ _ Hash Logic.I);exact Kc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx&z&_&Both& ->);set(head:=set_var(strlit "idx")idx u)in*.
assert(Kh:Ya head(strlit "mark")hp)by(unfold head;at_words).
destruct(YdO(While YdSx YdSw)_ head z ret(fun a b w E=>YfU(While YdSx YdSw)eq_refl a b _ E)Both)as(v&Loop&Tail2).
destruct(YaG Yc5q _ _ _ _ eq_refl Tail2)as(e&Rel&R).
pose proof(YI _ _ _ _ Hash Mc)as Mu;pose proof(YI _ head _ _ Loop Mu)as Mv.
destruct(YbVx v e hp(proj1 Mv)(YdT3 head v hp Kh Loop)Rel)as(_&_&Store).
pose proof(return_state _ _ _ _ R)as ->;unfold Yn;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;change(FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord hp));rewrite Store,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YdT5 {F}(s t:state 64 F)st pad front ret:code s=Yi ->Yb5 s st pad front ->evaluate(Yh guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->Yb5 t st pad front.
Proof.
intros C(St&Pad&Bounds)Run;destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(A&B).
pose proof(Yao _ _ A(Yh guestFn_add_to_bloom,s)C eq_refl _ _ Run)as S.
pose proof(Yao _ _ B(Yh guestFn_add_to_bloom,s)C eq_refl _ _ Run)as P.
unfold Yb5;rewrite S,P;auto.
Qed.
End Qagb.
Module Qagc.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QaB QQ Qbe Qda QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaA.
Import Parameters.
Import QaZ QdH QaC QBk.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagY Qd0 QaA Qa1.
Import ast.
Import Qae QagZ Qad QcB QaQ QaY Qvb Qaga Qagb Qre.
Section Bloom.
Context {F:Type}(origin:state 64 F)(hp out st pad front addr:word 64).
Hypothesis Hi:w2n hp<=w2n Yy.
Hypothesis Cap:w2n out<=heapEnd.
Hypothesis High:w2n front<=w2n addr.
Hypothesis Hlow:w2n addr+8<=w2n hp.
Hypothesis Olow:w2n addr+8<=w2n out.
Definition bloom_inv(s:state 64 F):=mapped s/\Ya s(strlit "out")out/\Yn s hp/\ Yb5 s st pad front/\memory s addr=memory origin addr.
Definition bloom_safe p:=forall(s t:state 64 F),bloom_inv s ->evaluate(p,s)=(None,t) ->bloom_inv t.
Lemma bloom_set s k v:k<>strlit "out" ->bloom_inv s ->bloom_inv(set_var k v s).
Proof.
intros Diff(M&O&H&S&W);split;[exact M|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|auto]].
Qed.
Lemma bloom_leave s t k:k<>strlit "out" ->bloom_inv t ->bloom_inv(YcX s t k).
Proof.
intros Diff(M&O&H&S&W);split;[exact M|split;[apply YcJ;assumption|auto]].
Qed.
Lemma bloom_dec k sh e q:k<>strlit "out" ->bloom_safe q ->bloom_safe(Dec k sh e q).
Proof. intros K Step s t Inv Run;destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&_&Tail& ->);apply bloom_leave;[exact K|apply(Step _ _(bloom_set _ _ _ K Inv)Tail)]. Qed.
Lemma bloom_seq p q:bloom_safe p ->bloom_safe q ->bloom_safe(Seq p q).
Proof. intros P Q s t Inv Run;destruct(Ya5 _ _ _ _ Run)as(u&A&B);exact(Q _ _(P _ _ Inv A)B). Qed.
Lemma bloom_while g p:ordinary_with_bytes p=true ->bloom_safe p ->bloom_safe(While g p).
Proof. intros Safe Step;exact(Ybnu bloom_inv g p Safe(fun _ H=>H)Step). Qed.
Lemma bloom_assign k e:k<>strlit "out" ->bloom_safe(Assign Local k e).
Proof. intros K s t Inv Run;destruct(Yc5 _ _ _ _ Run)as(v&_& ->);apply bloom_set;assumption. Qed.
Lemma bloom_add src width:width<dimword 64 ->bloom_safe(discard "add_to_bloom"[loc "out";src;Const(n2w width)]).
Proof.
intros Small s t(M&O&H&S&W)Call;pose proof(YI _ _ _ _ Call M)as Mt.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
change(OPT_MMAP(eval s)[loc "out";src;Const(n2w width)]=Some vs)in Args;cbn[OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s src)as[v|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "add_to_bloom")=Some([(strlit "bloom",One);(strlit "entry",One);(strlit "n",One)],(Yh guestFn_add_to_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(B:Ya entry(strlit "bloom")out)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w width))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[exact Mt|split;[exact O|split;[exact(YdT4 entry z hp val M H Hi Run)|split;[exact(YdT5 entry z st pad front val(proj1 M)S Run)|]]]].
exact(eq_trans(YdT2 entry z hp out st pad front width val M H Hi S Nn Small B Cap Run addr High Hlow Olow)W).
Qed.
Definition bloom_log_row:=match first_loop(Yh guestFn_logs_bloom)with Some(_,p)=>p|None=>Skip end.
Definition bloom_rows:=While(Cmp asm.Less(loc "i")(loc "n"))bloom_log_row.
Lemma checked_bloom_rows:bloom_safe bloom_rows.
Proof.
unfold bloom_rows,bloom_log_row;cbn[first_loop Yh guestFn_logs_bloom body].
repeat first[apply bloom_while;[reflexivity|]|apply bloom_dec;[discriminate|]|apply bloom_seq|apply bloom_assign;discriminate|apply bloom_add;vm_compute;reflexivity].
Qed.
End Bloom.
Theorem YdT6 {F}(s t:state 64 F)hp out st pad front ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s st pad front ->Ya s(strlit "out")out ->w2n out<=heapEnd ->evaluate(Yh guestFn_logs_bloom,s)=(Some(panSem.Return ret),t) ->forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->w2n addr+8<=w2n out ->memory t addr=memory s addr.
Proof.
intros M H Hi S O Cap Run addr High Low Old.
destruct(YaG(YHF(loc "out")(Const(n2w 256)))_ _ _ _ eq_refl Run)as(u&Clear&Tail).
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YRw s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&W).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(n&z&_&Run1& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&_&Run2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(i&z2&_&Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in*end.
destruct(YdO bloom_rows _ head z2 ret(fun a b w E=>YfU bloom_rows eq_refl a b _ E)Both)as(v&Loop&Done).
pose proof(return_state _ _ _ _ Done)as ->.
assert(Mu:mapped u)by exact(YI _ _ _ _ Clear M).
assert(Bh:Ya head(strlit "out")out)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O).
assert(Hh:Yn head hp)by(change(Yn u hp);unfold Yn;rewrite G;exact H).
assert(Sh:Yb5 head st pad front)by(change(Yb5 u st pad front);unfold Yb5;rewrite G;exact S).
assert(Init:bloom_inv s hp out st pad front addr head)by(split;[exact Mu|split;[exact Bh|split;[exact Hh|split;[exact Sh|apply W;left;exact Old]]]]).
exact(proj2(proj2(proj2(proj2(checked_bloom_rows s hp out st pad front addr Hi Cap High Low Old head v Init Loop))))).
Qed.
End Qagc.
Module Qagd.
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
Import QaM Qwt Qav Qbs Qan QmQ QcB Qmo QG Qlc.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav.
Import alignment.
Import Qu3 Qan QmQ QcB Qlc QaQ.
Definition YdT7(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "logs_bloom")|_=>false end.
Lemma YdT8:forallb(YaD YdT7 YL6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdT9 {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site YdT7 YL6 a=true ->YdT7 p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaR _ _ YdT8 _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YdTA {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YdT7 p=true ->reached QG.entry_call s p u ->Yb5 u YcZ YcY YG.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YdT9 YgO _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YdT9 YnI _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YdT9 Yn3 _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(YbLQ entry a b c M Base Mem Sha Sponge p u T3).
Qed.
End Qagd.
Module Qage.
Import extra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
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
Import QaM Qwt Qan QG Qlc.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qae Qad.
Import alignment.
Import Qan Qlc Qagc QaQ QaA Qda QaY Qagd Qac QagQ.
Theorem YdTB {F}(start s t:state 64 F)expr out hp frame:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(discard "logs_bloom"[expr;loc "bloom"])s ->Ya s(strlit "bloom")out ->Yn s hp ->w2n hp<=w2n Yy ->w2n out<=heapEnd -> (forall a,cells frame a ->w2n YG<=w2n a/\w2n a+8<=w2n hp/\w2n a+8<=w2n out) ->holds frame(memory s) ->evaluate(discard "logs_bloom"[expr;loc "bloom"],s)=(None,t) ->holds frame(memory t).
Proof.
intros M Base At Out Hp Cap Fit Cells Held Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(YdTA start s(discard "logs_bloom"[expr;loc "bloom"])M Base eq_refl At)as Scratch.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&body&ls&rt&val&z&A&Look&Body&_& ->).
change(OPT_MMAP(eval s)[expr;loc "bloom"]=Some vs)in A.
cbn[OPT_MMAP eval loc]in A;rewrite Out in A;destruct(eval s expr)as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
destruct(YdSa s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(O:Ya entry(strlit "out")out)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
apply(holds_local frame(memory s)(memory z));[|exact Held];intros a Own.
destruct(Cells a Own)as(High&Low&Before);exact(YdT6 entry z hp out _ _ _ val Ms Hp Cap Scratch O Fit Body a High Low Before).
Qed.
End Qage.
Module Qagf.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbY Qaq Qe0 QN SiteTracker QJ QS9.
Open Scope N_scope.
Import extra.
Import QagH Qad QT Qax QeS.
Local Definition YdTC:=match withdrawal_root_allocation with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Definition YdTD:=match YdTC with Seq _ q=>q|_=>Skip end.
Local Definition YdTE:=List.nth 2 Y5k[].
Local Example actual_withdrawal_output:withdrawal_root_allocation=YdSG "wroot" 32(Seq(YdSH YdTE)YdTD) /\ allcalls(strlit "build_mpt_indexed")YdTD=[].
Proof. split;reflexivity. Qed.
Theorem YdTF {F}(s caller:state 64 F)site args:code s=Yi ->lreach withdrawal_root_allocation s site caller ->YJ site(strlit "build_mpt_indexed")args ->memory caller=memory s.
Proof.
intros C Path Here;rewrite(proj1 actual_withdrawal_output)in Path.
destruct(YmD _ _ _ _ _ _ _ _ Path)as[(-> &_)|(body&ls&rt&val&z&Entry&Run&Shape&Rest)]; [destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w 32)]=Some[ValWord(n2w 32)])by reflexivity.
destruct(Yo1 s _ _ _ _ _ _ _ _ _ C Yey Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Yd8 en z _ val C eq_refl Run)as(ptr&_&_&_& -> &Mem&_)end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Left|(u&_&Right)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_& ->)|(p&st&Edge&_)];[exact Mem|inversion Edge].
- pose proof(Ygi _ _ _ _ _ _ Right Here)as Bad;rewrite(proj2 actual_withdrawal_output)in Bad;contradiction.
Qed.
End Qagf.
Module Qagg.
Import QY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qage QagH Qagf QaY Qda QaQ Qae Qaf QN QT QJ SiteTracker Qaq Qad QQ QG Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdTG {F}(start s caller:state 64 F)site args hp frame:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yyg s ->lreach Yyg s site caller ->YJ site(strlit "build_mpt_indexed")args ->Yn s hp ->w2n hp<=w2n Yy -> (forall a,cells frame a ->w2n YG<=w2n a/\w2n a+8<=w2n hp) ->holds frame(memory s) ->holds frame(memory caller).
Proof.
intros M Base At Path Here Hp Bound Cells Held.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct final_execution_builder_shapes as(_&_&Shape).
rewrite Shape in Path,At.
destruct(YdSI s caller "bloom" 256 _ site args hp C Hp Bound Path Here)as(u&Step&Rest&Out&Mem&H&Room&Limit).
set(expr:=panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]):exp 64).
set(call:=discard "logs_bloom"[expr;loc "bloom"]).
change(lreach(Seq call withdrawal_root_allocation)u site caller)in Rest.
destruct(YdSJ u caller call withdrawal_root_allocation site args ltac:(change(~In args[]);auto)Rest Here)as(z&Bloom&Next&To).
pose proof(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ Step))as A.
assert(B:reached QG.entry_call start call u)by(eapply reached_child;[exact A|apply seq_left_run]).
assert(HeldU:holds frame(memory u))by(now rewrite Mem).
assert(Phys:w2n Yy<=heapEnd)by(vm_compute;discriminate||reflexivity).
assert(HeldZ:holds frame(memory z)).
{ apply(YdTB start u z expr hp(Yac hp(n2w 256))frame M Base B Out H Limit ltac:(lia));try assumption.
intros a Cell;destruct(Cells a Cell)as(Front&Old);repeat split;try assumption;lia. }
rewrite(YdTF z caller site args(Ydb _ _ _ _(YN _ _(proj1 M)_ _ A)Next)To Here);exact HeldZ.
Qed.
End Qagg.
Module Qagh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QQ QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ QaJ7 QaM Qaj QaX Qa4 QcB QaXk.
Import extra.
Import Qab Qqb QhL.
Import ProtectedGlobal Qa4.
Import QaXt.
  Definition YdTH {F}(s:state 64 F)si pl frontier:=exists hp fp sp st pad,YaH s hp fp sp/\YbD hp fp sp/\Yb5 s st pad frontier/\ w2n frontier<=w2n si/\w2n si+8<=w2n hp/\memory s si=panSem.Word pl/\ w2n frontier<=w2n(pl+n2w 40)%w/\w2n(pl+n2w 40)%w+8<=w2n hp/\Yc9V(memory s)pl 40.
Lemma YdTI {F}(s:state 64 F)si pl fr:YdTH s si pl fr ->Ycqj s si.
Proof. intros(hp&fp&sp&st&pad&H);exists hp,fp,sp,pl,st,pad,fr;exact H. Qed.
Lemma counted_same {F}(s t:state 64 F)si pl fr:Yx t=Yx s ->YdTH s si pl fr ->YdTH t si pl fr.
Proof.
intros Same(hp&fp&sp&st&pad&H).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gr;change(memory t=memory s)in Mem;change(globals t=globals s)in Gr.
exists hp,fp,sp,st,pad;unfold YaH,Yb5,Yc9V in*;rewrite Gr,Mem;exact H.
Qed.
Section Explicit.
Variable Q:word 64->word 64->Prop.
Definition YdTJ {F}(s:state 64 F)si:=exists pl fr,YdTH s si pl fr/\Q si pl.
Theorem YdTK {F}(s t:state 64 F)si pl fr ret:mapped s ->YdTH s si pl fr ->evaluate(Yh guestFn_is_valid_versioned_hashes,s)=(Some(panSem.Return ret),t) ->YdTH t si pl fr.
Proof.
intros M(hp&fp&sp&st&pad&P&O&Sc&Lo&Sr&Obj&PlLo&Pr&k&Bound&Count)Run.
assert(Init:YcqS s s hp fp sp)by(split;[exact M|exists hp;split;[exact P|split;[exact O|split;[reflexivity|intros;reflexivity]]]]).
destruct(Ycqa s s t hp fp sp _ Init Run Logic.I)as(_&fin&Pf&Ofn&G&Cells).
assert(Keys:forall key,List.In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)by(intros key K;exact(YbU key _(@Qa4.YbM F key 14)_(YcrE key K)s t _(proj1 M)Run)).
exists fin,fp,sp,st,pad;split;[exact Pf|split;[exact Ofn|split;[unfold Yb5;rewrite !Keys by(simpl;auto);exact Sc|]]].
split;[exact Lo|split;[lia|split;[rewrite Cells by exact Sr;exact Obj|split;[exact PlLo|split;[lia|exists k;split;[exact Bound|rewrite Cells by exact Pr;exact Count]]]]]].
Qed.
End Explicit.
End Qagh.
Module Qagi.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qa6 Qbd Qak Qaj QQ QY QaW QgW QbN QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT Qaa Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa QcN Qg1 QaW Qhp Qep Qbs Qac Qak Qaj QeV QhI Qii QfN Qan QaI Qgn QaZH QaZ1 QaN Qdb Qab QaXK Qdd QaXJ QaVL QaXL Qd4 QaZ3 QaXm Qbd QgP QhL Qcw Qagh.
Example allocation_after_state_init:forallb(cut_entry Yeg Ycql YP4)(functions guestAst)=true/\ YfA Yeg Ycql YP4 QG.entry_call=true/\ YfA Yeg Ycql YP4 YqJ=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example allocation_excluded:forallb(YaD Ycql YY7)(functions guestAst)=true/\ excludes_site Ycql YY7 YgG=true/\Ycql YqJ=true/\ Ycql constructor_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YdTL f:=negb(existsb(fun n=>bool_decide(f=strlit n)) ["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt"]).
Definition YdTM:=match YqJ with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example allocation_once:forallb(YaD Ycql YdTL)(functions guestAst)=true/\ excludes_site Ycql YdTL YdTM=true/\YdTL(strlit "alloc")=true/\ YqJ=DecCall(strlit "bh")One(strlit "alloc")[panLang.Const(n2w 32)]YdTM.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdTN:Ycql YqJ=true.
Proof. exact(proj1(proj2(proj2 allocation_excluded))). Qed.
  Lemma YdTO {F}(s u:state 64 F):code s=Yi ->reached YqJ s YqJ u ->u=s.
Proof.
intros C R;destruct(Ya3 _ _ _ _ R)as[(_& ->)|(a&t&Edge&Rest)];[reflexivity|exfalso].
destruct allocation_once as(Table&Cont&Alloc&Shape).
pose proof YdTN as Mk;revert Edge;rewrite Shape;intro Edge;rewrite Shape in Mk.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ Table _ _ _ _ _ _ C E Alloc)as No end.
pose proof(YaR _ _ Table _ _ _ _(YfE _ _ _ _ C Edge)No Rest)as Off;rewrite Shape in Off;congruence.
- pose proof(YaR _ _ Table _ _ _ _(YfE _ _ _ _ C Edge)Cont Rest)as Off;rewrite Shape in Off;congruence.
Qed.
Lemma YdTP {F} p q(s u:state 64 F):Ycql(Seq p q)=false ->excludes_site Ycql(fun _=>false)p=true ->code s=Yi ->reached(Seq p q)s YqJ u ->exists t,evaluate(p,s)=(None,t) /\reached(Seq p q)s q t/\reached q t YqJ u.
Proof.
intros Off Ex C Visit;destruct(Ya3 _ _ _ _ Visit)as[(Eq&_)|(r&st&Edge&Sub)].
{ pose proof YdTN as Bad;rewrite<-Eq in Bad;congruence. }
inversion Edge;subst;[pose proof(YaR Ycql(fun _=>false)ltac:(vm_compute;reflexivity)_ _ _ _ C Ex Sub)as No;pose proof YdTN;congruence|eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]]].
Qed.
Lemma YdTQ {F} k e p(s u:state 64 F):Ycql(Dec k One e p)=false ->reached(Dec k One e p)s YqJ u ->exists v,eval s e=Some v/\reached(Dec k One e p)s p(set_var k v s) /\reached p(set_var k v s)YqJ u.
Proof.
intros Off Path;destruct(Ya3 _ _ _ _ Path)as[(Eq&_)|(r&st&Edge&Sub)].
{ pose proof YdTN as Bad;rewrite<-Eq in Bad;congruence. }
inversion Edge;subst;eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]].
Qed.
Theorem YdTR {F}(s sys:state 64 F)pl arr n:code s=Yi ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<9223372036854775808 ->reached Yev s YqJ sys ->exists h,reached Yev s Yy7 h/\reached Yy7 h YqJ sys/\Ycoi h arr n/\memory h=memory s/\globals h=globals s/\memaddrs h=memaddrs s/\be h=be s/\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold Ycon in Path.
lazymatch type of Path with reached(Seq ?a ?b)?st _ _=>destruct(YdTP a b st sys eq_refl eq_refl C Path)as(s1&Skip&R1&P1)end;rewrite evaluate_eqn in Skip;injection Skip as<-.
lazymatch type of P1 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(YdTQ k e b st sys eq_refl P1)as(v&Read&R2&P2)end.
destruct(YgT _ _ _ Read)as(w& ->);pose proof(YlY _ _ _ _(Ybj _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
lazymatch type of P2 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(YdTQ k e b st sys eq_refl P2)as(v&ReadN&R3&P3)end.
destruct(YgT _ _ _ ReadN)as(w& ->);pose proof(YlY _ _ _ _(Ybj _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
lazymatch type of P3 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(YdTQ k e b st sys eq_refl P3)as(v& [= <-] &R4&P4)end.
lazymatch type of P4 with reached _ ?en _ _=>set(entry:=en)in*end.
lazymatch type of P4 with reached(Seq ?a ?b)?st _ _=>destruct(YdTP a b st sys eq_refl eq_refl C P4)as(mid&Scan&R5&Suffix)end.
assert(Args:Ya entry(strlit "txs")arr/\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T&Nn&I);destruct(Ycol entry mid arr n Cap T Nn I Scan)as(Pos&Same).
lazymatch type of Suffix with reached(Seq ?a ?b)?st _ _=>destruct(YdTP a b st sys eq_refl eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)Suffix)as(h&Final&R6&End)end;rewrite evaluate_eqn in Final;injection Final as<-.
exists mid;split;[rewrite checked_header_scan_shape;unfold Ycon;eapply reached_trans;[exact R1|];eapply reached_trans;[exact R2|];eapply reached_trans;[exact R3|];eapply reached_trans;[exact R4|];eapply reached_trans;[exact R5|exact R6]|].
pose proof(YgH _(@Yh3 F)Y8a eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom&_&Byte&_).
split;[exact End|split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybg(strlit "si")Y8a eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YdTS input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YqJ sys ->exists h hdr si pl key bs arr n,Yis start si/\reached QG.entry_call start Yy7 h/\ reached Yy7 h YqJ sys/\ Yn h hdr/\w2n hdr<=w2n Yy/\YcO h hdr/\Ya h(strlit "si")si/\ memory h si=Word pl/\FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\w2n si+96<=w2n pl/\ w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\YcwV(memory h)pl/\ memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\ (0<n ->w2n YG<=w2n arr/\YyM start hdr arr) /\w2n arr+16*n<=w2n hdr/\YoT h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct allocation_after_state_init as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc7 Yeg _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcU8 input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Ycoe input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Floor&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
destruct(Ycwc input ctxt s0 k st D Reach)as(si' &pl' &cap&bs&Digit&Si' &Pl' &Obj' &_&_&Gap' &_&Slice&Bs&Above).
unfold Ya in Si',Pl';rewrite Si in Si';injection Si' as<-;rewrite Pl in Pl';injection Pl' as<-.
destruct(YdTR st sys pl arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)as(h&Here&Rest&Pos&Mem&Gl&Dom&Byte&Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner&tab&B&_&_&Sep&End&_);rewrite Bs in B;injection B as<-;lia).
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Digit|];split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold Yn;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(YqT st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop&G&Lo&_);unfold Yn in H;rewrite H in G;injection G as<-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as<-;lia]|].
split;[lia|apply(Ycom st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
  Theorem YdTT input ctxt s0 k s si lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YqJ s ->Ya s(strlit "si")si ->lower<=clock s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists pl(hdr:word 64),YdTH s si pl YG/\Yis start si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n hdr.
Proof.
intros D start At SiS Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdTS input ctxt s0 k s D At)as(h&hdr&si0&pl&key&bs&arr&n&Digit&Site&Path&H&Hi&Table&Si&Obj&Key&Front&KeyHi&Gap&PlHi&BsHi&Bs&Slice&Arr&Count&Bound&Ord&Room&V).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
pose proof YdTN as Mk.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h YqJ s)in Path.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&b&Edge&Tail)].
{ exfalso;pose proof(f_equal Ycql Bad)as E;rewrite Mk in E;vm_compute in E;discriminate E. }
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as ->end.
pose proof(YaR _ _(proj1 allocation_excluded)YgG(set_locals ls(dec_clock h))YqJ s(proj1 Mh) (proj1(proj2 allocation_excluded))Tail)as No;congruence.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(YgG,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in*;rename E into Run end.
assert(AtE:reached QG.entry_call start YgG entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:Ya entry(strlit "si")si0)by reflexivity.
pose proof(Yas _ _ _ _ Tail)as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in*;set(ret:=rv)in*end.
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
change(clock s<=clock fin)in Cl.
assert(Keep:forall a,w2n si0<=w2n a ->w2n a+16<=w2n hdr ->memory fin a=memory h a).
{ intros a Lo Top;destruct(memory h a)as[first]eqn:A;destruct(memory h(a+n2w 8)%w)as[second]eqn:B.
assert(OrdA:YyM start hdr a)by(right;intros k' K;unfold start in K;rewrite Key in K;injection K as<-;lia).
exact(proj1(Ycx4 input ctxt s0 k entry fin hdr si0 pl arr n ret lower a first second D AtE H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V ltac:(split;[exact A|exact B])ltac:(lia)Top OrdA Prior Saved Run ltac:(lia))). }
  change(reached(Seq panLang.Skip YqJ)out YqJ s)in Tail.
destruct(YdTP panLang.Skip YqJ out s eq_refl eq_refl(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site Edge)))Tail)as(t&Skip&_&Self).
rewrite evaluate_eqn in Skip;injection Skip as<-.
pose proof(YdTO out s(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site Edge)))Self)as ->.
assert(SiEq:si=si0)by(unfold Ya in SiS;unfold out in SiS;cbn[set_var set_locals locals]in SiS;rewrite FLOOKUP_UPDATE in SiS;destruct(decide _)as[Eq|_];[discriminate Eq|];unfold Ya in Si;rewrite Si in SiS;injection SiS as<-;reflexivity).
subst si.
destruct(Ycqo start out lower M(Yaa _ _ _ D)Prior Saved At Cut)as(hp&fp&sp&P&O).
assert(Floor:YaJ(w2n hdr)(globals out))by(exact(YcpA entry fin(w2n hdr)ret(proj1 Mh)ltac:(exists hdr;split;[exact H|lia])Run)).
assert(HpHi:w2n hdr<=w2n hp)by(destruct Floor as(z&Z&Lo&_);pose proof(proj1 P)as Hp0;change(FLOOKUP(globals out)(strlit "heap_ptr")=Some(ValWord hp))in Hp0;rewrite Hp0 in Z;injection Z as<-;lia).
assert(Pl40:w2n(pl+n2w 40)%w=w2n pl+40)by(rewrite Yq;[reflexivity|pose proof(w2n_lt hdr);lia]).
exists pl,hdr;split;[|split;[exact Digit|split;[exact Gap|lia]]].
exists hp,fp,sp,YcZ,YcY;split;[exact P|split;[exact O|split;[exact(Ycqn start out M(Yaa _ _ _ D)At)|]]].
split;[lia|split;[lia|split;[change(memory fin si0=Word pl);rewrite Keep by lia;exact Obj|split;[lia|split;[lia|]]]]].
exists n;split;[exact Bound|change(memory fin(pl+n2w 40)%w=Word(n2w n));rewrite Keep by lia;exact Count].
Qed.
End Qagi.
Module Qagj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae QN QT QQ Qac QG QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ QaB QaM QfX QaX Qa4 QcB Qac.
Import extra.
Import QaXp Qae Qfc Qaf Qab Qqb QaXq QaXr QaXs.
Import ProtectedGlobal Qa4.
Import QaXu Qagh QeI QaYE.
  Theorem YdTU {F} root(start s t:state 64 F)si pl fr ret(I:state 64 F ->Prop):mapped start ->reached root start YyA s ->I(Yj s) -> (forall u,I(Yj u) ->YdTH u si pl fr) ->Yyp root start I YcrA ->evaluate(YyA,s)=(Some(panSem.Return ret),t) ->YdTH t si pl fr.
Proof.
intros M Site Count Layout Writers Run.
destruct installed_header_fee_prefix as(Route&Check).
destruct(Yhh _ _ _ _ Route _ _ _ _ _ Site Run)as(u&last&Path&Reach&_&End).
pose proof(YcrD root start I(proj1 M)Writers _ _ _ _ Path Site Check Count)as Inv.
destruct(Layout u Inv)as(hp&fp&sp&st&pad&P&O&Sc&Lo&Hi&Obj&PlLo&PlHi&k&Cap&Cell).
destruct(Ycr9 u last hp fp sp st pad fr ret(path_mapped _ _ _ _ M Reach)P O Sc End)as(Ptr&Scratch&W).
destruct(YsJ _ _ _ _ _ Path _ _ End)as(z&Body&Mg);rewrite Run in Body;injection Body as<-.
apply(counted_same last t si pl fr Mg);exists hp,fp,sp,st,pad;split;[exact Ptr|split;[exact O|split;[exact Scratch|]]].
split;[exact Lo|split;[exact Hi|split;[rewrite W by assumption;exact Obj|split;[exact PlLo|split;[exact PlHi|]]]]].
exists k;split;[exact Cap|rewrite W by assumption;exact Cell].
Qed.
Theorem YdTV {F}(start en t:state 64 F)ws si pl fr ret:mapped start ->reached QG.entry_call start YyA en ->FLOOKUP(globals en)Yiu=Some(ValWord ws) ->YdTH en si pl fr ->w2n ws+640<=w2n si ->w2n ws+640<=w2n(pl+n2w 40)%w ->evaluate(YyA,en)=(Some(panSem.Return ret),t) ->YdTH t si pl fr.
Proof.
intros M Root Ws(hp&fp&sp&st&pad&P&O&Sc&Lo&Hi&Obj&PlLo&PlHi&k&Cap&Cell)Above AbovePl Run.
pose proof(YctT start en ws M Root Ws)as Words.
assert(Men:mapped en)by(exact(path_mapped _ _ _ _ M Root)).
set(I:=fun u:state 64 F=>YaH u hp fp sp/\Yb5 u st pad fr/\memory u si=panSem.Word pl/\ memory u(pl+n2w 40)%w=panSem.Word(n2w k)).
apply(YdTU YyA en en t si pl fr ret I Men(reached_root _ _)ltac:(unfold I;auto 6));[| |exact Run].
- intros u(Ptr&Scratch&A&B);exists hp,fp,sp,st,pad;repeat first[assumption|split|exists k].
- intros f vs pc ls sh H L u v val Reach E(Ptr&Scratch&A&B).
assert(Keys:forall key,List.In key Ycr6 ->FLOOKUP(globals v)key=FLOOKUP(globals u)key)by(intros key K;exact(Qa4.YbM key 9 f(digit_writer_keys f key H K)vs pc ls sh L u v _(YN _ _(proj1 Men)_ _ Reach)E)).
pose proof(Words f vs pc ls sh H L u v val Reach E si Above)as W.
pose proof(Words f vs pc ls sh H L u v val Reach E(pl+n2w 40)%w AbovePl)as V.
unfold I,YaH,Yb5;change(globals(Yj v))with(globals v);change(memory(Yj v))with(memory v).
rewrite !Keys by(simpl;auto 6);rewrite W,V;auto 6.
Qed.
Import QJ Qd4.
Definition YdTW {F}(start:state 64 F)(si pl:word 64):=forall ws,Yn(YcC start)ws ->w2n ws+640<=w2n si/\w2n ws+640<=w2n(pl+n2w 40)%w.
    End Qagj.
Module Qagk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad QZ QN QT QU QQ Qac QG QJ Qak QaA Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QnG QaX QaI QaP.
Open Scope N_scope.
Import QbN QQw QaQ Qaa Qad Qb9 Qep Qdd QaB QiC QaXX QaXY QcA QeT Qiz QaJ7 QaZ QaM Qaj Qdb QaX QU Qda Qa4 QaY Q71 QaXl QcB QaXk Qiw Qac.
Import extra.
Import Qak QaI Qab Qqb QhL.
Import ProtectedGlobal Qa4.
Import QY Qav Qdk Qagh Qagj Qagi QaZL QeI Qmf Qah Qaw Qan QJ Qag Qai QcT.
Lemma YdTX {F} ds p(s:state 64 F)q t:follows_route ds p s q t ->clock t<=clock s.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R;[destruct R as[_ ->];lia|].
destruct R as(b&u&_&Edge&Tail);pose proof(YBG _ _ _ _ Edge);pose proof(IH _ _ Tail);lia.
Qed.
  Definition YdTY {F}(start:state 64 F)lower:=forall s si,reached QG.entry_call start Ypi s ->lower<=clock s ->Ya s(strlit "si")si ->exists hp fp sp pl,YaH s hp fp sp/\YbD hp fp sp/\w2n si+8<=w2n hp/\ memory s si=panSem.Word pl/\w2n(pl+n2w 40)%w+8<=w2n hp/\Yc9V(memory s)pl 40.
Section Timed.
Variable Q:word 64->word 64->Prop.
Variable lower:N.
Theorem YdTZ {F}(start:state 64 F):mapped start -> (forall s si,reached QG.entry_call start YqJ s ->lower<=clock s ->Ya s(strlit "si")si ->YdTJ Q s si) ->forall t si,reached QG.entry_call start YsF t ->lower<=clock t ->Ya t(strlit "si")si ->YdTJ Q t si.
Proof.
intros M Counts t si Site Cut Si;destruct allocated_hash_route as(U&Slot&Check&Pure).
destruct(YeX _ _ _ _ _ _ U(proj1 M)Site)as(s&At&Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(YnB _ _ _ _ _ _ _ U Slot(proj1 Ms)Path)as Vars;pose proof(YdTX _ _ _ _ _ Path)as Later.
destruct(Counts s si At ltac:(lia)ltac:(unfold Ya in*;rewrite<-Vars;exact Si))as(pl&front& (hp&fp&sp&st&pad&P&O&Scratch&Lo&Hi&Obj&PlLo&PlHi&k&Cap&Cell) &Qp).
destruct Path as(q&b& [= <-] &Al&q2&u& [= <-] &Ha&Steps).
destruct(Ymq[seq_second;binding_tail;seq_second;seq_second]Ycqi _ _ _ _ _ YsF s b U(proj1 Ms)Al)as(pc&ls&rt&ret&mid& (vs&Args&L&_) &Run& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ms)in L.
destruct(YAE _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in*end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YI _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:Yb5 b st pad front).
{ destruct Scratch as(S&Pa&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid); [rewrite(Qa4.YbM(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S|rewrite(Qa4.YbM(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yac hp(n2w 32))in*;change(w2n hp+32<=w2n next)in Fit.
destruct(Ycqf b u(loc "hdr")(loc "bh")next fp sp st pad front hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu&Su&W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]Ycqi Ycqh YsF)by(exact(proj2(proj2 U))).
pose proof(YI _ _ _ _ Hash Mb)as Mu.
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_&Prefix&Mg).
assert(Same:Yx t=Yx u)by(rewrite<-Mg;exact(YgH _ YcqZ _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
exists pl,front;split;[|exact Qp];exists next,fp,sp,st,pad;unfold YaH,Yb5;rewrite Gt,Mt.
split;[exact Pu|split;[exact Om|split;[exact Su|split;[exact Lo|split;[lia|]]]]].
assert(Keep:forall a,w2n front<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory s a)by(intros a A B;rewrite W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[rewrite Keep by assumption;exact Obj|split;[exact PlLo|split;[lia|exists k;split;[exact Cap|rewrite Keep by assumption;exact Cell]]]].
Qed.
Theorem YdTa {F}(start:state 64 F):mapped start -> (forall s si,reached QG.entry_call start YqJ s ->lower<=clock s ->Ya s(strlit "si")si ->YdTJ Q s si) -> (forall si pl fr s en out ret,reached QG.entry_call start Yn2 s ->Ya s(strlit "si")si ->reached YKf s YyA en ->YdTH en si pl fr ->Q si pl ->evaluate(YyA,en)=(Some(panSem.Return ret),out) ->YdTH out si pl fr) ->YdTY start lower.
Proof.
intros M Counts Writers t si At Cut Si.
destruct count_validation_path as(Entry&U&Slot&Spine&Pure).
destruct(YeX _ _ _ _ start t Entry(proj1 M)At)as(s&Vs&q&z& [= <-] &Edge&_& ->).
assert(Check:evaluate(YKf,s)=(None,t))by(inversion Edge;subst;assumption);pose proof(YBG _ _ _ _ Edge)as Late1.
assert(Sis:Ya s(strlit "si")si)by(unfold Ya in*;rewrite(proj1(Yy4 _ _ _ _ Check))in Si;exact Si).
destruct(YeX _ _ _ _ start s U(proj1 M)Vs)as(b&V&Steps).
pose proof(path_mapped _ _ _ _ M V)as Mb.
pose proof(YnB _ _ _ _ _ _ _ U Slot(proj1 Mb)Steps)as Vars;pose proof(YdTX _ _ _ _ _ Steps)as Late2.
destruct(YdTZ start M Counts b si V ltac:(lia)ltac:(unfold Ya in*;rewrite<-Vars;exact Sis))as(pl&fr&Pre&Qp).
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Ymq[seq_second;seq_second;seq_second] (Ylo "validate_header")_ _ _ _ _ Yn2 b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yal b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(YdTK Q en mid si pl fr rv Mb Pre Run)as Post end.
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YI _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (Ylo "validate_header")Ycqe Yn2)by(exact(proj2 U)).
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yx s=Yx mid)by(rewrite<-Mg;exact(YgH no_reads Yh3 _ Pure c last _(proj1 Mc)Prefix)).
assert(PreS:YdTH s si pl fr)by(exact(counted_same mid s si pl fr Same Post)).
destruct(YbP _ _ _ _ _ Check Logic.I)as(args&pc2&ps&sh&ret&out&Args2&L&Eval&_& ->).
assert(Clock:clock s<>0)by(intro Z;pose proof Check as Bad;rewrite(evaluate_eqn YKf)in Bad;cbn[evaluate_body YKf]in Bad;rewrite Args2,L,Z in Bad;discriminate Bad).
assert(Fn2:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YyA,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Vs)as Ms.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn2 L)as ->.
assert(HeaderEntry:reached YKf s YyA(set_locals ps(dec_clock s))).
{ eapply reached_child;[apply reached_root|eapply called_run with(rt:=sh);exists args;repeat split;eassumption]. }
apply Ycqk;apply(YdTI _ _ pl fr);exact(Writers si pl fr s _ out ret Vs Sis HeaderEntry PreS Qp Eval).
Qed.
End Timed.
Theorem YdTb {F}(start pub:state 64 F)n:mapped start ->reached QG.entry_call start YuL pub ->Ya pub(strlit "ntx")n ->exists en si pl,reached QG.entry_call start Yjs en/\clock pub<=clock en/\Ya en(strlit "si")si/\ memory en si=panSem.Word pl/\Yl en pl 40=panSem.Word n.
Proof.
intros M Site N;destruct(YeX _ _ _ _ _ _ block_array_path(proj1 M)Site)as(st&At&Tail).
pose proof(YdTX _ _ _ _ _ Tail)as T0;destruct Tail as(q&after& [= <-] &Edge&Steps).
assert(Alloc:evaluate(Yup,st)=(None,after))by(inversion Edge;subst;assumption).
pose proof(YnB[seq_second;binding_tail;seq_second]Ycpc(Seq Yq9 Ytm)YuL(strlit "ntx")after pub(proj2 block_array_path) (proj2 count_read_path) (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1(path_mapped _ _ _ _ M At)))Steps)as Slots.
rewrite(YavD _ _ _ _ _ Alloc)in Slots.
destruct(YeX _ _ _ _ _ _(proj1 count_read_path) (proj1 M)At)as(en&Re&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
pose proof(YBG _ _ _ _ E1)as T1;pose proof(YBG _ _ _ _ E2)as T2;inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(YgT _ _ _ V)as(pl& ->);destruct(YMg en(strlit "si")0 pl V)as(si&Si&Object)end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(YgT _ _ _ V)as(count& ->);destruct(YMg _(strlit "pl")40 count V)as(pl2&Pl&C)end.
unfold Ya in Pl;cbn[locals set_var set_locals]in Pl;rewrite FLOOKUP_UPDATE in Pl;injection Pl as<-.
unfold Ya in N;rewrite Slots in N;cbn[locals set_var set_locals]in N;rewrite FLOOKUP_UPDATE in N;injection N as<-.
exists en,si,pl;split;[exact Re|split;[lia|];split;[exact Si|split;[unfold Yl in Object;rewrite(proj1 WORD_ADD_0)in Object;exact Object|exact C]]].
Qed.
Theorem timed_execute_caller {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yjs en ->exists u,reached QG.entry_call start YpB u/\clock en<=clock u/\ globals en=globals u/\memory en=memory u/\memaddrs en=memaddrs u/\ FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals u)(strlit "si").
Proof.
intros M Site;destruct execute_entry_origins as(Decl&Parents&Calls).
destruct(Ygm Ycpm Ymx Ycpn Decl Parents QG.entry_call start en Yjs(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&At&Edge& [Impossible|(f&args&ls&rt&Name&Actual& (vs&A&L&_) & ->)]);[discriminate Impossible|].
pose proof(YBG _ _ _ _ Edge)as T;apply bool_decide_spec in Name;subst f.
pose proof(YaR Ycpo(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(Ycpp p args Actual Good)as(-> & ->).
exists u;split;[exact At|split;[exact T|repeat split;try reflexivity]].
cbn[extra.OPT_MMAP loc eval]in A;destruct(FLOOKUP(locals u)(strlit "si"))as[tx|]eqn:Si in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "hdr"))as[idx|]eqn:Ix in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yjs,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
cbn[set_locals locals];rewrite Si;reflexivity.
Qed.
Theorem YdTc {F}(start pub:state 64 F)n:mapped start ->reached QG.entry_call start YuL pub ->Ya pub(strlit "ntx")n ->exists s si,reached QG.entry_call start Ypi s/\clock pub<=clock s/\Ya s(strlit "si")si/\ forall hp fp sp previous,YaH s hp fp sp ->YbD hp fp sp ->w2n si+8<=w2n hp ->memory s si=panSem.Word previous ->w2n(previous+n2w 40)%w+8<=w2n hp ->Yl s previous 40=panSem.Word n.
Proof.
intros M Site N;destruct(YdTb start pub n M Site N)as(en&si&pl&At&T0&Si&Obj&Count).
destruct(timed_execute_caller start en M At)as(c&Call&T1&_&Mc&_&SiC).
destruct execute_from_setup as(Q&U&Ch&Slot).
destruct(YeX _ _ _ _ start c Q(proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(YeX _ _ _ _ start c U(proj1 M)Z)as(s&Src&Steps).
pose proof(YdTX _ _ _ _ _ Steps)as T2;pose proof(path_mapped _ _ _ _ M Src)as Ms.
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ U Ch(proj1 Ms)Steps))as(last&Run&Mg).
change(follows_route(seq_second::seq_second::Y6W)Ypi s YAn c)in Steps.
destruct Steps as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(YavG,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y6W(Ylo "execute_block")YavF YAn)by(exact(proj2(proj2 U))).
pose proof(YnB _ _ _ _ _ _ _ U' Slot(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest)as Slots.
exists s,si;split;[exact Src|split;[lia|];split;[unfold Ya in*;rewrite SiC,Slots,(YavD _ _ _ _ _ Alloc)in Si;exact Si|]].
intros hp fp sp previous P O Low Orig Lp;pose proof(Ycpl s last hp fp sp Ms P O Run)as Frame.
assert(Rel:forall a,w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a Bound;rewrite Mc,<-(f_equal fst Mg:memory last=memory c);apply Frame,Bound).
rewrite(Rel si Low),Orig in Obj;injection Obj as<-;unfold Yl in*;rewrite<-(Rel _ Lp);exact Count.
Qed.
Lemma YdTd {F}(start:state 64 F)lower:mapped start ->YdTY start lower ->forall u n,reached QG.entry_call start YuL u ->lower<=clock u ->Ya u(strlit "ntx")n ->w2n n*16+16<dimword 64.
Proof.
intros M Count u n Site Cut N;destruct(YdTc start u n M Site N)as(s&si&At&Late&Si&Transfer).
destruct(Count s si At ltac:(lia)Si)as(hp&fp&sp&pl&P&O&SiFit&Obj&PlFit&k&Cap&Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold Yl in Stored;rewrite Word in Stored;injection Stored as<-.
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;change(k<=4294967296)in Cap;lia).
change(dimword 64)with 18446744073709551616;change(k<=4294967296)in Cap;lia.
Qed.
Example validation_call_keeps_workspace':keeps_key Yiu YNl YKf=true/\Ylo "validate_header" Yn2=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem YdTe input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YdTY start lower.
Proof.
intros D start Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(YdTa(YdTW start)lower start M).
- intros s si At Cut Si.
destruct(YdTT input ctxt s0 k s si lower D At Si Cut Prior Saved)as(pl&hdr&Layout&Digit&Gap&PlHi).
exists pl,YG;split;[exact Layout|].
intros ws Hw;specialize(Digit ws Hw).
rewrite Yq by(pose proof(w2n_lt hdr);lia);lia.
- intros si pl fr s en out ret Vs Sis Entry Layout Above Run.
destruct validation_call_keeps_workspace' as(Keeps&Mark).
destruct(YcxD start s Yn2 M(Yaa _ _ _ D) (YHD _ _ D)Mark Vs)as(ws&Hw&Ws).
assert(Root:reached QG.entry_call start YyA en)by(eapply reached_trans;[eapply reached_child;[exact Vs|apply seq_left_run]|exact Entry]).
assert(Wen:FLOOKUP(globals en)Yiu=Some(ValWord ws)).
{ rewrite(proj2(Yaf _ _ workspace_table_checked YKf s YyA en(proj1(path_mapped _ _ _ _ M Vs))Keeps Entry));exact Ws. }
destruct(Above ws Hw)as(SiAbove&PlAbove).
exact(YdTV start en out ws si pl fr ret M Root Wen Layout SiAbove PlAbove Run).
Qed.
  Theorem YdTf input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall u n,reached QG.entry_call start YuL u ->lower<=clock u ->Ya u(strlit "ntx")n ->w2n n*16+16<dimword 64.
Proof.
intros D start Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
exact(YdTd start lower M(YdTe input ctxt s0 k lower D Prior Saved)).
Qed.
End Qagk.
Module Qagl.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaN.
Open Scope N_scope.
Import Classical.
Import string.
Import QaM QaN.
Definition bound_shape {F}(s:state 64 F)key sh:=exists v,FLOOKUP(locals s)key=Some v/\ shape_of v=sh.
Definition YdTg key(accept:shape->bool)name actual known:=if bool_decide(key=name:>mlstring)then accept actual else known.
Fixpoint shape_spine(mark:prog 64->bool)key(accept:shape->bool)known p:bool:=if mark p then known else match p with|Dec k actual _ b|DecCall k actual _ _ b=>shape_spine mark key accept(YdTg key accept k actual known)b|Seq a b=>shape_spine mark key accept(known&&framed key a)b|_=>false end.
Lemma YdTh {F} key sh accept k actual known(s t:state 64 F)v: (forall sh',accept sh'=true ->sh'=sh) ->shape_of v=actual -> (known=true ->bound_shape s key sh) ->YdTg key accept k actual known=true ->bound_shape(set_var k v(set_locals(locals s)t))key sh.
Proof.
intros Sound A Before;unfold YdTg;destruct(bool_decide(key=k))eqn:K.
- apply bool_decide_spec in K;subst k;intro S;apply Sound in S;subst actual.
exists v;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|congruence].
- intro Live;destruct(Before Live)as(w&W&S);exists w;split;[|exact S].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst k;assert(bool_decide(key=key)=true)by(apply bool_decide_spec;reflexivity);congruence|exact W].
Qed.
Theorem YdTi {F} mark target(u:state 64 F)p s key sh accept: (forall sh',accept sh'=true ->sh'=sh) ->caller_path mark target u p s ->forall known,shape_spine mark key accept known p=true -> (known=true ->bound_shape s key sh) ->bound_shape u key sh.
Proof.
intro Sound;induction 1;intros known Check Live.
- destruct target;cbn[shape_spine]in Check;rewrite H in Check;exact(Live Check).
- cbn[shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check).
change(set_var k v s)with(set_var k v(set_locals(locals s)s));apply YdTh;auto.
- cbn[shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check).
intros Both;apply andb_true_iff in Both as(K&Frame);destruct(Live K)as(v&V&S).
exists v;split;[rewrite(Ybg _ _ Frame _ _ _ H0 Logic.I);exact V|exact S].
- cbn[shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check);apply YdTh;auto.
Qed.
End Qagl.
Module QUl.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import Qav QhI QaM Qdx Qkx Qha QYA QVH QgG Qbd QaW.
Definition YdTj(p:prog 64):=match p with|Store(Op asm.Add[Var Local k;_])_=>bool_decide(k=strlit "stable_lp")|_=>false end.
Definition outside_transaction f:=Yoq f&&negb(bool_decide(f=strlit "process_transaction")).
Definition YdTk:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition YdTl(p:prog 64):=match p with|Dec k sh e(Seq a(Seq b c))=>Some(k,sh,e,a,b,excludes_site YdTj outside_transaction c) |_=>None end.
Definition YdTm:=Some(strlit "stable_lp",One,YdK1,YdTk,YdK7,true).
Example stable_element_paths:forallb(cut_entry YdJy YdTj(fun _=>true))(functions guestAst)=true/\ YfA YdJy YdTj(fun _=>true)Yb9=true/\ YfA YdJy YdTj(fun _=>true)YdK4=false/\ map YdTl(Ye1 YdJy Yb9)=[YdTm;YdTm] /\ forallb(YaD YdTj outside_transaction)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdTn p:YdTl p=YdTm ->exists rest,p=Dec(strlit "stable_lp")One YdK1(Seq YdTk(Seq YdK7 rest)) /\ excludes_site YdTj outside_transaction rest=true.
Proof.
destruct p;try discriminate;destruct p;try discriminate;destruct p2;try discriminate.
unfold YdTm;intros E;injection E as -> -> -> -> ->Ex;eauto.
Qed.
Local Opaque Yb9 guestAst Yi.
End QUl.
Module Qagm.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QbG Qha QgV Qaem Qow.
Import alignment.
Import Qav QAc QhI QaM Qdx Qkx Qha QUB Qagl QbX.
Inductive receipt_payload:=receipt_first|receipt_second|receipt_log_pointer.
Definition YdTo k:=match k with receipt_log_pointer=>strlit "stable_logs"|_=>strlit "rc" end.
Definition YdTp k:=match k with receipt_log_pointer=>One|_=>Comb[One;One]end.
Definition YdTq k(p:prog 64):=match k,p with|receipt_first,Store _(RField 0(Var Local n))=>bool_decide(n=strlit "rc") |receipt_second,Store _(RField 1(Var Local n))=>bool_decide(n=strlit "rc") |receipt_log_pointer,Store(Var Local x)(Var Local n)=>bool_decide(x=strlit "rl") &&bool_decide(n=strlit "stable_logs") |_,_=>false end.
Definition YdTr k(p:prog 64):=match p with Seq a b=>YdTq k a&&negb(YdTq k b)|_=>false end.
Definition YdTs k s:=match k,s with|receipt_log_pointer,One=>true|receipt_first,Comb[One;One]|receipt_second,Comb[One;One]=>true|_,_=>false end.
Lemma YdTt k sh:YdTs k sh=true ->sh=YdTp k.
Proof. destruct k,sh;cbn[YdTs YdTp];try discriminate;try reflexivity;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end;reflexivity. Qed.
Example receipt_payload_sites:forall k,YdJu(YdTq k)(YdTr k) /\ forallb(YaD(YdTr k)YzD)(functions guestAst)=true/\ checked_spine(YdTr k)YzD Yb9=true/\ shape_spine(YdTr k)(YdTo k)(YdTs k)false Yb9=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem YdTu {F}(s u:state 64 F)k a e v:code s=Yi ->reached Yb9 s(Store a e)u ->YdTq k(Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct(receipt_payload_sites k)as(Origin&Closed&Check&Shape).
destruct(YdJv _ _ _ _ _ Origin C At Mark)as(p&x&Parent&Edge&Seen).
pose proof(YX0 _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(YdTi _ _ _ _ _ _ _ _(YdTt k)Way false Shape ltac:(discriminate))as(raw&Var&Sh).
destruct p;try discriminate Seen;cbn[YdTr]in Seen;apply andb_true_iff in Seen as(L&R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
destruct k;cbn[YdTq]in Mark.
all:repeat match type of Mark with context[match ?y with _=>_ end]=>destruct y;try discriminate Mark end.
all:try apply andb_true_iff in Mark as(_&Mark);apply bool_decide_spec in Mark;subst.
all:cbn[YdTo]in Var;cbn[YdTp]in Sh.
1,2:destruct(YIa raw Sh)as(w&z& ->);cbn[eval]in V;rewrite Var in V;injection V as<-;eauto.
destruct(YfI raw Sh)as(w& ->);cbn[eval]in V;rewrite Var in V;injection V as<-;eauto.
Qed.
End Qagm.
Module QEY.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM QE8 Qdx Qkx Qha QUB QbX QVH QUl Qagm QPN Qdd Qam.
Definition YTl high:exp 64:=Op asm.Add([Ybc(strlit "bo")32;Panop Mul[Var Local(strlit "index");Const(n2w 16)]]++ (if high:bool then[Const(n2w 8)]else[])).
Definition YdTv:list(exp 64*exp 64):= [(YTl false,RField 0(Var Local(strlit "rc"))); (YTl true,RField 1(Var Local(strlit "rc"))); (Var Local(strlit "slot"),panLang.Load One(YdK3(strlit "lp"))); (Var Local(strlit "rl"),Var Local(strlit "stable_logs"))].
Definition YdTw p:=YdJi p&&negb(YdKF p||YdJr p||YdTj p).
Example remaining_stores_checked:filter YdTw(invariant_sites YNn Yb9) =map(fun ae=>Store(fst ae)(snd ae))YdTv/\ filter YdTj(invariant_sites YNn Yb9)=[YdK4].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdTx {F}(s u:state 64 F)a e v:code s=Yi ->reached Yb9 s(Store a e)u ->List.In(a,e)YdTv ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At[E|[E|[E|[E|[]]]]]V;injection E as<- <-.
- exact(YdTu s u receipt_first _ _ v C At eq_refl V).
- exact(YdTu s u receipt_second _ _ v C At eq_refl V).
- exact(YgT u _ v V).
- exact(YdTu s u receipt_log_pointer _ _ v C At eq_refl V).
Qed.
End QEY.
Module Qagn.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT Q1T Qqb.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaAF QaAG QaV Qax.
Lemma YdTy {F}:@YAL(strlit "EvmErr")F(Yh guestFn_alloc).
Proof.
apply(YwT _(fun f=>bool_decide(f=strlit "trap_with"))).
- intros F0 f vs b ls rt A L;apply bool_decide_spec in A;subst f;unfold lookup_code in L.
rewrite YPi in L;destruct(_&&_)%bool in L;[injection L as<- _ _;apply YbVE|discriminate L].
- vm_compute;reflexivity.
Qed.
Lemma YdTz {F}:@YAL(strlit "EvmErr")F(Yh guestFn_lst_push).
Proof.
apply(YwT _(fun f=>(bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "memcpy"))%bool)).
- intros F0 f vs b ls rt A L;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst f;unfold lookup_code in L.
+rewrite Yey in L;destruct(_&&_)%bool in L;[injection L as<- _ _;apply YdTy|discriminate L].
+rewrite(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];intros s t err _;exact(YbOD s t _ err).
- vm_compute;reflexivity.
Qed.
Lemma YdU0 {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yh guestFn_lst_push,s)=(r,t) ->Yah r ->exists v,r=Some(panSem.Return v).
Proof.
intros C E Flow;destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
cbn[Yah]in Flow;subst tag;exfalso;exact(YdTz s t err C E).
Qed.
End Qagn.
Module QTU.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf Qnj QbG QG Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM QbK QE8 Qdx Qaq Qak Qkx Qha QcT QUB QbX QVH Qagm Qdd Qam QaW Qagn QvO.
Definition YKE(stable:bool):=if stable then strlit "rl" else strlit "slot".
Definition YUs(stable:bool):N:=if stable then 72 else 40.
Definition Y37 stable:list(exp 64):=[Ybc(strlit "bo")(YUs stable);Const(n2w 8)].
Definition YdU1 stable:exp 64:=if stable:bool then Var Local(strlit "stable_logs")else panLang.Load One(YdK3(strlit "lp")).
Definition YdU2 stable:=Store(Var Local(YKE stable))(YdU1 stable).
Definition YdU3 stable(p:prog 64):=if stable:bool then YdTq receipt_log_pointer p else match p with Store(Var Local k)(panLang.Load One(Op asm.Add[Var Local name;_]))=>bool_decide(k=strlit "slot") &&bool_decide(name=strlit "lp")|_=>false end.
Definition YdU4 stable(p:prog 64):=match p with Seq a b=>YdU3 stable a&&negb(YdU3 stable b)|_=>false end.
Definition YdU5(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "lst_push")|_=>false end.
Definition YdU6(p:prog 64):=match p with DecCall k sh f args _=>Some(k,sh,f,args)|_=>None end.
Definition YdU7 stable:=Some(YKE stable,One,strlit "lst_push",Y37 stable).
Definition YdU8(p:prog 64):=match p with DecCall _ _ f _ _|Call _ f _=>bool_decide(f=strlit "lst_push")|_=>false end.
Example receipt_push_bindings:map YdU6(filter YdU8(invariant_sites YNn Yb9))= [YdU7 false;YdU7 true].
Proof. vm_compute;reflexivity. Qed.
Example pushed_store_origins:forall stable,YdJu(YdU3 stable)(YdU4 stable) /\ YdJu(YdU4 stable)YdU5/\ map YdU6(Ye1(YjT(YdU4 stable))Yb9)= [YdU7 stable;YdU7 stable].
Proof. destruct stable;vm_compute;repeat split;reflexivity. Qed.
Definition YdU9 {F}(s:state 64 F)frame:=forall stable tail u l,reached Yb9 s(DecCall(YKE stable)One(strlit "lst_push")(Y37 stable)tail)u ->eval u(Ybc(strlit "bo")(YUs stable))=Some(ValWord l) ->YcNj u l(cells frame).
Lemma YdUA {F}stable(u:state 64 F)b ls rt:code u=Yi ->QJ.entry_call u(strlit "lst_push")(Y37 stable)b ls rt ->exists l,eval u(Ybc(strlit "bo")(YUs stable))=Some(ValWord l) /\ b=Yh guestFn_lst_push/\ set_locals ls(dec_clock u)=YN1 u l.
Proof.
intros C(vs&A&L&_);cbn[Y37 extra.OPT_MMAP]in A.
destruct(eval u(Ybc(strlit "bo")(YUs stable)))as[val|]eqn:E;[|discriminate A].
destruct(YgT u _ _ E)as[l ->];injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
exists l;repeat split.
Qed.
Lemma YdUB stable p:YdU6 p=YdU7 stable ->exists tail,p=DecCall(YKE stable)One(strlit "lst_push")(Y37 stable)tail.
Proof. destruct p;try discriminate;intro E;injection E as -> -> -> ->;eauto. Qed.
Theorem YdUC {F}(s:state 64 F)frame p args:code s=Yi ->YdU9 s frame ->List.In p(invariant_sites YNn Yb9) ->YJ p(strlit "lst_push")args ->YcR Yb9 s(fun st=>holds frame(memory st))p(strlit "lst_push")args.
Proof.
intros C Slots In Here.
assert(Push:YdU8 p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
assert(Member:List.In p(filter YdU8(invariant_sites YNn Yb9)))by(apply filter_In;auto).
pose proof(in_map YdU6 _ _ Member)as Sig;rewrite receipt_push_bindings in Sig.
assert(Site:exists stable tail,p=DecCall(YKE stable)One(strlit "lst_push")(Y37 stable)tail).
{ destruct Sig as[E|[E|[]]];[exists false|exists true];apply YdUB;symmetry;exact E. }
destruct Site as(stable&tail& ->);destruct Here as(_& <-).
intros u b ls rt r z At Live Enter Run Flow.
pose proof(YN _ _ C _ _ At)as Cu.
destruct(YdUA stable u b ls rt Cu Enter)as(l&Operand& -> &State).
destruct(YdU0(set_locals ls(dec_clock u))z r Cu Run Flow)as[v ->].
rewrite State in Run;destruct(Slots stable tail u l At Operand z v Run)as(ptr&_&Keep).
apply(holds_local frame(memory u)(memory z));[|exact Live];intros a Own;exact(proj2(Keep a Own)).
Qed.
Theorem YdUD {F}stable(s u:state 64 F)frame dst:code s=Yi ->YdU9 s frame ->reached Yb9 s(YdU2 stable)u ->eval u(Var Local(YKE stable))=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Proof.
intros C Slots At Addr.
destruct(pushed_store_origins stable)as(First&Second&Shapes).
assert(Mark:YdU3 stable(YdU2 stable)=true)by(destruct stable;reflexivity).
destruct(YdJv _ _ _ _ _ First C At Mark)as(q&y&Seen&Edge&Q).
destruct q;try discriminate Q.
cbn[YdU4]in Q;apply andb_true_iff in Q as(L&R);apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
assert(SeqMark:YdU4 stable(Seq(YdU2 stable)q2)=true)by(cbn[YdU4];rewrite Mark,R;reflexivity).
destruct(YdJv _ _ _ _ _ Second C Seen SeqMark)as(p&x&Prev&Link&B).
destruct p;try discriminate B;cbn[YdU5]in B;apply bool_decide_spec in B;subst.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
pose proof(YN _ _ C _ _ Prev)as Cx.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as Bad;discriminate Bad end.
- lazymatch type of Prev with reached _ _ ?cmd _=>pose proof(Yc7(YjT(YdU4 stable))_ _ _ cmd C Prev SeqMark)as Mem;pose proof(in_map YdU6 _ _ Mem)as Sig;rewrite Shapes in Sig;assert(Eq:YdU6 cmd=YdU7 stable)by(destruct Sig as[<-|[<-|[]]];reflexivity)end.
injection Eq as Ekey Eshape Eargs;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct(YdUA stable _ _ _ _ Cx H)as(l0&Operand&Body&State);subst;rewrite State in*end.
rewrite Eshape in Prev.
match goal with H:evaluate(Yh guestFn_lst_push,_)=(Some(panSem.Return ?v),?z) |- _=>destruct(Slots stable _ _ _ Prev Operand z v H)as(ptr&Value&Keep)end.
rewrite Value in Addr.
cbn[eval set_var set_locals locals]in Addr;rewrite FLOOKUP_UPDATE in Addr;destruct(decide _)in Addr;[injection Addr as<-|contradiction].
intros a A;exact(proj1(Keep a A)).
Qed.
End QTU.
Module Qago.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbI Qav QaAF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Closed.
Variable tag:mlstring.
Variable allowed:funname->bool.
Definition YdUE(p:prog 64):bool:=match p with|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>false|panLang.Break|panLang.Continue|Primitive _ _ _=>false|_=>negb(avoids_exception tag(fun _=>false)p)end.
Hypothesis table_closed:forallb(YaD YdUE allowed)(functions guestAst)=true.
Local Lemma YdUF {F} (f:funname)(vs:list(panSem.v 64))b ls rt: (fun _:funname=>false)f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@YAL tag F b.
Proof. discriminate 1. Qed.
Lemma YdUG {F}(x:prog 64*state 64 F):code(snd x)=Yi ->excludes_site YdUE allowed(fst x)=true ->forall err t,evaluate x<>(Some(Exception tag err),t).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Cs Q err t E.
assert(Desc:forall q u,child_run p st q u ->forall z,evaluate(q,u)<>(Some(Exception tag err),z)).
{ intros q u Step;apply(IH(q,u)(YPw _ _ _ _ Step)).
- exact(YN _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step)).
- exact(Yy5 _ _ table_closed _ _ _ _ Cs Step Q). }
assert(Leaf:avoids_exception tag(fun _=>false)p=true ->False).
{ intros Safe;exact(@YwT tag(fun _=>false) (@YdUF)F p Safe st t err Cs E). }
clear IH;destruct p;try solve[apply Leaf;cbn[excludes_site YdUE]in Q;rewrite Bool.andb_true_r,Bool.negb_involutive in Q;exact Q].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try discriminate E.
all:try solve[destruct(OPT_MMAP _ _)as[vs|]in E;[destruct(pan_primop _ _)in E;[destruct(is_valid_value _ _ _ _)in E|]|];discriminate E].
- destruct(eval st e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:B;injection E as ->_;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)_ B).
- destruct(evaluate(p1,st))as[[res|]u]eqn:L.
+injection E as -> <-;exact(Desc _ _(seq_left_run _ _ _)_ L).
+exact(Desc _ _(seq_right_run _ _ _ _ L)_ E).
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try discriminate E;pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ E).
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:Z;[|discriminate E].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[[res|]u]eqn:R;[destruct res|];try discriminate E.
all:try solve[injection E as -> -> <-;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)_ R)].
all:exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C R ltac:(auto))_ E).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res as[| | | |val|label exn|event]|];try discriminate E.
+destruct(negb _)in E;[discriminate E|];destruct o as[[[[k name]|]h]|];try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
+pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)u)as D.
destruct o as[[dst[[caught[binding body]]|]]|];try solve[injection E as -> ->_;exact(D B)].
destruct(bool_decide(label=caught))eqn:T;[apply bool_decide_spec in T;subst caught|injection E as -> ->_;exact(D B)].
destruct(FLOOKUP(eshapes st)label)as[shape|]eqn:Sh;[|discriminate E].
destruct(_&&_)%bool eqn:Ok in E;[|discriminate E];apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)_ E).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Ent:entry_call st m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res|];try discriminate E.
+destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as ->_.
exact(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent B S T)_ Tail).
+injection E as -> ->_;exact(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Ent)_ B).
Qed.
End Closed.
End Qago.
Module QVc.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qha QbX Qagm.
Definition YZd high:=RField(if high:bool then 1 else 0)(Var Local(strlit "rc")):exp 64.
End QVc.
Module Qagp.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QU Qbg Qeu Qix QQ Qax QN Ql3 Qae Qad Qbe.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation cpbody:=(Yh guestFn_acct_copy).
Lemma Y9k {F}(s t:state 64 F)hp rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(cpbody,s)=(Some(panSem.Return rv),t) ->let next:=Yac hp(n2w 56)in rv=ValWord hp/\w2n hp+56<=w2n next<=w2n Yy/\globals t=globals s|+(strlit "heap_ptr",ValWord next) /\ Yeh s t(w2n hp)56.
Proof.
intros M H Hi Run next;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&last&Args&Look&Alloc&Tail& ->).
change(Some[ValWord(n2w 56)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 56)val(proj1 M)eq_refl Alloc)as(base&Ptr&Grow&Top& -> &Mem&G)end.
change(Yn s base)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-;specialize(Grow Hi).
set(b:=set_var(strlit "b")(ValWord hp)(set_locals(locals s)z))in*.
set(copy:=copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))).
destruct(YaG copy(panLang.Return(Var Local(strlit "b")))b last rv eq_refl Tail)as(u&Write&Ret).
assert(Cb:code b=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))).
assert(Key:Ya b(strlit "b")hp)by(unfold b;apply YaS).
destruct(Qix.copy_call_range b u(Var Local(strlit "b"))(Var Local(strlit "a")) (Const(n2w 56))hp 56 Cb Key eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt next);change(w2n hp+56<=w2n next)in Grow;lia)Write)as(Lu&Range).
assert(Gu:globals u=globals b)by(exact(globals_check_sound _ YC2 copy eq_refl b u _ Cb Write)).
assert(Ku:Ya u(strlit "b")hp)by(unfold Ya;rewrite Lu;exact Key).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;unfold Ya in Ku;rewrite Ku in Ret;destruct(_<=?_)in Ret;[injection Ret as<- <-|discriminate Ret].
split;[reflexivity|split;[exact(conj Grow Top)|split;[change(globals u=globals s|+(strlit "heap_ptr",ValWord next));rewrite Gu;exact G|intros a Old;change(memory u a=memory s a);rewrite Range by exact Old;exact(f_equal(fun m=>m a)Mem)]]].
Qed.
End Qagp.
Module Qagq.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QQ QN Qae Qad Qbe.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qagp.
Definition YdUH {F}(s t:state 64 F)(floor next:word 64):=globals t=globals s|+(strlit "heap_ptr",ValWord next) /\forall a,w2n a+8<=w2n floor ->memory t a=memory s a.
Local Abbreviation cpbody:=(Yh guestFn_acct_copy).
Lemma YdUI {F}(s t:state 64 F)hp rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(cpbody,s)=(Some(panSem.Return rv),t) ->let next:=Yac hp(n2w 56)in rv=ValWord hp/\w2n hp+56<=w2n next<=w2n Yy/\YdUH s t hp next.
Proof.
intros M H Hi Run next;destruct(Y9k s t hp rv M H Hi Run)as(R&B&G&Range).
refine(conj R(conj B(conj G _)));intros a Old;exact(Range a(or_introl Old)).
Qed.
End Qagq.
Module Qagr.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qagq Qbf QaB QT Qaaz QU QQ Qac QJ Qab Qfv Qbj QN Qae Qak Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YdUJ {F}(s t:state 64 F)hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Y03,s)=(None,t) ->Ya t(strlit "a")hp/\w2n hp+56<=w2n(Yac hp(n2w 56))<=w2n Yy/\YdUH s t hp(Yac hp(n2w 56)).
Proof.
intros M H Hi Run.
destruct(Ydh s t(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Run)as(pc&ls&rt&rv&z& (vs&A&L&NZ) &Body&Frame&Bind).
assert(Fn:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(YdUI en z hp rv M H Hi Body)as(-> &Bound&G&W)end.
split;[unfold Ya;rewrite Bind;cbn[YFM];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Bound|]].
split;[change(globals(Yj t)=globals s|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56))));rewrite Frame;exact G|intros a Low;change(memory(Yj t)a=memory s a);rewrite Frame;exact(W a Low)].
Qed.
Lemma YdUK {F} root(start b fin:state 64 F)hp rv:mapped start ->reached root start Yd3J b ->Yn b hp ->w2n hp<=w2n Yy ->evaluate(Yd3J,b)=(Some(panSem.Return rv),fin) ->exists mid post,reached root start Ywk mid/\ evaluate(Ywk,mid)=(Some(panSem.Return rv),post) /\Yj fin=Yj post/\clock fin=clock post/\ YdUH b mid hp(Yac hp(n2w 56)) /\w2n hp+56<=w2n(Yac hp(n2w 56))<=w2n Yy/\ memaddrs mid=memaddrs b/\be mid=be b.
Proof.
intros M Next H Hi Rest.
destruct(YaG Y03 YZJ b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(YdUJ b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached root start YZJ u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YUQ _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ M AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaG(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))Ywk st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached root start Ywk mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd3L st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yac hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdUH b mid hp(Yac hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
exists mid,post;split;[exact AtMid|split;[exact After|split;[exact Finish|split;[exact Cpost|split;[exact Fm|split;[exact Range|]]]]]].
split;[rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du|rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu].
Qed.
End Qagr.
Module Qags.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT Qaaz Qagr QaQ QQ Qac Qaf QJ Qab Qfv Qbj QN Qae Qak Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Definition YdUL {F} root(start:state 64 F)body(P Q:state 64 F->Prop):=forall u v rv,reached root start body u ->evaluate(body,u)=(Some(panSem.Return rv),v) ->P u ->Q v.
Definition YdUM {F}(frame:heap_assertion)(s:state 64 F):=holds frame(memory s) /\exists hp,Yn s hp/\owned_below frame hp/\w2n hp<=w2n Yy.
Lemma YdUN {F} root(start mid post:state 64 F)frame rv:mapped start ->YdUL root start commit_body(YdUM frame) (fun s=>holds frame(memory s)) ->reached root start Ywk mid ->YdUM frame mid ->evaluate(Ywk,mid)=(Some(panSem.Return rv),post) ->holds frame(memory post).
Proof.
intros M Commit At Ready After.
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(YaG(Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0)))mid post rv eq_refl After)as(u&Invoke&Ret).
destruct(Ydh mid u None(strlit "modify_state_commit")args Invoke)as(body&ps&sh&v&last&Entry&CallRun&Frame&_).
assert(AtCall:reached root start(Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs&_&D&_).
assert(Fn2:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(Yal mid _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ At)Fn2 D)as ->.
pose proof(Commit _ _ _ Child CallRun Ready)as Kept.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _<-.
change(holds frame(memory(Yj u)));rewrite Frame;exact Kept.
Qed.
Theorem YdUO {F} root(start:state 64 F)frame:mapped start ->YdUL root start lookup_body(fun s=>holds frame(memory s)) (YdUM frame) ->YdUL root start commit_body(YdUM frame) (fun s=>holds frame(memory s)) ->YdUL root start credit_body(fun s=>holds frame(memory s)) (fun s=>holds frame(memory s)).
Proof.
intros M Lookup Commit s t rv Site Run Input;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
destruct(Lookup _ _ _ Enter Look Input)as(Live&hp&H&Owned&Hi).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YdUK _ start b fin hp rv M Next H Hi Rest)as(mid&post&At&After&Finish&_& (G&W) &Range&_).
assert(Ready:YdUM frame mid).
{ split;[exact(YbCO frame hp(memory b)(memory mid)W Owned Live)|].
exists(Yac hp(n2w 56));split;[unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[intros a Own;specialize(Owned a Own);lia|lia]]. }
pose proof(YdUN _ _ _ _ _ _ M Commit At Ready After)as Kept.
change(holds frame(memory(Yj t)));rewrite End;change(holds frame(memory(Yj fin)));rewrite Finish;exact Kept.
Qed.
End Qags.
Module Qagt.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT Qaaz QU Qagr Qags Qaa QaO QaQ QQ Qac Qaf QJ Qab Qfv Qbj QN QdV Qae Qak Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear_body:=(Yh guestFn_clear_account_preserving_balance).
Definition YdUP:=match clear_body with Seq _ q=>q|_=>Skip end.
Definition YdUQ:=match YdUP with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YdUR:=match YdUQ with Seq _ q=>q|_=>Skip end.
Definition YdUS:=match YdUR with Seq _ q=>q|_=>Skip end.
Lemma YdUT {F}(s t:state 64 F)hp off value frame:mapped s ->Ya s(strlit "a")hp ->w2n hp+off<dimword 64 ->owned_below frame hp ->holds frame(memory s) ->evaluate(Store(increment(strlit "a")(n2w off))value,s)=(None,t) ->holds frame(memory t) /\globals t=globals s/\Ya t(strlit "a")hp.
Proof.
intros M A Room Owned Live E;destruct(Ybr _ _ _ _ E)as(L&G).
split;[|split;[exact G|unfold Ya;rewrite L;exact A]].
apply(holds_local frame(memory s)(memory t));[|exact Live].
intros x Cell;refine(YtE s t _ _ _(w2n hp)M(Ybj _ _ _ _ A)_ E x _).
- rewrite Yq by exact Room;lia.
- specialize(Owned x Cell);lia.
Qed.
Theorem YdUU {F} root(start:state 64 F)frame:mapped start ->YdUL root start(Yh guestFn_destroy_storage) (fun s=>holds frame(memory s))(fun s=>holds frame(memory s)) ->YdUL root start(Yh guestFn_get_account) (fun s=>holds frame(memory s))(YdUM frame) ->YdUL root start(Yh guestFn_modify_state_commit)(YdUM frame)(fun s=>holds frame(memory s)) ->YdUL root start clear_body(fun s=>holds frame(memory s))(fun s=>holds frame(memory s)).
Proof.
intros M Destroy Lookup Commit s t rv Site Run Live;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(args:=[Var Local(strlit "addr")]:list(exp 64)).
destruct(YaG(Call(Some(None,None))(strlit "destroy_storage")args)YdUP s t rv eq_refl Run)as(u&Invoke&Tail).
destruct(Ydh s u None(strlit "destroy_storage")args Invoke)as(body&ps&sh&v&last&Entry&CallRun&Frame&_).
assert(AtCall:reached root start(Call(Some(None,None))(strlit "destroy_storage")args)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock s)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs&_&D&_).
assert(Fn:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms)Fn D)as ->.
assert(Lu:holds frame(memory u))by(change(holds frame(memory(Yj u)));rewrite Frame;exact(Destroy _ _ _ Child CallRun Live)).
assert(AtU:reached root start YdUP u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Invoke]).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ AtU Tail)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&_).
assert(Fn2:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal u _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ AtU)Fn2 L)as ->.
destruct(Lookup _ _ _ Enter Look Lu)as(Lz&hp&H&Owned&Hi).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaG Y03 YdUR b fin rv eq_refl Rest)as(c&Copy&Writes).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(YdUJ b c hp Mb H Hi Copy)as(Ac&Range& (G&W)).
assert(Lc:holds frame(memory c))by(exact(YbCO frame hp(memory b)(memory c)W Owned Lz)).
assert(AtC:reached root start YdUR c)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YaG(Store(increment(strlit "a")(n2w 0))(Const(n2w 0)))YdUS c fin rv eq_refl Writes)as(d&Zero&More).
pose proof(w2n_lt(Yac hp(n2w 56)))as Limit.
destruct(YdUT c d hp 0 _ frame(path_mapped _ _ _ _ M AtC)Ac ltac:(lia)Owned Lc Zero)as(Ld&Gd&Ad).
assert(AtD:reached root start YdUS d)by(eapply reached_child;[exact AtC|apply seq_right_run;exact Zero]).
destruct(YaG(Store(increment(strlit "a")(n2w 48))(Var Global(strlit "empty_code_hash")))Ywk d fin rv eq_refl More)as(mid&Hash&After).
destruct(YdUT d mid hp 48 _ frame(path_mapped _ _ _ _ M AtD)Ad ltac:(lia)Owned Ld Hash)as(Lm&Gm&_).
assert(At:reached root start Ywk mid)by(eapply reached_child;[exact AtD|apply seq_right_run;exact Hash]).
assert(Ready:YdUM frame mid).
{ split;[exact Lm|];exists(Yac hp(n2w 56));split;[unfold Yn;rewrite Gm,Gd,G,FLOOKUP_UPDATE;reflexivity|split;[intros x Cell;specialize(Owned x Cell);lia|lia]]. }
change(holds frame(memory(Yj t)));rewrite End;exact(YdUN _ _ _ _ _ _ M Commit At Ready After).
Qed.
End Qagt.
Module QSL.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import Qav QhI QaM Qdx Qha QbX Qagm Qago.
Definition YdUV:=map strlit["create_ether";"encode_receipt";"clear_account_preserving_balance"].
Definition YdUW:=map strlit[
"_rlp_validate_items_body";"acct_copy";"acct_empty";"acct_is_empty";"acct_new";
"add_to_bloom";"alloc";"clear_account_preserving_balance";"create_ether";"decode_account_from_leaf";
"destroy_account";"destroy_storage";"encode_logs";"encode_receipt";"get_account";
"get_account_optional";"get_pre_state_account_optional";"heap_mark";"heap_release";"htab_del";
"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";
"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"jdel";
"jset";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";
"logs_bloom";"logs_encoded_bound";"memcpy";"memeq";"memzero";
"modify_state_commit";"mpt_fail";"record_pre_state_read";"rlp_be_len";"rlp_decode_fully";
"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_fail";"rlp_finish_list";
"rlp_header_len";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_header_len";"rlp_list_to_slices";"rlp_put_be";"rlp_read_length";
"rlp_validate_items";"rlp_write_header";"scratch_alloc";"scratch_mark";"scratch_release";
"set_account";"sk_make";"trap_with";"trie_lookup";"trie_walk";
"u256_add";"u256_is_zero";"ws_account_leaf";"ws_get_account_optional"].
Definition YdUX(f:funname):=existsb(fun k=>bool_decide(f=k))YdUW.
Example checked_receipt_family:forallb(YaD(YdUE(strlit "EvmErr"))YdUX)(functions guestAst)=true/\ forallb YdUX YdUV=true.
Proof. vm_compute;split;reflexivity. Qed.
End QSL.
Module Qh0.
Import Base Classical.
Import panLang.
Import panSem.
Import QJ Qaq QaM Qbl QWx Qbs QY.
Local Opaque evaluate.
Section Origin.
Context {F:Type}.
Definition YdUY(p:prog 64)(s:state 64 F)(q:prog 64)(t:state 64 F):=forall site u f args b ls rt,reached q t site u ->YJ site f args ->QJ.entry_call u f args b ls rt ->reached p s b(set_locals ls(dec_clock u)).
Lemma YeF p(s:state 64 F)site u f args b ls rt:reached p s site u ->YJ site f args ->QJ.entry_call u f args b ls rt ->reached p s b(set_locals ls(dec_clock u)).
Proof.
intros At Here Enter;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply reached_child;[exact At|eapply called_run;exact Enter|exact At|eapply bound_run;exact Enter].
Qed.
Lemma Y63 mark p(s:state 64 F):YdUY p s(before_mark mark p)s.
Proof.
revert s;induction p;intros origin site0 state0 fn argv body0 vars retshape At Here Enter;cbn[before_mark]in At;destruct(mark _)eqn:Hit in At.
all:try solve[destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(q&z&Edge&_)];[contradiction|inversion Edge]].
all:try solve[eapply YeF;[exact At|exact Here|exact Enter]].
all:destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(q&z&Edge&Tail)];try contradiction.
all:try solve[eapply reached_child;[apply reached_root|cbn[YJ]in Here;destruct Here as[-> ->];eapply bound_run;exact Enter]].
all:inversion Edge;subst.
all:first[eapply reached_trans;[eapply reached_child;[constructor|eapply dec_run;[eassumption|reflexivity]]|exact(IHp _ _ _ _ _ _ _ _ Tail Here Enter)] |eapply reached_trans;[eapply reached_child;[constructor|apply seq_left_run]|eapply YeF;[exact Tail|exact Here|exact Enter]] |eapply reached_trans;[eapply reached_child;[constructor|eapply seq_right_run;eassumption]|exact(IHp2 _ _ _ _ _ _ _ _ Tail Here Enter)] |eapply reached_trans;[eapply reached_child;[constructor|eapply bound_run;eassumption]|eapply YeF;[exact Tail|exact Here|exact Enter]] |eapply reached_trans;[eapply reached_child;[constructor|eapply continuation_run;first[eassumption|reflexivity]]|exact(IHp _ _ _ _ _ _ _ _ Tail Here Enter)]].
Qed.
End Origin.
End Qh0.
Module Qagu.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation empty_body:=(Yh guestFn_acct_empty).
Local Abbreviation YqM:=(Yh guestFn_get_account).
Definition after_optional:=match YqM with DecCall _ _ _ _ q=>q|_=>Skip end.
End Qagu.
Module Qagv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QbW QaW QcT Qav Qax Qae Qad QU Qdc QbG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QHp QdC QdD Qeq Qfm.
Lemma scoped_sole_parent {F} root mark parent(wrapper u:state 64 F)q:Yq5 mark parent ->excludes_site(Yiw mark(YjT mark))(fun _=>true)root=true ->mark root=false ->collect_sites(YjT mark)root=[] ->code wrapper=Yi ->reached root wrapper q u ->mark q=true ->exists x,reached root wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Empty C At Mark.
destruct(Ygm mark _ _ D P root wrapper u q C Good Off At Mark)as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _ C Visit Here)as I.
unfold Ye1 in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(YbNe(YjT mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma YdUZ {F} root(wrapper caller:state 64 F)(floor:N)call tail name n mark seqmark allocmark:let seq:=Seq call tail in let bind:=YcvL name n seq in Yq5 mark seq ->Yq5 seqmark bind ->excludes_site(Yiw mark(YjT mark))(fun _=>true)root=true ->excludes_site(Yiw seqmark(YjT seqmark))(fun _=>true)root=true ->mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->allocmark bind=true ->(forallb(YaD allocmark Qdc.writer_family)(functions guestAst)=true) ->collect_sites(YjT mark)root=[] ->collect_sites(YjT seqmark)root=[] ->YFd root=true ->tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->code wrapper=Yi ->YkB(YlB floor)wrapper ->reached root wrapper call caller ->exists dst,Ya caller name dst/\floor<=w2n dst/\w2n dst+n<=w2n Yy.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Floor At.
destruct(scoped_sole_parent root mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(scoped_sole_parent root seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en&Alloc&Step).
destruct(Yqf allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YN _ _ C _ _ Alloc)as Ce.
unfold bind,YcvL in Step;inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yey in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>destruct(Yd8 st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yn en dst)in Old;unfold Yn in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
End Qagv.
Module QGc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qav QDJ QIR QcB Qan QG QiB QQ QbB QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qkx QmQ Qag Qel Qdc.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Definition YdUa f:=existsb(fun k=>bool_decide(f=k))(map strlit[
"_rlp_validate_items_body";"alloc";"decode_account_from_leaf";"get_account_optional";"get_pre_state_account_optional";
"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";
"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";
"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";
"memeq";"memzero";"mpt_fail";"record_pre_state_read";"rlp_decode_fully";
"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";
"scratch_mark";"scratch_release";"trap_with";"trie_lookup";"trie_walk";
"ws_account_leaf";"ws_get_account_optional"]).
Example only_lookup_hash:forallb(YaD YbqD YdUa)(functions guestAst)=true/\ excludes_site YbqD YdUa query=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YdUb {F}(s:state 64 F)(base:word 64):=w2n YG<=w2n base/\ Yb5 s YcZ YcY YG.
Example fixed_receipt_sponge:forall k,List.In k(map strlit["keccak_st";"keccak_pad"]) ->keeps_key k YWF Ybk=true/\keeps_key k YWF Yb9=true/\YbLM k=true.
Proof. intros k[<-|[<-|[]]];vm_compute;repeat split;reflexivity. Qed.
Theorem YdUc {F}(start wrapper ret:state 64 F)base:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk wrapper ->evaluate(Ybk,wrapper)=(Some(panSem.Return(ValWord base)),ret) ->YdUb ret base.
Proof.
intros M B Enter Run;pose proof(YN _ _(proj1 M)_ _ Enter)as C.
destruct(YzA _ _ _ C Run)as(out&V&Hp&_);unfold ValWord in V;injection V as<-.
destruct(YdJ2 start wrapper base M B Enter Hp)as(Floor&Layout).
destruct(Layout _ _(reached_root _ _))as(St&Pad&Rest).
assert(Keep:forall k,List.In k(map strlit["keccak_st";"keccak_pad"]) ->FLOOKUP(globals ret)k=FLOOKUP(globals wrapper)k).
{ intros k Name;destruct(fixed_receipt_sponge k Name)as(G&_&T);exact(Yao _ _ T(Ybk,wrapper)C G _ _ Run). }
split;[exact Floor|unfold Yb5;rewrite(Keep _ ltac:(left;reflexivity)),(Keep _ ltac:(right;left;reflexivity));auto].
Qed.
Lemma YdUd p:hash_site p=true ->p=YMO.
Proof.
destruct p;try discriminate 1;unfold hash_site;repeat match goal with| |- context[match ?x with _=>_ end]=>destruct x;try discriminate 1 end.
intro H;repeat rewrite Bool.andb_true_iff in H;destruct H as(((F&A) &N) &H);apply bool_decide_spec in F,A,N,H;subst;reflexivity.
Qed.
End QGc.
Module Qagw.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ QiB Qav Qyy Qc1 Qbe QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QH5 QSL Qkx QkH Qag ProtectedGlobal Qdc.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Local Abbreviation nib:=(Yh guestFn_key_to_nibbles).
Example lookup_nibble_arguments:forallb(YaD YbpK YdUX)(functions guestAst)=true/\ excludes_site YbpK YdUX query=true/\keeps_key YaF YsS Yb9=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qagw.
Module QrH.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaM Qbl QJ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YAg {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->exists t,evaluate(before_mark mark p,s)=(None,t) /\clock t=clock u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as(t&Tail&Mem).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite H0.
destruct(bool_decide _)eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
- cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as(t&Tail&Mem);destruct H0 as(vs&Args&Look&Cl).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_&&_)%bool eqn:Shapes.
+lazymatch goal with|- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.
Import QgV.
End QrH.
Module QUs.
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
Import QN QT QU QZ QaK QaO Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQE QQ Qae Qad Qix Qbe Qr7 QaC.
Definition YdUe:=match Yh guestFn_lst_push with|Dec _ _ _(Dec _ _ _(Seq(If _ yes _)_))=>yes|_=>panLang.Skip end.
Local Lemma split_normal {F} p q(s t:state 64 F):evaluate(Seq p q,s)=(None,t) ->exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(None,t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]u]eqn:E;[discriminate|eauto]. Qed.
Theorem YdUf {F}(s t:state 64 F)l hp count:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->16*count<dimword 64 ->Ya s(strlit "esz")(n2w 8) ->Ya s(strlit "cap")(n2w count) ->Ya s(strlit "n")(n2w count) ->Ya s(strlit "l")l ->evaluate(YdUe,s)=(None,t) ->Yl t l 0=panSem.Word hp/\Yl t l 16=panSem.Word(n2w(count*2)) /\ (forall key,FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\w2n hp+16*count<=w2n Yy/\ forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->a<>(l+n2w 0)%w ->a<>(l+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Hp Limit Size Es Cap N L Run.
cbv[YdUe Yh guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _[?e] ?tail,_)=_=>assert(A:eval s e=Some(ValWord(n2w(8*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w 8:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(8*count*2))));now rewrite !word_mul_n2w);destruct(YcVf s t _ e tail _ hp M Hp Limit A Run)as(b&fin&Mb&Lb&Mem&H&Room&Hi&Tail&Mt&_&_&End)end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by lia.
destruct(split_normal _ _ _ _ Tail)as(u&Copy&Stores);destruct(split_normal _ _ _ _ Stores)as(v&Put&SetCap).
assert(B:Ya b(strlit "np")hp/\Ya b(strlit "esz")(n2w 8) /\Ya b(strlit "n")(n2w count) /\Ya b(strlit "cap")(n2w count) /\Ya b(strlit "l")l)by(unfold Ya;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np&Esb&Nb&Cb&Lb').
lazymatch type of Copy with evaluate(Call _ _[?dst;?src;?len],_)=_=>assert(Len:eval b len=Some(ValWord(n2w(8*count))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w 8:word 64)*n2w count)%w))=Some(ValWord(n2w(8*count))));now rewrite word_mul_n2w);destruct(copy_call_range b u dst src len hp(8*count) (proj1 Mb)Np Len ltac:(change(w2n(Yac hp(n2w(8*count*2)))<=2952790016)in Hi;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yy);lia)Copy)as(Loc&Keep)end.
assert(Lu:Ya u(strlit "l")l)by(unfold Ya;now rewrite Loc).
assert(Npu:Ya u(strlit "np")hp)by(unfold Ya;now rewrite Loc).
destruct(YbT u v _(Var Local(strlit "np"))_ hp(Ybj u _ l(n2w 0)Lu)Npu Put)as(_&Base&Other).
pose proof(proj1(Ybr _ _ _ _ Put))as Lv.
assert(Lv':Ya v(strlit "l")l)by(unfold Ya;now rewrite Lv,Loc).
assert(Cv:Ya v(strlit "cap")(n2w count))by(unfold Ya;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_=>assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);destruct(YbT _ _ _ _ _ _(Ybj v _ l(n2w 16)Lv')Val SetCap)as(_&NewCap&OtherCap)end.
split;[unfold Yl;rewrite Mt,OtherCap;[exact Base|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[unfold Yl;now rewrite Mt|]].
split.
- intro key;rewrite End;unfold YcX;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm,(proj1(Ybr _ _ _ _ SetCap)),Lv,Loc,Lb,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[lia|intros a Side NotBase NotCap;rewrite Mt,OtherCap,Other by assumption;rewrite Keep by exact Side;now rewrite Mem].
Qed.
End QUs.
Module Qagx.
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
Import QN QT QU Qam QZ Qa1 QaK QaO Qny Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbe Qr7 QUs QaB.
Theorem YdUg {F}(s t:state 64 F)l hp count rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->16*count<dimword 64 ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 8) ->Yl s l 8=panSem.Word(n2w count) ->Yl s l 16=panSem.Word(n2w count) ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->rv=ValWord(hp+n2w count*n2w 8)%w/\Yl t l 0=panSem.Word hp/\Yl t l 8=panSem.Word(n2w(count+1)) /\Yl t l 16=panSem.Word(n2w(count*2)) /\w2n hp+16*count<=w2n Yy/\ forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) -> (forall i,List.In i[0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
set(n:=n2w count:word 64)in*;set(esz:=n2w 8:word 64)in*.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&B& ->).
pose proof(YsQ s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last&ReadCap&SeqRun& ->).
pose proof(YsQ one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l/\Ya entry(strlit "n")n/\Ya entry(strlit "cap")n/\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le&Ne&Ce&Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q _ _ _ eq_refl SeqRun)as(g&Guard&Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(YdUf entry g l hp count M H Lim Room Se Ce Ne Le Guard)as(Data&Cap' &Bindings&Span&Keep).
assert(Lg:Ya g(strlit "l")l/\Ya g(strlit "n")n/\Ya g(strlit "esz")esz)by(unfold Ya;rewrite !Bindings;auto).
destruct Lg as(Lg&Ng&Sg).
destruct(Yc4 _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(YbT _ _ _ _ _ _(Ybj g _ l(n2w 8)Lg) (Ybj g _ n(n2w 1)Ng)Put)as(_&New&Other).
pose proof(proj1(Ybr _ _ _ _ Put))as Loc.
assert(Lu:Ya u(strlit "l")l/\Ya u(strlit "n")n/\Ya u(strlit "esz")esz)by(unfold Ya;rewrite Loc;auto).
destruct Lu as(Lu&Nu&Su).
assert(Du:Yl u l 0=panSem.Word hp).
{ unfold Yl;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u(Op Add[?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn[eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn[eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(YsQ u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as<- <-;split;[reflexivity|split;[exact Du|split]].
- change(memory u(l+n2w 8)%w=panSem.Word(n2w(count+1)));rewrite New;unfold n;now rewrite word_add_n2w.
- split;[change(memory u(l+n2w 16)%w=panSem.Word(n2w(count*2)));rewrite Other;[exact Cap'|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[exact Span|]].
intros a Side Apart;change(memory u a=memory entry a);rewrite Other by(apply Apart;cbn;auto);apply Keep;[exact Side|apply Apart;cbn;auto|apply Apart;cbn;auto].
Qed.
Theorem YdUh {F}(s t:state 64 F)l hp count rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->16*count<dimword 64 ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 8) ->Yl s l 8=panSem.Word(n2w count) ->Yl s l 16=panSem.Word(n2w count) ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->rv=ValWord(hp+n2w count*n2w 8)%w/\w2n hp+16*count<=w2n Yy/\ forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) -> (forall i,List.In i[0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
destruct(YdUg s t l hp count rv M H Lim Room List Size N Cap Run)as(Ptr&_&_&_&Span&Keep);auto.
Qed.
End Qagx.
Module QQK.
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
Import QN QT QZ Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QvO QQ Qae Qad Qbe Qr7 Qaa Qagx QaQ.
Definition YdUi(l hp:word 64)(count:N):footprint:=fun a=> (exists i,List.In i[0;8;16] /\a=(l+n2w i)%w) \/ (w2n hp<w2n a+8/\w2n a<w2n hp+8*(count+1)).
Definition YdUj(l data n:word 64):footprint:=fun a=>a=(l+n2w 8)%w \/a=(data+n*n2w 8)%w.
Lemma YdUk {F}(s:state 64 F)l data hp count cap P:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->16*cap<dimword 64 ->count<=cap ->Yl s l 0=panSem.Word data ->Yl s l 8=panSem.Word(n2w count) ->Yl s l 16=panSem.Word(n2w cap) -> (count<cap ->YiR P(YdUj l data(n2w count))) -> (count=cap ->w2n hp+16*count<=w2n Yy ->YiR P(YdUi l hp count)) ->YcNj s l P.
Proof.
intros M H Limit Size Fit Base N Cap Spare Grow z rv Run;set(en:=YN1 s l)in*.
destruct(N.lt_ge_cases count cap)as[Room|Full].
- assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(YcNh en z l data(n2w count) (n2w cap) (n2w 8)rv eq_refl eq_refl Base N Cap Lt Run)as(-> &_&Keep).
exists(data+n2w count*n2w 8)%w;split;[reflexivity|intros a Read;specialize(Spare Room a Read);split;[intro Eq;apply Spare;now right|apply Keep;intro Eq;apply Spare;now left]].
- assert(Eq:count=cap)by lia;subst cap.
destruct(YdUh en z l hp count rv M H Limit Size eq_refl eq_refl N Cap Run)as(-> &Span&Keep).
assert(Addr:w2n(hp+n2w count*n2w 8)%w=w2n hp+count*8)by(rewrite word_mul_n2w,Yq by(pose proof(w2n_lt Yy);lia);reflexivity).
exists(hp+n2w count*n2w 8)%w;split;[reflexivity|intros a Read;specialize(Grow eq_refl Span a Read);split].
+intro Eq;subst a;apply Grow;right;rewrite Addr;lia.
+apply Keep;[destruct(N.le_gt_cases(w2n a+8)(w2n hp));[auto|right;apply NNPP;intro No;apply Grow;right;lia]|].
intros i I Eq;apply Grow;left;exists i;auto.
Qed.
End QQK.
Module Qgw.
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
Import QN QT QZ Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QvO QQ Qae Qad Qbe Qr7 Qagx QaQ.
Definition YeR {F}(s:state 64 F)l data count cap:=Yl s l 0=panSem.Word data/\Yl s l 8=panSem.Word(n2w count) /\Yl s l 16=panSem.Word(n2w cap).
Theorem YdUl {F}(s t:state 64 F)l data hp count cap rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->16*cap<dimword 64 ->count<=cap ->YeR s l data count cap ->evaluate(Yh guestFn_lst_push,YN1 s l)=(Some(panSem.Return rv),t) ->let spare:=count<?cap in let base:=if spare then data else hp in let capacity:=if spare then cap else 2*cap in rv=ValWord(base+n2w count*n2w 8)%w/\YeR t l base(count+1)capacity/\ (spare=false ->w2n hp+16*cap<=w2n Yy).
Proof.
intros M Hp Limit Size Fit(Base&N&Cap)Run;cbn zeta;set(en:=YN1 s l)in*.
destruct(count<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(YcNh en t l data(n2w count)(n2w cap)(n2w 8)rv eq_refl eq_refl Base N Cap Lt Run)as(-> &Count&Keep).
split;[reflexivity|split;[|discriminate]];unfold YeR;rewrite<-word_add_n2w;split;[|split;[exact Count|]];unfold Yl;rewrite Keep;[exact Base|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate|exact Cap|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate].
- apply N.ltb_ge in Room;assert(Eq:count=cap)by lia;subst cap.
destruct(YdUg en t l hp count rv M Hp Limit Size eq_refl eq_refl N Cap Run)as(-> &B&C&K&Span&_).
unfold YeR;rewrite(N.mul_comm 2 count);auto.
Qed.
End Qgw.
Module Qxp.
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
Import QN QT QaQ Qad QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import Qav QhI QaM Qdx Qha QbX Qagm QTU.
Definition YdUm(out base:word 64)bytes:= (w2n base+bytes<=w2n out \/w2n out+96<=w2n base) /\w2n base+bytes<=w2n Yy.
Example push_excludes_heap_writers:forallb(YaD YdU5 Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qxp.
Module Qagy.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QG Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qkx QbB QdR Qbd Qa6 QaW Qbz Qag Qbe.
Definition YdUn:=outside_names(map strlit["execute_block";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example receipt_key_checks:forallb(cut_entry Yeg YbjD YdUn)(functions guestAst)=true/\ YfA Yeg YbjD YdUn QG.entry_call=true/\ YfA Yeg YbjD YdUn Ybk=false/\ keeps_key sk_key YdE Ybk=true/\ keeps_key sk_key YdE Yb9=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdUo {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start Ybk en ->exists st,reached QG.entry_call start Yev st/\reached Yev st Ybk en.
Proof.
intros C Enter;destruct receipt_key_checks as(Closed&Init&Bad&_).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad Enter)as(q&st&K&Reach&Sub).
pose proof(Yc7 Yeg _ _ _ _ C Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
exists st;auto.
Qed.
End Qagy.
Module Qagz.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qbe.
Import Qdc ProtectedGlobal.
Definition YdUp(p:prog 64):=match p with|Seq(Call _ f _)_=>bool_decide(f=strlit "htab_set") |DecCall k _ f _ _=>bool_decide(k=strlit "old") &&bool_decide(f=strlit "htab_get") |_=>false end.
End Qagz.
Module Qah0.
Import Base Classical.
Import words.
Import lemmas.
Import extra.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QU QeM Qep QaZ QN QT Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YdUq:exp 64:=Op asm.Sub[loc "start";Const(n2w 1)].
Definition YdUr:=panLang.RStruct[YdUq;Op asm.Add[loc "w";Const(n2w 1)]].
Definition YdUs:=panLang.RStruct[loc "start";loc "w"].
Lemma YdUt {F} g val(s t:state 64 F)buf w ret:Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "w")w ->evaluate(Seq(If g(Seq(StoreByte YdUq val)(panLang.Return YdUr))Skip) (panLang.Return YdUs),s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord buf;ValWord(w+n2w 1)%w] \/ret=panSem.RStruct[ValWord(buf+n2w 1)%w;ValWord w].
Proof.
intros Start Width Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;right;pose proof(Yvs _ _ _ _ Run)as R.
cbn[YdUs eval OPT_MMAP loc]in R;rewrite Start,Width in R;injection R as<-;reflexivity. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(Yb9Y _ _ _ _ _ _ Body)as(u&Put&R).
pose proof(Yvs _ _ _ _ R)as E;pose proof(Yb9Z _ _ _ _ Put)as L.
left;cbn[YdUr YdUq eval OPT_MMAP loc]in E;rewrite L,Start,Width in E.
change(Some(panSem.RStruct[ValWord((buf+n2w 1)-n2w 1)%w;ValWord(w+(n2w 1+n2w 0))%w])=Some ret)in E.
rewrite WORD_ADD_SUB,(proj1 WORD_ADD_0)in E;injection E as<-;reflexivity.
- destruct(Ya5 _ _ _ _ Body)as(u&_&Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;destruct(eval u YdUr);[destruct(_<=?_)|];discriminate Bad.
Qed.
Import Parameters.
Definition YdUu(buf:word 64)(yes no:exp 64)ret:Prop:=yes=YdUr ->no=YdUs ->64<=w2n buf ->exists ptr n,(ptr=buf \/ptr=(buf+n2w 1)%w) /\1<=n<=heapEnd/\ ret=panSem.RStruct[ValWord ptr;ValWord(n2w n)].
End Qah0.
Module Qah1.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbe Qgh Qax Qaa Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qgh.
Import Parameters.
Import Qa7x QagS Q8l QagT QdH QagW QBk.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagY Qd0 QaN QaA Qa1.
Definition YdUv:=While(Cmp asm.Less(loc "i")(loc "n"))YdSi.
Definition YdUw {F}(s t:state 64 F)base:=mapped t/\exists next,Ya t(strlit "q")next/\ base<=w2n next<=heapEnd+49/\globals t=globals s/\older_words s t base.
Theorem YdUx {F}(s t:state 64 F)q:mapped s ->Ya s(strlit "q")q ->w2n q<=heapEnd+49 ->evaluate(YdUv,s)=(None,t) ->YdUw s t(w2n q).
Proof.
intros M Q Fit;apply(Ybnu(fun u=>YdUw s u(w2n q))_ YdSi).
- reflexivity.
- intros;assumption.
- intros u v(Mu&p&P&Bound&G&Old)Run.
destruct(YdSv u v p Mu P(proj2 Bound)Run)as(next&N&Range&Gv&Mem).
split;[exact(YI _ _ _ _ Run Mu)|exists next;split;[exact N|split;[lia|split;[congruence|]]]].
intros a A;rewrite Mem by lia;exact(Old a A).
- split;[exact M|exists q;repeat split;try assumption;try lia;intros;reflexivity].
Qed.
Definition YdUy:=DecCall(strlit "total")One(strlit "rlp_finish_list")[loc "dst";loc "q"](panLang.Return(loc "total")).
Theorem YdUz {F}(s t:state 64 F)dst ret:mapped s ->Ya s(strlit "dst")dst ->w2n dst<=heapEnd+40 ->evaluate(Yh guestFn_encode_logs,s)=(Some(panSem.Return ret),t) ->exists size,1<=size/\w2n dst+size<=heapEnd+49/\ret=ValWord(n2w size) /\globals t=globals s/\older_words s t(w2n dst).
Proof.
intros M D Fit Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(n&z&_&Run1& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&_&Run2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(q&z2&Read&Run3& ->).
lazymatch type of Read with eval ?st _=_=>set(u:=st)in*end.
assert(Du:Ya u(strlit "dst")dst)by(unfold u;at_words).
change(eval u(increment(strlit "dst")(n2w 9))=Some q)in Read;rewrite(Ybj _ _ _ _ Du)in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(i&z3&_&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq YdUv YdUy,head)=(Some(panSem.Return ret),z3))in Run4.
destruct(YdO YdUv YdUy head z3 ret(fun a b w E=>YfU YdUv eq_refl a b _ E)Run4)as(v&Loop&Tail).
assert(Dh:Ya head(strlit "dst")dst)by(unfold head;at_words).
set(base:=(dst+n2w 9)%w);assert(Q:Ya head(strlit "q")base)by(unfold head,base;at_words).
assert(Pos:w2n base=w2n dst+9)by(unfold base;apply Yq;lia).
destruct(YdUx head v base M Q ltac:(lia)Loop)as(Mv&endp&E&Bound&Gv&Mem).
assert(Dv:Ya v(strlit "dst")dst)by(unfold Ya;rewrite(Ybg(strlit "dst")YdUv eq_refl _ _ _ Loop Logic.I);exact Dh).
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&val&mid&last&Args&Look&Call&R& ->).
change(OPT_MMAP(eval v)[loc "dst";loc "q"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Dv,E in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yh guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(payload:=w2n endp-(w2n dst+9));assert(Off:9+payload+w2n dst=w2n endp)by(unfold payload;lia).
assert(V:(dst+n2w(9+payload))%w=endp)by(rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(De:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ee:Ya entry(strlit "payload_end")(dst+n2w(9+payload))%w)by(rewrite V;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdSe entry mid dst payload val Mv De Ee ltac:(lia)Call)as(-> &G&W).
set(size:=YkZ(n2w payload)+payload)in*.
lazymatch type of R with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Result:eval bound(loc "total")=Some(ValWord(n2w size)))by(unfold bound;cbn[eval loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YmR _ _ _ _ _ Result R)as(-> & ->).
pose proof(YbHf(n2w payload));exists size;split;[unfold size;lia|split;[unfold size;lia|split;[reflexivity|split;[exact(eq_trans G Gv)|]]]].
intros addr Low;change(memory mid addr=memory s addr);rewrite W by(left;lia);apply Mem;lia.
Qed.
End Qah1.
Module Qah2.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbe Q1N Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaZ QagT QdH.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagY Qah1 Qep Qvb.
Definition YdV0:exp 64:=Op asm.Sub[loc "start";Const(n2w 1)].
Lemma YdV1 {F} g val yes no(s t:state 64 F)buf ret:Ya s(strlit "start")(buf+n2w 1)%w ->evaluate(Seq(If g(Seq(StoreByte YdV0 val)(panLang.Return yes))Skip)(panLang.Return no),s)=(Some(panSem.Return ret),t) ->globals t=globals s/\older_words s t(w2n buf).
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;pose proof(return_state _ _ _ _ Run)as ->;split;[reflexivity|intros a _;reflexivity]. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(Yb9Y _ _ _ _ _ _ Body)as(u&Put&R);pose proof(return_state _ _ _ _ R)as ->.
assert(D:eval s YdV0=Some(ValWord buf))by(unfold YdV0;cbn[eval OPT_MMAP loc];rewrite S;change(Some(ValWord((buf+n2w 1)-n2w 1)%w)=Some(ValWord buf));rewrite WORD_ADD_SUB;reflexivity).
destruct(YG3 _ _ _ _ buf(w2n buf)1 D ltac:(lia)Put)as(_&Gl&W);split;[exact Gl|intros a Low;apply W;left;exact Low].
- destruct(Ya5 _ _ _ _ Body)as(u&_&Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;destruct(eval u yes);[destruct(_<=?_)|];discriminate Bad.
Qed.
Definition YdV2:=YQj(strlit "rlp_encode_bytes")[loc "p";loc "bloom";Const(n2w 256)].
Definition YdV3:=YQj(strlit "encode_logs")[loc "p";loc "logs"].
Lemma YdV4 {F}(s t:state 64 F)p:mapped s ->Ya s(strlit "p")p ->w2n p<=heapEnd+40 ->evaluate(YdV3,s)=(None,t) ->exists size,Ya t(strlit "w")(n2w size) /\1<=size/\w2n p+size<=heapEnd+49/\globals t=globals s/\older_words s t(w2n p) /\ forall k,k<>strlit "w" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros M P Fit Call;destruct(YbFD _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
change(OPT_MMAP(eval s)[loc "p";loc "logs"]=Some vs)in Args;cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args;destruct(eval s(loc "logs"))as[v|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "encode_logs")=Some([(strlit "dst",One);(strlit "logs",One)],(Yh guestFn_encode_logs,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdUz entry z p val M D Fit Run)as(k&Lo&End& -> &G&W).
exists k;split;[at_words|split;[exact Lo|split;[exact End|split;[exact G|split;[exact W|]]]]].
intros key K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qah2.
Module Qah3.
Import Qah0.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QaB QQ Qbe Qaa Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q3O.
Import Parameters.
Import Q3O QagT QagU QdH QagX.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagY Qah1 Qah2.
Definition YdV5(g yes no:exp 64):prog 64:=Seq YdV2(Seq(YdSp "p" "p")(Seq YdV3(Seq(YdSp "p" "p") (Seq(YdSr "start" "p")(Seq(If g(Seq(StoreByte YdV0(loc "tx_type"))(panLang.Return yes))Skip)(panLang.Return no)))))).
Theorem YdV6 {F}(s t:state 64 F)buf p g yes no ret:mapped s ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")p ->w2n buf+10<=w2n p ->w2n p<=heapEnd+31 ->evaluate(YdV5 g yes no,s)=(Some(panSem.Return ret),t) ->YdUu buf yes no ret/\ (globals t=globals s/\older_words s t(w2n buf)).
Proof.
intros M S P Low Fit Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YaG YdV2 _ _ _ _ eq_refl Run)as(a&Bloom&Rest).
destruct(YaG(YdSp "p" "p")_ _ _ _ eq_refl Rest)as(b&Inc&Tail).
destruct(YdSg s a(loc "p")(loc "bloom")(Const(n2w 256))p M P ltac:(lia)Bloom)as(n&Wa&N&End&Ga&A&La).
unfold YbHn in End.
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite La by discriminate;exact P).
pose proof(YdSq "p" "p" a b p n Pa Wa Inc)as ->;set(pb:=(p+n2w n)%w);set(b:=set_var(strlit "p")(ValWord pb)a)in*.
assert(B:Ya b(strlit "p")pb)by(unfold b;at_words).
assert(Pb:w2n pb=w2n p+n)by(unfold pb;apply Yq;lia).
assert(Sb:Ya b(strlit "start")(buf+n2w 1)%w)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact S).
destruct(YaG YdV3 _ _ _ _ eq_refl Tail)as(c&Logs&Rest2).
destruct(YaG(YdSp "p" "p")_ _ _ _ eq_refl Rest2)as(d&Inc2&Tail2).
assert(Ma:mapped a)by exact(YI _ _ _ _ Bloom M).
destruct(YdV4 b c pb Ma B ltac:(lia)Logs)as(k&Wc&K&Bound&Gc&C&Lc).
assert(Pc:Ya c(strlit "p")pb)by(unfold Ya;rewrite Lc by discriminate;exact B).
pose proof(YdSq "p" "p" c d pb k Pc Wc Inc2)as ->;set(pd:=(pb+n2w k)%w);set(d:=set_var(strlit "p")(ValWord pd)c)in*.
assert(Pd:w2n pd=w2n pb+k)by(unfold pd;apply Yq;lia).
assert(D:Ya d(strlit "p")pd)by(unfold d;at_words).
assert(Sd:Ya d(strlit "start")(buf+n2w 1)%w)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Sb).
assert(Start:w2n(buf+n2w 1)%w=w2n buf+1)by(apply Yq;lia).
destruct(YaG(YdSr "start" "p")_ _ _ _ eq_refl Tail2)as(e&Compact&Tag).
destruct(YdSf d e(loc "start")(loc "p")(buf+n2w 1)%w pd(YI _ _ _ _ Logs Ma)Sd D ltac:(lia)ltac:(lia)Compact)as(h&We&H&Ce&Ge&Keep&Le).
assert(Se:Ya e(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite Le by discriminate;exact Sd).
split.
{ intros -> ->Floor.
destruct(YdUt g(loc "tx_type")e t buf(n2w h)ret Se We Tag)as[Yes|No].
- exists buf,(h+1);split;[left;reflexivity|split;[lia|now rewrite word_add_n2w in Yes]].
- exists(buf+n2w 1)%w,h;split;[right;reflexivity|split;[lia|exact No]]. }
destruct(YdV1 _ _ _ _ e t buf ret Se Tag)as(Gt&W).
split;[exact(eq_trans Gt(eq_trans Ge(eq_trans Gc Ga)))|intros addr Old;rewrite W,Keep by lia;change(memory c addr=memory s addr);rewrite C by lia;apply A;lia].
Qed.
End Qah3.
Module Qah4.
Import Qah0.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QaB QQ Qbe Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaA.
Import Parameters.
Import QdH.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagY QaA.
Import ast.
Import Qae QagZ QaSJ Qad QcB QaQ QaY Qaga Qagb Qagc Qah3.
Definition YdV7:=discard "logs_bloom"[loc "logs";loc "bloom"].
Definition YdV8 g y no:=DecCall(strlit "bloom")One(strlit "alloc")[Const(n2w 256)] (Seq YdV7(YdV5 g y no)).
Lemma YdV9 {F}(s t:state 64 F)hp buf p st pad front g y no ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s st pad front ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")p ->w2n buf<=w2n hp ->w2n buf+10<=w2n p ->w2n p<=heapEnd+31 ->evaluate(YdV8 g y no,s)=(Some(panSem.Return ret),t) ->YdUu buf y no ret/\ (forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n buf ->memory t addr=memory s addr).
Proof.
intros M H Fit S Start P Older Lo Bound Run.
destruct(YcdU s t(strlit "bloom")(Const(n2w 256))_ 256 hp ret M H Fit ltac:(vm_compute;reflexivity)eq_refl Run)as(b&fin&Mb&L&Mem&Hb&Room&Top&Body&Last&_&G).
destruct(YaG YdV7 _ _ _ _ eq_refl Body)as(u&Call&Tail).
assert(Ob:Ya b(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pb:Ya b(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Sb:Ya b(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Start).
assert(Layout:Yb5 b st pad front)by(unfold Yb5 in*;rewrite G,!FLOOKUP_UPDATE;exact S).
assert(Mu:mapped u)by exact(YI _ _ _ _ Call Mb).
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Bloom&_& ->).
change(OPT_MMAP(eval b)[loc "logs";loc "bloom"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Ob in Args;destruct(FLOOKUP(locals b)(strlit "logs"))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Bloom with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yy<=heapEnd)by(vm_compute;discriminate||reflexivity).
destruct(YdV6 _ fin buf p g y no ret Mu Sb Pb Lo Bound Tail)as(Result&_&W);split;[exact Result|].
intros a High Low;rewrite Last,W by exact Low;change(memory z a=memory s a).
rewrite(YdT6 entry z _ hp st pad front val Mb Hb Top Layout O ltac:(lia)Bloom a High ltac:(lia)ltac:(lia));exact(f_equal(fun m=>m a)Mem).
Qed.
End Qah4.
